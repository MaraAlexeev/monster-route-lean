import PrimeMirror
import TwistTuple
import GeneratorPower

/-! The chosen lift needs no independent rotation check. Agreement
on one integral state propagates by the fractional support condition
and irreducibility. It also gives the entire denominator grid. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra Products Fractional Module
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {n i : ℕ}

def rot (w : ℂ) := Complex.exp (-(2 * Real.pi * Complex.I * w))

theorem rot_int (k : ℤ) : rot k = 1 := by
  apply Complex.exp_eq_one_iff.mpr
  exact ⟨-k,by push_cast; ring⟩

theorem rot_add (u v : ℂ) : rot (u+v) = rot u * rot v := by
  unfold rot
  rw [mul_add,neg_add,Complex.exp_add]

theorem rot_grid {w : ℂ} (hn : 0 < n) (a : rot w ^ n = 1) :
    ∃ k : ℤ, w = (k:ℂ)/n := by
  unfold rot at a
  rw [← Complex.exp_nat_mul,Complex.exp_eq_one_iff] at a
  obtain ⟨k,h⟩ := a
  refine ⟨-k,(eq_div_iff (show (n:ℂ) ≠ 0 by exact_mod_cast hn.ne')).mpr ?_⟩
  apply mul_right_cancel₀ Complex.two_pi_I_ne_zero
  push_cast
  linear_combination -h

theorem mode_rotation (T : TwistedModule g n M) (hn : 0 < n) (per : g^n = 1)
    (u k x) : T.YM (g u) k x = rot (-(k:ℂ)/n) • T.YM u k x := by
  let S : Submodule ℂ A :=
    { carrier := {v | T.YM (g v) k x = rot (-(k:ℂ)/n) • T.YM v k x}
      zero_mem' := by simp
      add_mem' := by
        intro v w hv hw
        simp only [Set.mem_ofPred_eq,map_add,Pi.add_apply,LinearMap.add_apply,smul_add] at *
        rw [hv,hw]
      smul_mem' := by
        intro c v hv
        simp only [Set.mem_ofPred_eq,map_smul,Pi.smul_apply,LinearMap.smul_apply] at *
        rw [hv,smul_comm] }
  suffices S = ⊤ from (show u ∈ S by rw [this];trivial)
  apply Fractional.split hn per
  intro j v h
  have a := h
  rw [← Fractional.phase_eq,mem] at a
  change T.YM (g v) k x = _
  rw [a,map_smul,Pi.smul_apply,LinearMap.smul_apply]
  by_cases d : (k+j)%(n:ℤ) = 0
  · obtain ⟨b,e⟩ := Int.dvd_iff_emod_eq_zero.mpr d
    have t := congrArg (fun x : ℤ => (x:ℂ)) e
    push_cast at t
    have z : -(k:ℂ)/n = (j:ℂ)/n - b := by
      have nn : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
      linear_combination -t
    rw [z,sub_eq_add_neg,rot_add,← Int.cast_neg,rot_int,mul_one]
    congr 1
    rw [Fractional.root,← Complex.exp_nat_mul,rot]
    congr 1
    ring
  · rw [T.support _ _ h _ d,LinearMap.zero_apply,smul_zero,smul_zero]

theorem rotate (s : Sample (g^i) n) (hn : 0 < n) (per : g^n = 1)
    (r : End ℂ s.carrier)
    (act : ∀ u k x, r (s.twist.YM u k x) = s.twist.YM (g u) k (r x))
    (seed : ∃ d : ℤ, ∃ x, x ∈ s.twist.weight d ∧ x ≠ 0 ∧ r x = x) :
    ∀ w x, x ∈ s.twist.weight w → (r^i) x = rot w • x := by
  have p : (g^i)^n = 1 := by rw [← pow_mul,mul_comm,pow_mul,per,one_pow]
  let E (w) := s.twist.weight w ⊓ (r^i).eigenspace (rot w)
  let S := ⨆ w, E w
  have cov (m : ℕ) (u k x) : (r^m) (s.twist.YM u k x) = s.twist.YM ((g^m) u) k ((r^m) x) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',pow_succ' g,End.mul_apply,ih,act,Aut.mul_apply,End.mul_apply]
  have full : S = ⊤ := by
    apply (s.simple S ?_).resolve_left
    · obtain ⟨d,x,h,n,fix⟩ := seed
      have e (m : ℕ) : (r^m) x = x := by
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ',End.mul_apply,ih,fix]
      have t : x ∈ S := (le_iSup E (d:ℂ)) ⟨h,End.mem_eigenspace_iff.mpr
        (by rw [rot_int,one_smul,e])⟩
      exact fun eq => n (eq.le t)
    · intro u k x hx
      refine DoubleCover.by_grade V (fun v => s.twist.YM v k x ∈ S) ?_
        (fun _ _ a b => by rw [map_add,Pi.add_apply,LinearMap.add_apply];exact S.add_mem a b) u
      intro d v hv
      suffices S ≤ S.comap (s.twist.YM v k) from this hx
      apply iSup_le
      intro w y hy
      refine (le_iSup E (w+d-k/n-1)) ⟨shifts s.twist hn p hv hy.1 k,End.mem_eigenspace_iff.mpr ?_⟩
      have eq : rot (w+d-k/n-1) = rot (-(k:ℂ)/n) * rot w := by
        rw [show w+d-k/n-1 = -(k:ℂ)/n+w+((d-1:ℤ):ℂ) by push_cast;ring,
          rot_add,rot_int,mul_one,rot_add]
      rw [cov,mode_rotation s.twist hn p,End.mem_eigenspace_iff.mp hy.2,map_smul,smul_smul,eq]
  intro w x hx
  let f := (s.twist.weight w).subtype.comp (internalProjTo s.twist.isInternal w)
  have inc : S ≤ ((r^i).eigenspace (rot w)).comap f := by
    apply iSup_le
    intro v y hy
    by_cases a : v = w
    · subst v
      have e : f y = y := congrArg (s.twist.weight w).subtype
        (internalProjTo_coe s.twist.isInternal w ⟨y,hy.1⟩)
      exact (Submodule.mem_comap.mpr (e.symm ▸ hy.2))
    · rw [Submodule.mem_comap,show f y = 0 from congrArg (s.twist.weight w).subtype
        (off_projection s.twist hy.1 a)]
      exact zero_mem _
  have t := End.mem_eigenspace_iff.mp (show f x ∈ (r^i).eigenspace (rot w) from inc (full.ge trivial))
  have e : f x = x := congrArg (s.twist.weight w).subtype
    (internalProjTo_coe s.twist.isInternal w ⟨x,hx⟩)
  rwa [e] at t

#print axioms rotate
end MonsterRoute.Canonical.Subdivision
