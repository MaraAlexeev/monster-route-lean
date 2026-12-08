import RestrictedForm
import ReadAll

/-! Two conformal inclusions pull vacuum-normalized invariant forms
back to the same form. A single creation mode reduces every pairing
to the vacuum functional on the common algebra. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}


variable {E : Type} [AddCommGroup E] [Module ℂ E] {R : VertexOperatorAlgebra E}

theorem common_form (j : Inclusion R V) (e : Inclusion R W)
    (iv : F.IsFullyInvariant) (iq : Q.IsFullyInvariant)
    (norm : F.form V.vacuum V.vacuum = Q.form W.vacuum W.vacuum)
    (u v : E) : F.form (j.f u) (j.f v) = Q.form (e.f u) (e.f v) := by
  have vac (x : E) : F.form V.vacuum (j.f x) = Q.form W.vacuum (e.f x) := by
    refine DoubleCover.by_grade R (fun a => F.form V.vacuum (j.f a) = Q.form W.vacuum (e.f a))
      ?_ (fun a b ha hb => by simp only [map_add,ha,hb]) x
    intro d y hy
    by_cases eq : d = 0
    · subst d
      rw [R.vacuum_grade,Submodule.mem_span_singleton] at hy
      obtain ⟨c,rfl⟩ := hy
      rw [map_smul,map_smul,map_smul,map_smul,j.hom.map_vacuum,e.hom.map_vacuum,norm]
    · rw [F.orthogonal_of_ne (Ne.symm eq) V.vacuum_mem (j.grade _ hy),
          Q.orthogonal_of_ne (Ne.symm eq) W.vacuum_mem (e.grade _ hy)]
  refine DoubleCover.by_grade R (fun a => F.form (j.f a) (j.f v) = Q.form (e.f a) (e.f v))
    ?_ (fun a b ha hb => by simp only [map_add,LinearMap.add_apply,ha,hb]) u
  intro d w dw
  have a := iv d _ (j.grade d dw) (-1) V.vacuum (j.f v)
  have b := iq d _ (e.grade d dw) (-1) W.vacuum (e.f v)
  rw [V.smul_vacuum_neg_one] at a
  rw [W.smul_vacuum_neg_one] at b
  rw [a,b]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [← powers_along j,← powers_along e,← j.hom.map_smul,← e.hom.map_smul,vac]

theorem fixed_tests (pos : 0 < n) (per : g^n = 1) (iv : F.IsFullyInvariant)
    (rd : F.leftRadical = ⊥) {x : A} (fx : g x = x)
    (test : ∀ v : (orbifold (Subgroup.zpowers g)).carrier, F.form x v.val = 0) : x = 0 := by
  have rad : x ∈ F.leftRadical := by
    rw [InvariantForm.mem_leftRadical]
    apply LinearMap.ext
    intro w
    have fw := fixed.mp (avg_mem per one_ne_zero (one_pow n) w)
    have t := avg_right iv pos (fixed.mpr fx) w
    rw [inv_one] at t
    exact t.symm.trans (test ⟨_,fixed_mem g fw⟩)
  rwa [rd,Submodule.mem_bot] at rad

#print axioms common_form
#print axioms fixed_tests
end MonsterRoute.PowerSectors.Desc
end
