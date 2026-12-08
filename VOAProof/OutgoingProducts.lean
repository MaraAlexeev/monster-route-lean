import Outgoing
import ReturnSpan

/-! The outgoing product also has its original normalization on
the common column. The projection commutes with every translation
in the skew formula. -/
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


open VOA.LogTensor VOA.LogSkew
variable {e : ExtendsFixed g W} {pos : 0 < n}
    {H : (fixedRow s pos).toWeakModule.Hom (along e).toWeakModule}
    (axis : AxisData e z b s r P pos H) (per : g^n = 1)

include axis

theorem outgoing_translation (w : B) (j : ℕ) :
    P ((W.L (-1)^j) w) = (Lm1 (fixedRow s pos).toWeakModule ^ j) (P w) := by
  have one (v : B) : P (W.L (-1) v) = Lm1 (fixedRow s pos).toWeakModule (P v) := by
    rw [axis.pass.stress]
    change s.twist.YM V.conformalVector _ _ =
      mode (restrictedY s (orbifoldVOA (Subgroup.zpowers g)).conformalVector) 0 _
    rw [restricted_mode]
    simp only [neg_add_cancel,zero_mul]
    rfl
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ',End.mul_apply,one,ih,pow_succ',End.mul_apply]

theorem outgoing_horizontal (w : B) (u : (orbifold (Subgroup.zpowers g)).carrier) (q : ℤ) :
    P (W.smul (e.f u) q w) = horizontal s (q:ℂ) u.val (P w) := by
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have eq : (((n:ℤ)*q:ℤ):ℂ)/n = q := by push_cast; field_simp
  have a := on_grid (s := s) pos ((n:ℤ)*q) u.val
  rw [eq] at a
  rw [a,axis.act]

theorem outgoing_axis (p : ℤ) (w : B) (u : (orbifold (Subgroup.zpowers g)).carrier)
    (q : ℤ) :
    (outgoing axis per p).val (q:ℂ) w u.val = P (W.smul w q (e.f u)) := by
  let X := fixedRow s pos
  let Y := horizontalIO s pos per
  let term (j : ℕ) := (Lm1 X.toWeakModule ^ j) (horizontal s ((q:ℂ)+j) u.val (P w))
  obtain ⟨K,hK⟩ := Y.property.truncation u.val (P w) (q:ℂ)
  have cut (j : ℕ) (hj : K.toNat ≤ j) : Y.val ((q:ℂ)+j) 0 u.val (P w) = 0 := by
    simpa using hK j (by omega) 0
  have a : P (W.smul w q (e.f u)) =
      ∑ᶠ j : ℕ, omegaPhase p (q:ℂ) • sc j • term j := by
    rw [skew_mode,map_finsum P (skew_summand_finite W w (e.f u) q)]
    refine finsum_congr fun j => ?_
    rw [map_smul,map_smul,T_eq_Lneg1,Y_apply_eq_smul,
      show -(-q-1-(j:ℤ))-1 = q+j by ring,outgoing_translation axis,outgoing_horizontal axis,
      Int.cast_add,Int.cast_natCast,skew_sign p,smul_smul,smul_smul]
    unfold term sc
    congr 1
    ring
  change (omegaEquiv _ _ _ p Y).val (q:ℂ) 0 (P w) u.val = _
  rw [skew_plain Y p (fun _ _ => rfl),Y.property.skewK_eq_sum _ _ _ _ _ K.toNat cut,
    smul_sum,a,finsum_eq_sum_of_support_subset _ (s := range K.toNat)]
  · rfl
  · intro j hj
    by_contra no
    have zero : horizontal s ((q:ℂ)+j) u.val (P w) = 0 :=
      cut j (le_of_not_gt (fun h => no (mem_range.mpr h)))
    exact hj (by simp [term,zero])

theorem outgoing_span (sv : V.IsSimple) (p : ℤ) (j : Fin n)
    {w v} (bw : w ∈ part z b) (nw : w ≠ 0)
    (av : v ∈ part g (Fractional.root n^j.val)) (nv : v ≠ 0) :
    Submodule.span ℂ {x | ∃ (k : ℤ) (y : B) (u : A),
      y ∈ part z b ∧ u ∈ part g (Fractional.root n^j.val) ∧
      x = (outgoing axis per p).val ((k:ℂ)/n) y u} = piece s r j := by
  let Z := outgoing axis per p
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨k,y,u,_,au,rfl⟩
    by_cases ne : Z.val ((k:ℂ)/n) y u = 0
    · change Z.val ((k:ℂ)/n) y u ∈ piece s r j
      rw [ne]
      exact Submodule.zero_mem _
    exact End.mem_eigenspace_iff.mpr (outgoing_support axis per p au ne).1
  obtain ⟨q,nq⟩ := outgoing_live axis per sv p j bw nw av nv
  have ax := (outgoing_support axis per p av nq).1
  let S := Submodule.span ℂ {x | ∃ (k : ℤ) (y : B) (u : A),
    y ∈ part z b ∧ u ∈ part g (Fractional.root n^j.val) ∧ x = Z.val ((k:ℂ)/n) y u}
  have all (t : ℂ) (y : B) (u : A) (by' : y ∈ part z b)
      (au : u ∈ part g (Fractional.root n^j.val)) : Z.val t y u ∈ S := by
    by_cases ne : Z.val t y u = 0
    · rw [ne]
      exact S.zero_mem
    obtain ⟨k,rfl⟩ := (outgoing_support axis per p au ne).2
    exact Submodule.subset_span ⟨k,y,u,by',au,rfl⟩
  apply axis.pass.row.generate j _ (End.mem_eigenspace_iff.mpr ax) nq
  intro u fu k
  let t : (orbifold (Subgroup.zpowers g)).carrier := ⟨u,fixed_mem g fu⟩
  have left (l : ℤ) : mode ((along e).YM t) l w ∈ part z b := by
    change W.smul (e.f t) l w ∈ part z b
    simpa only [one_mul] using multiply (fixed.mpr (axis.fixed t)) bw l
  have right : mode ((fixedSource g).YM t) k v ∈ part g (Fractional.root n^j.val) := by
    change V.smul u k v ∈ part g (Fractional.root n^j.val)
    simpa only [one_mul] using multiply (fixed.mpr fu) av k
  have c := Z.property.commutator t w v k q
  change mode (restrictedY s t) k (Z.val q w v) - _ = _ at c
  rw [restricted_mode] at c
  rw [sub_eq_iff_eq_add.mp c]
  refine S.add_mem ?_ (all _ _ _ bw right)
  exact VOA.Huang.BottomRecovery.finsum_mem_submodule S _ fun l =>
    S.smul_mem _ (all _ _ _ (left l) av)

#print axioms outgoing_axis
#print axioms outgoing_span
end MonsterRoute.PowerSectors.Desc
end
