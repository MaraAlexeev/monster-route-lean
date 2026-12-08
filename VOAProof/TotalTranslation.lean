import PairStress

/-! The derivative on the incoming state can be moved to the two
insertions whenever the testing state is quasi-primary. -/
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


open VOA.LogTensor VOA.LogSkew VOA.Huang.LiRegular VOA.TwistedReduction
variable {e : ExtendsFixed g W} {pos : 0 < n}
variable (Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g))
    (O : IntertwiningOperator (along e) (fixedSource g) (fixedRow s pos))
    (R : B →ₗ[ℂ] A)
open Fractional.Jet (J Short)

theorem three_zero {f g h : ℕ → ℂ} (a s : ℂ)
    (hf : Short f) (hg : Short g) (hh : Short h)
    (zero : ∀ i, f i + g i + h i = 0) :
    J a s f + J a s g + J a s h = 0 := by
  have t : Short (fun i => f i + g i) := by
    obtain ⟨d,p⟩ := hf
    obtain ⟨e,q⟩ := hg
    exact ⟨max d e,fun i hi => by simp only [p i (by omega),q i (by omega),add_zero]⟩
  rw [← Jet.plus _ _ hf hg,← Jet.plus _ _ t hh]
  exact (Jet.congr zero).trans (Jet.zero _ _)

theorem ordered_total_D (y w : B) (u : A) {v : A} (hv : V.L 1 v = 0)
    (l p : ℤ) (k : ℂ) :
    orderedRead Z O F (W.L (-1) y) w u v l p k +
    orderedRead Z O F y (W.L (-1) w) u v l p k +
    orderedRead Z O F y w (V.L (-1) u) v l p k = 0 := by
  refine three_zero _ _ (short_ordered ..) (short_ordered ..) (short_ordered ..) fun j => ?_
  let q := k+l-j
  let m := (p:ℂ)-k+j
  have eq := F.virasoro_adj (-1) (Z.val q y (O.val m w u)) v
  rw [neg_neg,hv,map_zero] at eq
  change F.form (stressMode (fixedSource g) (-1) _) v = 0 at eq
  rw [io_D Z,io_D O] at eq
  simp only [map_add,LinearMap.add_apply,← add_assoc] at eq
  exact eq

theorem fused_total_D (comm : ∀ m x, R (W.L m x) = V.L m (R x))
    (y w : B) (u : A) {v : A} (hv : V.L 1 v = 0) (l p : ℤ) (k : ℂ) :
    fusedRead (W := W) R F (W.L (-1) y) w u v l p k +
    fusedRead (W := W) R F y (W.L (-1) w) u v l p k +
    fusedRead (W := W) R F y w (V.L (-1) u) v l p k = 0 := by
  refine three_zero _ _ (short_fused ..) (short_fused ..) (short_fused ..) fun j => ?_
  have eq := F.virasoro_adj (-1) (V.smul (R (W.smul y (l+j) w)) (p-j) u) v
  rw [neg_neg,hv,map_zero,sub_eq_iff_eq_add.mp (V.L_neg_one_deriv _ _ _),← comm,
    sub_eq_iff_eq_add.mp (W.L_neg_one_deriv _ _ _)] at eq
  simp only [map_add,PreVertexAlgebra.smul_add_left,LinearMap.add_apply] at eq
  exact eq

#print axioms ordered_total_D
#print axioms fused_total_D
end MonsterRoute.PowerSectors.Desc
end
