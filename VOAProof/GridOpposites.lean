import MatchReturns

/-! Every row of a matched grid has an actual product with its inverse.
On the shared column, exchange gives every prescribed return and hence
the original destination multiplication with its exact normalization. -/
noncomputable section
namespace MonsterRoute.Opposite
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
open PowerSectors PowerSectors.Desc VOA.LogTensor
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {V : VertexOperatorAlgebra A} {g : Aut V} {n i j : ℕ} [NeZero n]
    {s : Sample (g^i) n} {r : End ℂ s.carrier}
local notation "pos" => (NeZero.pos n)
variable {B : Type} [AddCommGroup B] [Module ℂ B] {W : VertexOperatorAlgebra B}
    {t : Sample (g^j) n} {a : End ℂ t.carrier}
    {z : Aut W} {b : ℂ} {e : ExtendsFixed g W}
    {F : InvariantForm V} {Q : InvariantForm W}
local notation "X" => (fixedRow s pos)
local notation "Y" => (fixedRow t pos)
local notation "U" => (orbifoldVOA (Subgroup.zpowers g))
local notation "R" => (along e)

theorem negative_power {M : Type} [Monoid M] {u : M} (per : u^n = 1) (i : Fin n) :
    u^(-i).val * u^i.val = 1 := by
  have h : u^(-i+i).val = u^(-i).val * u^i.val := by
    change u^(((-i).val+i.val)%n) = _
    rw [← pow_eq_pow_mod _ per,pow_add]
  rw [← h,neg_add_cancel,Fin.val_zero,pow_zero]

theorem labelled {d : ℂ} (hd : d = b⁻¹)
    {P : B →ₗ[ℂ] s.carrier} {T : B →ₗ[ℂ] t.carrier} {per : g^n = 1}
    {data : ThreePoints F Q s r P z b} {other : ThreePoints F Q t a T z d}
    {Z : IntertwiningOperator R X (fixedSource g)} {O : IntertwiningOperator R Y (fixedSource g)}
    (law : RowProducts e z b F Q s r P pos per data Z)
    (invLaw : RowProducts e z d F Q t a T pos per other O)
    (sv : Good (pack V)) (inverse : g^j = (g^i)⁻¹)
    (iv : F.IsFullyInvariant) (rd : F.leftRadical = ⊥)
    (iq : Q.IsFullyInvariant) (rq : Q.leftRadical = ⊥)
    (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    (fx : ∀ u, z u = u ↔ u ∈ LinearMap.range e.f) :
    ∃ D : Identification s t, Rotates D r a ∧ ∀ y ∈ part z b⁻¹, ∀ q x,
      (turned D per (sourceForm g iv rd)).val q (T y) x = Z.val q y x := by
  subst d
  exact extend_returns law invLaw sv inverse iv rd iq rq pz nb rb fx

theorem grid_opposites (sv : Good (pack V)) (G : ReturnGrid e n) (forms : G.MatchedForms)
    (k : Fin n) :
    ∃ D : Identification (G.rows k).X (G.rows (-k)).X,
      Rotates D (G.rows k).R (G.rows (-k)).R ∧
      (∀ x y, x ≠ 0 → y ≠ 0 → ∃ q,
        (oppositeIO _ _ D G.per (sourceForm g forms.iv forms.rd)).val q x y ≠ 0) ∧
      (∀ y ∈ part G.z (G.a^k.val)⁻¹, ∀ q x,
        (turned D G.per (sourceForm g forms.iv forms.rd)).val q ((G.rows (-k)).L y) x =
          (G.rows k).Z.val q y x) ∧
      ∀ y ∈ part G.z (G.a^k.val)⁻¹, ∀ w ∈ part G.z (G.a^k.val), ∀ q : ℤ,
        ∃ v : (orbifold (Subgroup.zpowers g)).carrier,
          (turned D G.per (sourceForm g forms.iv forms.rd)).val (q:ℂ)
            ((G.rows (-k)).L y) ((G.rows k).L w) = v.val ∧ W.smul y q w = e.f v := by
  have nb := pow_ne_zero k.val (G.pr.ne_zero (NeZero.ne n))
  have hd : G.a^(-k).val = (G.a^k.val)⁻¹ :=
    mul_right_cancel₀ nb ((negative_power G.pr.pow_eq_one k).trans (inv_mul_cancel₀ nb).symm)
  have inv : g^(-k).val = (g^k.val)⁻¹ := eq_inv_of_mul_eq_one_left (negative_power G.per k)
  obtain ⟨D,rot,h⟩ := labelled hd (G.rows k).law (G.rows (-k)).law sv inv
    forms.iv forms.rd forms.iq forms.rq ((congrArg (fun m => G.z^m) G.oz.symm).trans (pow_orderOf_eq_one _)) nb
    (by rw [pow_right_comm,G.pr.pow_eq_one,one_pow]) G.fx
  refine ⟨D,rot,fun _ _ nx ny => every_pair _ _ D G.per _ nx ny,h,?_⟩
  intro y hy w hw q
  rw [h y hy]
  exact (G.rows k).law.axis y hy w hw q

#print axioms grid_opposites
end MonsterRoute.Opposite
end
