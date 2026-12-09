import MirrorScalars
import VOA.Classification.COne.LatticeReconstruction
import ChargeSymmetry
import JointProducts

/-! A module comparison that preserves each homogeneous product up
to a factor gives a symmetric cocycle. Associativity here is the
simultaneous rebracketing of all modes in two ordinary VOAs. -/
noncomputable section
namespace MonsterRoute.Products
open VOA VOA.VertexOperatorAlgebra Canonical Module
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {A B G : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup G] {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}

theorem live_pair (s : V.IsSimple) {x y} (a : x ≠ 0) (b : y ≠ 0) :
    ∃ k, V.smul x k y ≠ 0 := by
  by_contra! h
  exact a (Classification.COne.LatRec.eq_zero_of_smul_eq_zero s h b)

structure Comparison (V : VertexOperatorAlgebra A) (W : VertexOperatorAlgebra B)
    (mem : G → A → Prop) where
  simple : V.IsSimple
  live : ∀ i, ∃ x, mem i x ∧ x ≠ 0
  prod : ∀ i j x y, mem i x → mem j y → ∀ k, mem (i+j) (V.smul x k y)
  F : A →ₗ[ℂ] B
  inj : Function.Injective F
  vir : ∀ x, F (V.L (-1) x) = W.L (-1) (F x)
  c : G → G → ℂˣ
  compare : ∀ i j x y, mem i x → mem j y → ∀ k,
    W.smul (F x) k (F y) = (c i j : ℂ) • F (V.smul x k y)

namespace Comparison
variable {mem : G → A → Prop} (D : Comparison V W mem)

theorem opposite (i j : G) (x y) (a : mem i x) (b : mem j y) (k) :
    W.smul (D.F x) k (D.F y) = (D.c j i : ℂ) • D.F (V.smul x k y) := by
  let M := (D.c j i : ℂ) • D.F
  have power (m : ℕ) (u) : M ((V.L (-1) ^ m) u) = (W.L (-1) ^ m) (M u) := by
    induction m with
    | zero => rfl
    | succ m h =>
      rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,← h]
      change (D.c j i:ℂ) • D.F (V.L (-1) _) = W.L (-1) ((D.c j i:ℂ) • D.F _)
      rw [D.vir,map_smul]
  change _ = M _
  rw [V.skew_mode,W.skew_mode,map_finsum M (skew_support_finite V x y _)]
  apply finsum_congr
  intro r
  rw [map_smul,map_smul,V.T_eq_Lneg1,W.T_eq_Lneg1,power,
    Y_apply_eq_smul,Y_apply_eq_smul,D.compare j i y x b a]
  rfl

theorem sym (i j : G) : D.c i j = D.c j i := by
  obtain ⟨x,a,nx⟩ := D.live i
  obtain ⟨y,b,ny⟩ := D.live j
  obtain ⟨k,n⟩ := live_pair D.simple nx ny
  have z : D.F (V.smul x k y) ≠ 0 := fun e => n (D.inj (e.trans (map_zero _).symm))
  exact Units.ext (smul_left_injective ℂ z
    ((D.compare i j x y a b k).symm.trans (D.opposite i j x y a b k)))

theorem law (i j l : G) :
    D.c i j * D.c (i+j) l = D.c j l * D.c i (j+l) := by
  obtain ⟨x,a,nx⟩ := D.live i
  obtain ⟨y,b,ny⟩ := D.live j
  obtain ⟨z,d,nz⟩ := D.live l
  obtain ⟨p,np⟩ := live_pair D.simple nx ny
  obtain ⟨q,nq⟩ := live_pair D.simple np nz
  let c := ((D.c j l * D.c i (j+l) : ℂˣ) : ℂ)
  let S := LinearMap.ker (LinearMap.snd ℂ A B - (c • D.F).comp (LinearMap.fst ℂ A B))
  have test (u v) : (u,v) ∈ S ↔ v = c • D.F u := sub_eq_zero
  have h := (rebracket V W S (x,D.F x) (y,D.F y) (z,D.F z)).mp (fun s t =>
    (test _ _).mpr (by
      dsimp only [act]
      rw [D.compare j l y z b d,W.smul_smul_right,
        D.compare i (j+l) x _ a (D.prod j l y z b d t),smul_smul]
      rfl)) p q
  have e := (test _ _).mp h
  dsimp only [act] at e
  rw [D.compare i j x y a b,W.smul_smul_left,
    D.compare (i+j) l _ z (D.prod i j x y a b p) d,smul_smul] at e
  have nz' : D.F (V.smul (V.smul x p y) q z) ≠ 0 := fun t => nq (D.inj (t.trans (map_zero _).symm))
  exact Units.ext (smul_left_injective ℂ nz' e)

theorem correct : ∃ a : G → ℂˣ, ∀ i j, a (i+j) = a i * a j * D.c i j :=
  (⟨D.c,D.sym,D.law⟩ : SymFactor G ℂˣ).complex_split

end Comparison
#print axioms Comparison.correct
end MonsterRoute.Products
end
