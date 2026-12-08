import RelativeEnergy

/-! Above the lowest level there are no new highest vectors,
even modulo a subspace closed under the creation operators. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products Canonical
set_option maxHeartbeats 900000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
  {g : Aut V} {N : ℕ} {I : Type} [Fintype I] (D : I → Sample g N)
local notation "P" => Tuple D

theorem relative_level (pos : 0 < N) (per : g^N = 1)
    (F : Frame V) (r : Axis → ℕ) (ph : ∀ i, 0 < r i ∧ r i < N ∧
      (F.b i).val ∈ g.twistedEigenspace N (r i))
    (sr : StronglyRational V) (hol : Holomorphic V) (c : V.centralCharge = 24)
    {S : Submodule ℂ P} {y : P} (up : RaisesInto D S) (down : LowersInto D S y)
    (t : ℂ) (nz : t ≠ 0) (level : ∀ i, y i ∈ (D i).twist.weight ((D i).w + t)) :
    y ∈ S := by
  have sum := S.sum_mem (t := Finset.univ) (fun i _ =>
    relative_pair D F pos i (ph i).1 (ph i).2.1 (ph i).2.2 up down)
  simp only [Finset.sum_sub_distrib,← Finset.sum_smul,← Finset.sum_div] at sum
  have eq : ∑ i, op D (V.smul (F.b i) (-1) (F.d i)) N y = (2:ℂ) • op D V.conformalVector N y := by
    exact (show ∑ i, stateMap D N y (V.smul (F.b i) (-1) (F.d i)) =
      (2:ℂ) • stateMap D N y V.conformalVector by rw [← map_sum,← Frame.casimir,F.sugawara sr hol c,map_smul])
  rw [eq] at sum
  have e : (2:ℂ) • op D V.conformalVector N y -
      ((∑ i, (r i:ℂ)*(N-r i))/(2*N^2)) • y = (2*t) • y := by
    funext i
    have live : (D i).twist.weight (D i).w ≠ ⊥ := fun h =>
      (D i).ne (by have m := (D i).mem; rwa [h,Submodule.mem_bot] at m)
    have w := energy_formula (D i).twist F pos per sr hol c r ph (D i).low live
    have k : ((∑ i, (r i:ℂ)*(N-r i))/(2*N^2)) = 2*(D i).w := by rw [w]; ring
    simp only [Pi.sub_apply,Pi.smul_apply,k]
    have h : (op D V.conformalVector N y) i = ((D i).w+t) • y i :=
      (D i).twist.L0_weight _ _ (level i)
    rw [h]
    module
  rw [e] at sum
  exact (S.smul_mem_iff (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) nz)).mp sum

#print axioms relative_level
end MonsterRoute.Fractional
