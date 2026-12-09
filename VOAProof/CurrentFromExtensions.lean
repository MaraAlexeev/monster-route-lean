import ThreeExtensions
import PrimeCurrent
import ForceInversion

/-! A route to the reflecting weight using just three holomorphic
trace decompositions. No modular S law for the base is assumed. -/
noncomputable section
namespace MonsterRoute.Three
open VOA Module MonsterRoute.Torsion
variable {p : ℕ} [hp : Fact p.Prime] {I : Type}
    {k : I → ℕ} {C : I → ℂ → Chart p}

theorem derived_inversion {d : Table p} (gr : Grades d)
    (conv : ∀ a j, Converges p (d a j)) (live : ∀ j, ∃ i, d 0 j i ≠ 0)
    (data : TestData k C) (extensions : Extensions k C)
    (v : I) (weight : k v = 0) (vac : ∀ z ∈ upper, C v z = entries d z) :
    Inversion d := by
  obtain ⟨g,law⟩ := simultaneous data extensions.laws
  apply force_S gr conv live g law.relations
  intro z hz
  funext x
  have h := law.S v x z hz
  simp only [col,weight,pow_zero,one_mul,vac _ hz,vac _ (invert_mem hz)] at h
  exact h

variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {L : ZMod p × ZMod p → LWModule U}

theorem live_grade (s : Spectrum L) (a j : ZMod p) : ∃ i, dimensions L a j i ≠ 0 := by
  let M := L (a,j)
  obtain ⟨k,hk⟩ := s.residue a j _ M.realized
  let i : ℤ := (a*j).val + (k-1)*p
  have nz : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have e : level p i = M.h := by
    change level p i = (L (a,j)).h
    rw [hk,level]
    unfold i
    push_cast
    field_simp
    ring
  refine ⟨i,?_⟩
  rw [dimensions,e]
  have := M.isMod.finrank M.h
  have := Submodule.nontrivial_iff_ne_bot.mpr M.realized
  exact (Module.finrank_pos (R := ℂ) (M := M.isMod.weight M.h)).ne'

theorem current_from_extensions (s : Spectrum L) (fin : C2Cofinite U)
    (charge : U.centralCharge = 24)
    (quiet : ∀ a j, a = 0 ∨ j = 0 → (L (a,j)).isMod.weight 1 = ⊥)
    (data : TestData k C) (extensions : Extensions k C)
    (v : I) (weight : k v = 0) (vac : ∀ z : UpperHalfPlane, C v z = values L z) :
    (L (1,-1)).isMod.weight (1-1/(p:ℂ)) ≠ ⊥ := by
  apply reflecting_weight s _ quiet
  refine derived_inversion (s.grades quiet)
    (fun a j z hz => (s.series fin charge a j ⟨z,hz⟩).summable)
    (live_grade s 0) data extensions v weight ?_
  intro z hz
  rw [show C v z = values L ⟨z,hz⟩ from vac ⟨z,hz⟩]
  funext a j
  exact (s.series fin charge a j ⟨z,hz⟩).tsum_eq.symm

#print axioms derived_inversion
#print axioms current_from_extensions
end MonsterRoute.Three
