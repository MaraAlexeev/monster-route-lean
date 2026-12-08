import HighestCharge
import ModuleOscillators

/-! Every admissible module is spanned by adjoint images. The integral
dual basis uncouples the oscillators, and perfectness also lets us remove
every simultaneous charge by an actual lattice vector. -/
noncomputable section
namespace MonsterRoute.Canonical.LatticeData
open VOA VOA.VertexOperatorAlgebra Module VOA.Classification.COne
open VOA.Classification.COne.LatRec
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {L : VOA.IntegralLattice.{0}}
    (d : LatticeData V L)

variable (N : AdmissibleModule V M)

private theorem commute (a b : L.carrier) (p q : ℤ) (ne : p+q ≠ 0) (x : M) :
    mode (N.YM (d.h a)) p (mode (N.YM (d.h b)) q x) =
      mode (N.YM (d.h b)) q (mode (N.YM (d.h a)) p x) := by
  have t := d.comm N.toWeakModule a b p q x
  rw [ite_eq_right ne,zero_smul,sub_eq_zero] at t
  exact t

private theorem ground {ι : Type} [Fintype ι] (b : Basis ι ℤ L.carrier) (x : M)
    (pos : ∀ j i, 0 < i → mode (N.YM (d.h (b j))) i x = 0) :
    x ∈ ModuleVacuum.generated N.toWeakModule := by
  let H := fun j i => mode (N.YM (d.h (b j))) i
  let K := ⨅ j, ⨅ i, ⨅ (_ : 0 < i), LinearMap.ker (H j i)
  have iff (y : M) : y ∈ K ↔ ∀ j i, 0 < i → H j i y = 0 := by
    simp only [K,Submodule.mem_iInf,LinearMap.mem_ker]
  refine joint_decompose (fun j => H j 0) (fun j => d.spectrum N (b.ne_zero j)) ?_ K _
    ?_ (fun w y hy => d.highest_basis N.toWeakModule b w y ((iff y).mp hy)) ((iff x).mpr pos)
  · intro i j y
    have t := d.comm N.toWeakModule (b i) (b j) 0 0 y
    simp only [Int.cast_zero,zero_mul,ite_self,zero_smul,sub_eq_zero] at t
    exact t
  · intro i y hy
    apply (iff _).mpr
    intro j k hk
    change mode (N.YM (d.h (b j))) k (mode (N.YM (d.h (b i))) 0 y) = 0
    rw [d.commute N _ _ _ _ (by omega),show mode (N.YM (d.h (b j))) k y = 0 from (iff y).mp hy j k hk,map_zero]

include d in
theorem total {ι : Type} [Fintype ι] (b : Basis ι ℤ L.carrier) :
    ModuleVacuum.generated N.toWeakModule = ⊤ := by
  classical
  choose dual hd using fun i => d.perfect (b.coord i)
  have pair (i j) : L.form (b i) (dual j) = if i = j then 1 else 0 := by
    rw [hd]
    simp [Finsupp.single_apply]
  let n := fun p : ι × ℕ => (p.2 : ℤ) + 1
  let B := fun p => mode (N.YM (d.h (b p.1))) (n p)
  let C := fun p => mode (N.YM (d.h (dual p.1))) (-(n p))
  have positive (p) : 0 < n p := by dsimp [n]; omega
  refine oscillator_span B C (fun p => (n p : ℂ))
    (fun p => Int.cast_ne_zero.mpr (positive p).ne') ?_ ?_ ?_ ?_ ?_ _
    (fun p _ m => ModuleVacuum.stable _ _ m) ?_
  · intro p x
    have t := d.comm N.toWeakModule (b p.1) (dual p.1) (n p) (-n p) x
    rw [pair,ite_eq_left rfl,Int.cast_one,mul_one,ite_eq_left (by omega),sub_eq_iff_eq_add,add_comm] at t
    exact t
  · intro p q ne x
    by_cases e : p.1 = q.1
    · apply d.commute
      dsimp only [n]
      have : p.2 ≠ q.2 := fun h => ne (Prod.ext e h)
      omega
    have t := d.comm N.toWeakModule (b p.1) (dual q.1) (n p) (-n q) x
    rw [pair,ite_eq_right e,Int.cast_zero,mul_zero,ite_self,zero_smul,sub_eq_zero] at t
    exact t
  · exact fun p q => d.commute N _ _ _ _ (ne_of_gt (add_pos (positive p) (positive q)))
  · exact fun p x => (d.rep N (b.ne_zero p.1)).nilp x (n p) (positive p)
  · intro x
    choose k hk using fun j => (d.rep N (b.ne_zero j)).bdd x
    refine ⟨Finset.univ.biUnion (fun j => (Finset.range (k j)).image (Prod.mk j)),?_⟩
    rintro ⟨j,m⟩ out
    have ge : k j ≤ m := by
      by_contra! lt
      exact out (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_image.mpr
        ⟨m,Finset.mem_range.mpr lt,rfl⟩⟩)
    exact hk j (n (j,m)) (by dsimp [n]; omega)
  · intro x h
    apply d.ground N b
    intro j i hi
    have e : i = n (j,(i-1).toNat) := by dsimp [n]; omega
    rw [e]
    exact h (j,(i-1).toNat)

include d in
theorem copies : Copies V := ModuleVacuum.copies fun N => d.total N (VOA.IntegralLattice.latticeBasis L)

include d in
theorem module_properties (simple : V.IsSimple) : AdmissiblyRational V ∧ Holomorphic V :=
  ⟨Copies.rational simple d.copies,Copies.holomorphic simple d.copies⟩

#print axioms module_properties
end MonsterRoute.Canonical.LatticeData
