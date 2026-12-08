import CyclicSectors
import Endpoint
import Inversion
import InvolutionMaps
import Separation
import VOA.Classification.COne.LatticeSimple

/-! Separate the two explicit constructions from the general recognition
problem for cyclic orbifolds. No change to the original step predicate. -/
namespace MonsterRoute
open VOA VOA.Moonshine VOA.Moonshine.AutMonster VOA.LatGen
open Neighbour
set_option maxHeartbeats 1000000

theorem inversion_separated : CommonOnly inversionEmbedding := by
  intro f h
  obtain ⟨_,_,_,t⟩ := involution_map inversionEmbedding f h
    (Classification.COne.latticeVOAGen_isSimple leech leech_even leech_posDef)
    leech_nonzero VnatVOA_grading_one leechTheta_sq
  exact t

/-- The shared subalgebra is precisely the fixed space of a symmetry of
the same order on the other side. Every common-module map lands in it. -/
def SharedFixed {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} (e : ExtendsFixed g W) : Prop :=
  CommonOnly e ∧ ∃ z : Aut W, orderOf z = orderOf g ∧
    ∀ x, z x = x ↔ x ∈ LinearMap.range e.f

theorem shift_shared : SharedFixed shiftEmbedding :=
  ⟨shift_separated,leechDual,leech_dual_order.trans shift_period.symm,leech_dual_fixed⟩

theorem inversion_shared : SharedFixed inversionEmbedding :=
  ⟨inversion_separated,moonSign,sign_order.trans inversion_period.symm,sign_fixed⟩

/-- Unconditional results on the actual objects, with the order-two
twisted module and the automorphism group finiteness conclusion. -/
theorem explicit_extensions :
    orderOf principalShift = 30 ∧ SharedFixed shiftEmbedding ∧
    orderOf leechTheta = 2 ∧ SharedFixed inversionEmbedding ∧
    InvolutionConstruction leechTheta inversionEmbedding ∧
    Module.finrank ℂ (VnatVOA.grading 2) = 196884 ∧ Finite (Aut VnatVOA) :=
  ⟨shift_period,shift_shared,inversion_period,inversion_shared,inversion_construction,
    VnatVOA_finrank_two,ConwayNorton.M8.finite_autVnat⟩

variable {T : Type} (d : Family T (pack VnatVOA))

/-- Explicit missing bridge. This implication is intended only on a
faithful family of strongly rational holomorphic theories with the
required positivity conditions. It is a hypothesis, not a definition
of orbifold admissibility. The involution branch has extra evidence. -/
def Recognizes : Prop :=
  ∀ (x y : T) (g : Aut (d.obj x).V) (e : ExtendsFixed g (d.obj y).V),
    1 < orderOf g → SharedFixed e →
    (orderOf g = 2 → InvolutionConstruction g e) →
    d.allowed (d.obj x) (d.obj y) g e

/-- Abstract classification and Lie theory still needed independently
of recognizing the explicit constructions. -/
structure ClassificationInputs : Prop where
  low : ∀ x, d.charge x = 8 ∨ d.charge x = 16 → LatticeModel (d.obj x)
  split : Split d
  fromLeech : ∀ {n y}, d.step d.leech n y → (d.obj y).quiet → y = d.moon
  fromMoon : ∀ {n y}, d.step d.moon n y → y = d.leech ∨ y = d.moon
  normalForm : ∀ g : Aut (start 3), 0 < orderOf g → ExtendsFixed g leechVOA →
    (∃ c, g = charG c) ∨ RootCycle g

theorem frontier_of_recognition (r : Recognizes d) (c : ClassificationInputs d) :
    Frontier d inversionEmbedding where
  low := c.low
  split := c.split
  fromLeech := c.fromLeech
  fromMoon := c.fromMoon
  normalForm := c.normalForm
  shiftAdmissible := by
    have h := r (d.init 3) d.leech
    rw [d.initial,d.lattice] at h
    have big : 1 < orderOf principalShift := by rw [shift_period]; decide
    have ne : orderOf principalShift ≠ 2 := by rw [shift_period]; decide
    exact h principalShift shiftEmbedding big shift_shared (fun eq => (ne eq).elim)
  inversionAdmissible := by
    have h := r d.leech d.moon
    rw [d.lattice,d.endpoint] at h
    have big : 1 < orderOf leechTheta := by rw [inversion_period]; decide
    exact h leechTheta inversionEmbedding big inversion_shared
      (fun _ => inversion_construction)

theorem route_of_recognition {G : Type} [Group G] (r : Recognizes d)
    (c : ClassificationInputs d) (iso : Nonempty (G ≃* Aut VnatVOA)) :
    Optimum d G :=
  route_with_group d (frontier_of_recognition d r c) iso

/-- Missing VOA inputs to the finite sector calculation. A nonvacuum
untwisted constituent common to both theories supplies a module map
whose image escapes the vacuum constituent. The last implication is
the extension theorem for canonical support in the intended domain. -/
def SectorTheory : Prop :=
  ∀ (x y : T) (g : Aut (d.obj x).V) (e : ExtendsFixed g (d.obj y).V),
    1 < orderOf g →
    (∃ z : Aut (d.obj y).V, orderOf z = orderOf g ∧
      ∀ a, z a = a ↔ a ∈ LinearMap.range e.f) →
    (orderOf g = 2 → InvolutionConstruction g e) →
    ∃ (D : Type) (_add : AddCommGroup D) (s : SectorData (orderOf g) D),
      (∀ b ∈ s.H, s.π b = 0 → b ≠ 0 →
        ∃ f : (d.obj x).A →ₗ[ℂ] (d.obj y).A,
          (∀ u n a, f ((d.obj x).V.smul u.val n a) = (d.obj y).V.smul (e.f u) n (f a)) ∧
          ∃ a, f a ∉ LinearMap.range e.f) ∧
      (s.Canonical → d.allowed (d.obj x) (d.obj y) g e)

theorem recognizes_of_sectors (t : SectorTheory d) : Recognizes d := by
  intro x y g e big shared inv
  obtain ⟨D,add,s,detect,extend⟩ := t x y g e big shared.2 inv
  letI : NeZero (orderOf g) := ⟨by omega⟩
  apply extend
  apply s.canonical_of_disjoint
  intro b hb untw
  by_contra ne
  obtain ⟨f,h,a,ha⟩ := detect b hb untw ne
  exact ha (shared.1 f h a)

theorem route_of_sectors {G : Type} [Group G] (t : SectorTheory d)
    (c : ClassificationInputs d) (iso : Nonempty (G ≃* Aut VnatVOA)) :
    Optimum d G :=
  route_of_recognition d (recognizes_of_sectors d t) c iso

#print axioms recognizes_of_sectors
#print axioms route_of_sectors
#print axioms explicit_extensions
#print axioms frontier_of_recognition
#print axioms route_of_recognition
#check explicit_extensions
#check route_of_recognition
#print Recognizes
#print ClassificationInputs
end MonsterRoute
