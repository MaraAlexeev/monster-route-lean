import FirstSector
import FiniteSources

/-! Apply cyclic rigidity to the actual edge definition. The first twist
is enough, including at composite order. This is a recognition criterion,
not an assertion that every such placement in Moonshine exists. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine AutMonster Products
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {n : ℕ}

abbrev fixedTheory (g : Aut V) := orbifoldVOA (Subgroup.zpowers g)

def integral (T : TwistedModule g n M) := ⨆ i : ℤ, T.weight (i:ℂ)

def firstModes (T : TwistedModule g n M)
    (u : (orbifold (Subgroup.zpowers g)).carrier) (i : ℤ) (x : M) :=
  T.YM u.val ((n:ℤ)*i) x

def eligibleFirst (T : TwistedModule g n M) : Prop :=
  (∀ S : Submodule ℂ M, (∀ u j x, x ∈ S → T.YM u j x ∈ S) → S = ⊥ ∨ S = ⊤) ∧
  (∃ a : ℕ, 0 < a ∧ T.weight ((a:ℂ)/n) ≠ ⊥ ∧
      ∀ w, T.weight w ≠ ⊥ → ∃ d : ℕ, w = (a:ℂ)/n + (d:ℂ)/n)

def usesFirst (T : TwistedModule g n M) (Y : Obj) : Prop :=
  ∃ (z : Aut Y.V) (a : ℂ), Nonempty
    (Presentation (fixedTheory g) (firstModes T) (integral T) n z a)

theorem first_present {Y : Obj} {e : ExtendsFixed g Y.V} (cy : Cyclic n e) :
    ∃ (M : Type) (_add : AddCommGroup M) (_mod : @Module ℂ M _ _add.toAddCommMonoid)
      (T : TwistedModule g n M), eligibleFirst T ∧ usesFirst T Y := by
  obtain ⟨hn,_,z,a,pr,ord,fix,h⟩ := cy
  have t := h 1 (by decide) hn
  unfold Sector at t
  simp only [pow_one] at t
  obtain ⟨N,ad,mo,T,p,ir,wt,actp,eig,inj,live,_,sel⟩ := t
  exact ⟨N,ad,mo,T,⟨ir,wt⟩,z,a,⟨⟨hn,by rw [← ord,pow_orderOf_eq_one],pr,⟨e,fix⟩,p,
    actp,eig,fun x hx => inj x (mem.mp hx),
    by obtain ⟨x,hx,k⟩ := live; exact ⟨x,mem.mpr hx,k⟩,sel.1 (by simp)⟩⟩⟩

/-- Once the first twist is fixed, all qualifying targets agree, even
if the chosen dual eigenvalues or the higher sectors differ. -/
theorem unique_for_first (T : TwistedModule g n M) {Y Z : Obj} (hy : Good Y) (hz : Good Z)
    (p : usesFirst T Y) (q : usesFirst T Z) : point Y = point Z := by
  obtain ⟨_,_,⟨D⟩⟩ := p
  obtain ⟨_,_,⟨E⟩⟩ := q
  exact same.mpr (D.unique E hy.2.1 hz.2.1)

/-- Keep the realizability condition. No orbifold existence theorem
for all candidate twists is built into the statement. -/
def occurs (T : TwistedModule g n M) : Prop :=
  ∃ Y : Obj, Good Y ∧ Y.quiet ∧ (∃ e : ExtendsFixed g Y.V, Cyclic n e) ∧ usesFirst T Y

def placeFirst (g : Aut V) : Prop :=
  ∀ {M : Type} [AddCommGroup M] [Module ℂ M] (T : TwistedModule g (orderOf g) M),
    eligibleFirst T → occurs T →
      Placement (fixedTheory g) (firstModes T) (integral T) (orderOf g) VnatVOA

theorem recognized_iff_first (g : Aut V) : Recognized g ↔ placeFirst g := by
  constructor
  · rintro h M _ _ T _ ⟨Y,hy,q,⟨e,cy⟩,z,a,⟨D⟩⟩
    obtain ⟨j,bij⟩ := (same (X := Y) (Y := pack VnatVOA)).mp (h Y hy q e cy)
    exact D.place j bij
  intro h Y hy q e cy
  obtain ⟨N,ad,mo,T,ok,used⟩ := first_present (Y := Y) cy
  have placed := h T ok ⟨Y,hy,q,⟨e,cy⟩,used⟩
  obtain ⟨_,_,⟨D⟩⟩ := used
  exact (same (X := Y) (Y := pack VnatVOA)).mpr (D.identify hy.2.1 moon_good.2.1 placed)

def generatorTest : SourceCases → Prop
  | .inl k => placeFirst k.val
  | .inr k => placeFirst k.val

theorem generator_reduction : FurtherNeighbors ↔ ∀ i, generatorTest i := by
  rw [finite_reduction]
  exact forall_congr' (fun i => by cases i <;> exact recognized_iff_first _)

theorem full_of_generators {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (h : ∀ i, generatorTest i) : Goal G := full_of_neighbors iso (generator_reduction.mpr h)

#print axioms first_present
#print axioms unique_for_first
#check unique_for_first
#print axioms recognized_iff_first
#print axioms generator_reduction
#check generator_reduction
#print axioms full_of_generators
#check full_of_generators
end MonsterRoute.Canonical
