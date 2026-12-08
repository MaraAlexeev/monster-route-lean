import CentralVacuum
import OrdinaryComparison

/-! Holomorphicity of the original axis forces the ordinary test
for every transverse second axis of the same order. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.OrdinaryComparison
open VOA Channels Canonical.ZhuTest Products.Clifford Phases
universe v u
set_option maxHeartbeats 3700000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D V : Type} [AddCommGroup D] [Module ℂ D] [AddCommGroup V] [Module ℂ V]
    {W : VertexOperatorAlgebra D} {H : VertexOperatorAlgebra V}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Abelian C] [Balanced C]
    {R : Realization W C} {S : SimpleScalars C} (K : OrdinaryComparison R S)
    {n : ℕ} [NeZero n] {A B : Phases C (ZMod n)} {a : A.Onto} (b : B.Onto)
    (L : Axis A a R H)

def UnitLaw : Prop :=
  ∀ {X M} (x : K.rep X M) (u : D) (k : ℤ) v,
    (K.read (A.invertible a 0) x x ((A.one.inv ▷ X) ≫ (λ_ X).hom)).val k (L.base u) v =
      M.isMod.act u k v

variable {X : C} {M : ZMod n → LWModule W}

def fields (left : K.UnitLaw L) (models : ∀ i, K.rep (A.obj i ⊗ X) (M i))
    (central : ∀ i, loop (A.obj i) X = 𝟙 _) : L.CentralFields M where
  simple i := (K.simple (models i)).2
  op i j k p := K.read (A.invertible a i) (models j) (models k) (A.induced X i j k p)
  on_int := by
    intro i j k p l z ne
    have t : S.Pair (A.obj i) (A.obj j ⊗ X) 1 :=
      ⟨1,map_one _,A.loop_induced X a i j ((central i).trans unit.symm)⟩
    apply K.support _ _ _ _ t
    rw [← show phase l = 1 from (phase_integral _).mpr ⟨l,rfl⟩]
    exact mt (phase_eq ..).mp ne
  unit := by
    intro i u k v
    have e : A.induced X 0 i i (zero_add _) =
        (A.one.inv ▷ _) ≫ (λ_ (A.obj i ⊗ X)).hom := by
      rw [← A.induced_unit X i,← Category.assoc,← comp_whiskerRight,Iso.inv_hom_id,
        id_whiskerRight,Category.id_comp]
    rw [e]
    exact left (models i) u k v
  assoc := by
    intro i j k d e f p q r t
    exact K.associate (A.invertible a i) (A.invertible a j) (models k) (models f)
      (A.invertible a d) (models e) _ _ _ _ (A.induced_assoc X i j k d e f p q r t)

theorem exhausts (left : K.UnitLaw L) (c : C2Cofinite W)
    (sr : StronglyRational H) (hol : Holomorphic H) : A.Exhausts := by
  intro X x cent
  choose M models using fun i => K.model _ (simple_tensor (A.invertible a i) x)
  obtain ⟨i,h⟩ := (K.fields L left models cent).has_vacuum c sr hol
  exact ⟨i,(K.vacuum (models i)).mp h⟩

theorem integral_orbit (left : K.UnitLaw L) (c : C2Cofinite W)
    (sr : StronglyRational H) (hol : Holomorphic H) (d : A.Transverse B) :
    IntegralOrbit (B.row b R) := by
  intro M m N y link
  obtain ⟨X,x⟩ := K.cover M m
  choose Y t using fun i => K.cover (N i) (y i)
  have h := fun i => K.linked (B.invertible b i) x (t i) (link i)
  obtain ⟨i,⟨u⟩⟩ := hits_unit a b K.one S (K.exhausts L left c sr hol) d X
    (K.simple x).1 (h 1).1
  obtain ⟨v⟩ := (h i).2
  exact ⟨i,(K.vacuum (t i)).mpr ⟨v.symm ≪≫ u⟩⟩

#print axioms exhausts
#print axioms integral_orbit
end MonsterRoute.OppositeTensor.OrdinaryComparison
