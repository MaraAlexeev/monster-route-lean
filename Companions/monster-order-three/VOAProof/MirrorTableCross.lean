import MirrorTable

/-! Pass from the two separate ordinary scalar identities to
the full matrix comparison, for one acting list and one receiving list. -/
noncomputable section
open scoped TensorProduct
namespace MonsterRoute.Reflection.Single.Series
open VOA Module TensorProduct Channels Crossing Canonical.Subdivision Gluing
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 15000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {A M : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup M] [Module ℂ M]
    {V W : ZMod n → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (D : Packet V A) (R : Packet W M)

variable {U : Obj} {L : Label n → LWModule U.V} {t : ℤ}
  (E : Packet (family (U := U) L 0) A) (T : Packet (family (U := U) L t) M)
  (F : Table (U := U) L 0) (G : Table (U := U) L t)
  {P : Cocycle (Label n) Phase} {Q : Cocycle (ZMod (2*n)) Phase}

/-- The lattice carrier is shared by all rows, but its conformal grading
changes. Each projection therefore uses its own homogeneous functionals. -/
private theorem tests :
    Separates {p | ∃ i, ∃ f ∈ dual (Row (U := U) L t i), ∃ g ∈ dual (Lat n t i),
      p = (pair f g).comp (T.proj i)} := by
  intro x y h
  have e (i) : T.proj i x = T.proj i y :=
    Crossing.separates (separates _) (separates _) _ _ (fun f a g b => h _ ⟨i,f,a,g,b,rfl⟩)
  exact (total T x).symm.trans ((Finset.sum_congr rfl fun i _ => congrArg (T.inc i) (e i)).trans (total T y))

theorem duality (c : C2Cofinite U.V) (d : C2Cofinite (rankOne n))
    (grid : SplitFusion (U := U) L) (h : Agreements F G P Q) (i j k : ZMod n)
    {u v x} (hu : u ∈ LinearMap.range (E.inc i)) (hv : v ∈ LinearMap.range (E.inc j))
    (hx : x ∈ LinearMap.range (T.inc k)) :
    Duality (action E E (listFields F)) (action E T (listFields G)) u v x
      (leftPhase (Phases.tensor P Q) (Phases.line i) (Phases.line j) ((labelsAt n t).point k))
      (rightPhase (Phases.tensor P Q) (Phases.line i) (Phases.line j) ((labelsAt n t).point k)) := by
  obtain ⟨u,rfl⟩ := hu
  obtain ⟨v,rfl⟩ := hv
  obtain ⟨x,rfl⟩ := hx
  rw [left_mul,right_mul]
  refine of_span _ _ _ _ (tests T) ?_
    (span_tensors (span (Row (U := U) L 0 i)) (span (Lat n 0 i)) (E.inc i) u)
    (span_tensors (span (Row (U := U) L 0 j)) (span (Lat n 0 j)) (E.inc j) v)
    (span_tensors (span (Row (U := U) L t k)) (span (Lat n t k)) (T.inc k) x)
  rintro _ ⟨p,hp,b,hb,rfl⟩ _ ⟨q,hq,e,he,rfl⟩ _ ⟨r,hr,m,hm,rfl⟩ _ ⟨l,f,hf,g,hg,rfl⟩ z
  apply FromFactors.matches
  refine projected E T (listFields F) (listFields G) i j k _ rfl (interchange i j k)
    (add_assoc i j k) _ _ _ _ _ l (pair f g) z ?_
  rintro rfl _ rfl
  rw [list_output,list_output,list_output]
  obtain ⟨α,hp'⟩ := hp
  obtain ⟨β,hq'⟩ := hq
  obtain ⟨γ,hr'⟩ := hr
  obtain ⟨δ,hf'⟩ := hf
  obtain ⟨a,hb'⟩ := hb
  obtain ⟨o,he'⟩ := he
  obtain ⟨w,hm'⟩ := hm
  exact six c d (grid.simple _) (grid.simple _) (grid.simple _) (grid.simple _)
    (lattice_simple _ _) (lattice_simple _ _) (lattice_simple _ _) (lattice_simple _ _)
    (G i (j+k) _ rfl) (G j k _ rfl) (G j (i+k) _ (interchange i j k)) (G i k _ rfl)
    (G (i+j) k _ (add_assoc i j k)) (F i j _ rfl)
    hp' hq' hr' hb' he' hm' f hf' g _ _ _ _ z
    ((h i j k).1 p ⟨α,hp'⟩ q ⟨β,hq'⟩ r ⟨γ,hr'⟩ f ⟨δ,hf'⟩ _)
    ((h i j k).2 b ⟨a,hb'⟩ e ⟨o,he'⟩ m ⟨w,hm'⟩ g hg _)

#print axioms duality
end MonsterRoute.Reflection.Single.Series
end
