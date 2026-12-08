import Design

/-! Both codes use the same set of 24 labels. Two labels mark the
deleted positions, eleven name rows, and eleven name columns. -/
noncomputable section
namespace MonsterRoute.Canonical.Kissing
open Five Finset

abbrev RName := Option ↥edges
abbrev CName := V ⊕ ↥family
abbrev Slot := Bool ⊕ RName ⊕ CName

def incident : RName → CName → Prop
  | none, .inl _ => True
  | none, .inr _ => False
  | some e, .inl k => k ∈ e.val
  | some e, .inr g => e.val ∈ g.val

structure Chart {W : Bin} (s : Side W) where
  m : Mark s.plane
  normal : m.Normal

namespace Chart
variable {W : Bin} {s : Side W} (z : Chart s)

theorem getEdge (e : ↥edges) : ∃ i ∈ z.m.T, z.m.edge i = e.val :=
  mem_image.mp (z.m.all_edges.symm ▸ e.property)
theorem getGraph (g : ↥family) : ∃ j ∈ z.m.U, z.m.trace j = g.val := by
  apply mem_image.mp
  rw [show z.m.U.image z.m.trace = family from z.normal]
  exact g.property

def r : RName → E
  | none => z.m.o
  | some e => (z.getEdge e).choose
def c : CName → E
  | .inl k => z.m.atP k
  | .inr g => (z.getGraph g).choose

theorem rm (i) : z.r i ∈ s.A := by
  cases i with
  | none => exact z.m.mem
  | some e => exact (mem_erase.mp (z.getEdge e).choose_spec.1).2
theorem cm (j) : z.c j ∈ s.opp.A := by
  cases j with
  | inl k => exact z.m.inJ k
  | inr g => exact (mem_sdiff.mp (z.getGraph g).choose_spec.1).1

theorem r_sur {i} (h : i ∈ s.A) : ∃ t, z.r t = i := by
  by_cases a : i = z.m.o
  · exact ⟨none,a.symm⟩
  have b : i ∈ z.m.T := mem_erase.mpr ⟨a,h⟩
  let e : ↥edges := ⟨_,z.m.is_edge b⟩
  exact ⟨some e,z.m.edge_inj (z.getEdge e).choose_spec.1 b (z.getEdge e).choose_spec.2⟩
theorem c_sur {j} (h : j ∈ s.opp.A) : ∃ t, z.c t = j := by
  by_cases a : j ∈ s.plane.r z.m.o
  · obtain ⟨k,e⟩ := z.m.at_sur a
    exact ⟨.inl k,e⟩
  have b : j ∈ z.m.U := mem_sdiff.mpr ⟨h,a⟩
  have u : z.m.trace j ∈ family := by
    rw [← show z.m.U.image z.m.trace = family from z.normal]
    exact mem_image_of_mem _ b
  let g : ↥family := ⟨_,u⟩
  exact ⟨.inr g,z.m.trace_inj (z.getGraph g).choose_spec.1 b (z.getGraph g).choose_spec.2⟩

theorem incidence (i j) : z.c j ∈ s.block (z.r i) ↔ incident i j := by
  change z.c j ∈ s.plane.r (z.r i) ↔ _
  cases i with
  | none =>
    cases j with
    | inl k => exact iff_true_intro (z.m.onP k)
    | inr g => exact iff_false_intro (mem_sdiff.mp (z.getGraph g).choose_spec.1).2
  | some e =>
    obtain ⟨u,v⟩ := (z.getEdge e).choose_spec
    cases j with
    | inl k =>
      change z.m.atP k ∈ s.plane.r (z.getEdge e).choose ↔ k ∈ e.val
      rw [← z.m.edge_mem,v]
    | inr g =>
      obtain ⟨a,b⟩ := (z.getGraph g).choose_spec
      change (z.getGraph g).choose ∈ s.plane.r (z.getEdge e).choose ↔ e.val ∈ g.val
      rw [← z.m.trace_mem u a,v,b]

def place : Slot → E
  | .inl false => s.a
  | .inl true => s.b
  | .inr (.inl i) => z.r i
  | .inr (.inr j) => z.c j

theorem onto : Function.Surjective z.place := by
  intro i
  by_cases d : i ∈ s.D
  · by_cases a : i = s.a
    · exact ⟨.inl false,a.symm⟩
    obtain ⟨k,e⟩ := z.r_sur (mem_erase.mpr ⟨a,d⟩)
    exact ⟨.inr (.inl k),e⟩
  by_cases b : i = s.b
  · exact ⟨.inl true,b.symm⟩
  obtain ⟨k,e⟩ := z.c_sur (mem_erase.mpr ⟨b,(s.outside _).mpr d⟩)
  exact ⟨.inr (.inr k),e⟩

def numbering : Slot ≃ E :=
  Equiv.ofBijective z.place ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨z.onto,by
      simp only [Slot,RName,CName,E,Fintype.card_sum,Fintype.card_bool,Fintype.card_option,
        Fintype.card_coe,Fintype.card_fin,family_card,show edges.card = 10 by decide +kernel]⟩)

theorem r_inj : Function.Injective z.r := by
  intro i j h
  have e : (Sum.inr (Sum.inl i) : Slot) = Sum.inr (Sum.inl j) := z.numbering.injective h
  exact Sum.inl.inj (Sum.inr.inj e)

variable {B : Bin} {t : Side B} (w : Chart t)
def change : Equiv.Perm E := z.numbering.symm.trans w.numbering
theorem same (k : Slot) : z.change w (z.place k) = w.place k :=
  congrArg w.numbering (z.numbering.symm_apply_apply k)
theorem same_a : z.change w s.a = t.a := z.same w (.inl false)
theorem same_b : z.change w s.b = t.b := z.same w (.inl true)
theorem same_r (i) : z.change w (z.r i) = w.r i := z.same w (.inr (.inl i))
theorem same_c (j) : z.change w (z.c j) = w.c j := z.same w (.inr (.inr j))

theorem casesE (k : E) : k = s.a ∨ k = s.b ∨ (∃ i, k = z.r i) ∨ (∃ j, k = z.c j) := by
  obtain ⟨(b|i|j),rfl⟩ := z.onto k
  · cases b
    · exact .inl rfl
    · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl ⟨i,rfl⟩))
  · exact .inr (.inr (.inr ⟨j,rfl⟩))

end Chart
#print axioms Chart.numbering
#print axioms Chart.incidence
end MonsterRoute.Canonical.Kissing
