import NoHiddenCurrent

/-! A finite family of translations of the submodule lattice forces
an atom when the translates of each proper submodule intersect in
zero. No chain condition or finite generation is required. -/
noncomputable section
namespace MonsterRoute.Products.Clifford
open VOA Canonical.ZhuTest
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {D M G : Type} [AddCommGroup D] [Module ℂ D] [AddCommGroup M] [Module ℂ M]
    {W : VertexOperatorAlgebra D} (T : WeakModule W M)
    [AddCommGroup G] [Fintype G]

def Atom (S : Submodule ℂ M) : Prop :=
  closed T S ∧ S ≠ ⊥ ∧ ∀ U, closed T U → U ≤ S → U ≠ ⊥ → S ≤ U

structure Translations (T : WeakModule W M) (G : Type) [AddCommGroup G] where
  move : G → Submodule ℂ M → Submodule ℂ M
  mono : ∀ i, Monotone (move i)
  closed_move : ∀ i S, closed T S → closed T (move i S)
  undo : ∀ i S, closed T S → move (-i) (move i S) = S
  bot : ∀ i, move i ⊥ = ⊥
  core : ∀ S, closed T S → S ≠ ⊤ → (⨅ i, move i S) = ⊥

private theorem intersection {I : Type} {U : I → Submodule ℂ M}
    (h : ∀ i, closed T (U i)) : closed T (⨅ i, U i) := by
  intro u k x hx
  exact (Submodule.mem_iInf U).mpr fun i => h i u k x ((Submodule.mem_iInf U).mp hx i)

omit [AddCommGroup G] in
private theorem isolate [Nontrivial M] (F : G → Submodule ℂ M) (h : ∀ i, closed T (F i))
    (e : (⨅ i, F i) = ⊥) : ∃ i S, closed T S ∧ S ≠ ⊥ ∧ Disjoint S (F i) := by
  classical
  suffices ∀ s : Finset G, (⨅ i ∈ s, F i) = ⊥ → ∃ i S, closed T S ∧ S ≠ ⊥ ∧ Disjoint S (F i) by
    exact this Finset.univ (by simpa)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    intro t
    by_cases z : (⨅ j ∈ s, F j) = ⊥
    · exact ih z
    have c : closed T (⨅ j ∈ s, F j) := by
      intro u k x hx
      simp only [Submodule.mem_iInf] at hx ⊢
      exact fun j m => h j u k x (hx j m)
    refine ⟨i,_,c,z,?_⟩
    rw [Finset.iInf_insert] at t
    exact disjoint_iff.mpr ((inf_comm ..).trans t)

namespace Translations
variable {T} (P : Translations T G)

omit [Fintype G] in
theorem live (i : G) {S} (h : closed T S) (n : S ≠ ⊥) : P.move i S ≠ ⊥ :=
  fun z => n ((P.undo i S h).symm.trans (by rw [z,P.bot]))

omit [Fintype G] in
theorem atom_move (i : G) {S} (h : Atom T S) : Atom T (P.move i S) := by
  refine ⟨P.closed_move i _ h.1,P.live i h.1 h.2.1,fun U c l n => ?_⟩
  have t := h.2.2 _ (P.closed_move (-i) _ c)
    ((P.mono (-i) l).trans (P.undo i S h.1).le) (P.live (-i) c n)
  exact (P.mono i t).trans (by simpa using (P.undo (-i) U c).le)

include P in
theorem atom [Nontrivial M] : ∃ S, Atom T S := by
  obtain ⟨x,nx⟩ := exists_ne (0:M)
  obtain ⟨N,c,out,m⟩ := avoid T x nx
  obtain ⟨i,W,h,n,d⟩ := isolate T (fun i => P.move i N) (fun i => P.closed_move i _ c)
    (P.core N c (fun z => out (z.ge trivial)))
  let B := P.move (-i) W
  have b := P.closed_move (-i) _ h
  have nz := P.live (-i) h n
  have dis : Disjoint N B := by
    let K := N ⊓ B
    have k : closed T K := fun u l y t => ⟨c u l y t.1,b u l y t.2⟩
    apply disjoint_iff.mpr
    by_contra no
    apply P.live i k no
    apply eq_bot_iff.mpr
    apply d
    · exact (P.mono i (show K ≤ B from inf_le_right)).trans (by simpa using (P.undo (-i) W h).le)
    · exact P.mono i inf_le_left
  have contains (U) (s : closed T U) (l : U ≤ B) (a : U ≠ ⊥) : x ∈ N ⊔ U := by
    by_contra no
    have q : closed T (N ⊔ U) := by
      intro u k y t
      obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp t
      rw [WeakModule.act_def,map_add]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (c u k v hv)) (Submodule.mem_sup_right (s u k w hw))
    exact a (eq_bot_iff.mpr (dis ((show U ≤ N ⊔ U from le_sup_right).trans (m _ q no le_sup_left)) l))
  obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp (contains B b le_rfl nz)
  let I := {U : Submodule ℂ M // closed T U ∧ U ≤ B ∧ U ≠ ⊥}
  let S := ⨅ j : I, j.val
  have mem : v ∈ S := by
    refine (Submodule.mem_iInf (fun j : I => j.val)).mpr fun j => ?_
    obtain ⟨w,hw,y,hy,t⟩ := Submodule.mem_sup.mp (contains _ j.property.1 j.property.2.1 j.property.2.2)
    have eq : v-y = w-u := by
      calc v-y = (u+v)-(w+y)+(w-u) := by abel
           _ = w-u := by rw [e,t,sub_self,zero_add]
    have z : v-y = 0 := Submodule.disjoint_def.mp dis _ (eq.symm ▸ N.sub_mem hw hu)
      (B.sub_mem hv (j.property.2.1 hy))
    exact (sub_eq_zero.mp z).symm ▸ hy
  have l : S ≤ B := iInf_le (fun j : I => j.val) ⟨B,b,le_rfl,nz⟩
  refine ⟨S,intersection T (fun j : I => j.property.1),?_,fun U t q a =>
    iInf_le (fun j : I => j.val) ⟨U,t,q.trans l,a⟩⟩
  intro z
  have w : v = 0 := z.le mem
  rw [w,add_zero] at e
  exact out (e ▸ hu)

#print axioms atom
end Translations
end MonsterRoute.Products.Clifford
