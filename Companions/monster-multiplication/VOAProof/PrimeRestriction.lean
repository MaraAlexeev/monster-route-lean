import PrimePositive
import PrimeGrading
import FixedRestriction

/-! Restrict a grading to its actual subextension. Opposite products
still reach the vacuum, by projecting the ambient single-mode span. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.Moonshine.SigmaExist Products Products.Clifford Fractional.Column
open scoped Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {X U F : Obj} {G : Type} [AddCommGroup G] [Fintype G]

namespace Grading
variable (P : Grading X.V G)

theorem off {i x} (h : P.toBlocks.In i x) (k) (ne : k ≠ i) : P.p k x = 0 := by
  have z := P.other k i ne x
  rw [h] at z
  exact z

theorem in_range (i x) : x ∈ LinearMap.range (P.p i) ↔ P.toBlocks.In i x :=
  ⟨fun ⟨y,e⟩ => e ▸ P.same i y,fun h => ⟨x,h⟩⟩

variable (K : AddSubgroup G) (l : Inclusion F.V X.V)
  (range : ∀ x, x ∈ LinearMap.range l.f ↔ ∀ i, i ∉ K → P.p i x = 0)

include range in
theorem lift {i x} (hi : i ∈ K) (h : P.toBlocks.In i x) : x ∈ LinearMap.range l.f :=
  (range x).mpr fun j ne => P.off h j (fun e => ne (e.symm ▸ hi))

def restrict (j : Inclusion U.V F.V) (simple : X.V.IsSimple)
    (base : ∀ x, P.toBlocks.In 0 (l.f x) ↔ x ∈ LinearMap.range j.f)
    (range : ∀ x, x ∈ LinearMap.range l.f ↔ ∀ i, i ∉ K → P.p i x = 0) : Graded j K where
  part i := (LinearMap.range (P.p i.val)).comap l.f
  total := by
    let T := ⨆ i : K, (LinearMap.range (P.p i.val)).comap l.f
    apply top_unique
    intro x _
    have t : l.f x ∈ T.map l.f := by
      apply P.toBlocks.total_of_add (l.f x) (fun y => y ∈ T.map l.f)
        (fun _ _ a b => Submodule.add_mem _ a b)
      intro i
      by_cases h : i ∈ K
      · obtain ⟨v,e⟩ := P.lift K l range h (P.same i (l.f x))
        refine ⟨v,?_,e⟩
        exact (le_iSup (fun i : K => (LinearMap.range (P.p i.val)).comap l.f) ⟨i,h⟩)
          (show l.f v ∈ LinearMap.range (P.p i) from ⟨l.f x,e.symm⟩)
      · rw [(range _).mp ⟨x,rfl⟩ i h]
        exact zero_mem _
    obtain ⟨v,m,e⟩ := t
    exact l.inj e ▸ m
  base := by
    ext x
    exact (P.in_range 0 _).trans (base x)
  mul := by
    intro i k x hx y hy m
    change l.f _ ∈ LinearMap.range (P.p (i.val+k.val))
    rw [l.hom.map_smul,P.in_range]
    exact P.product ((P.in_range i.val _).mp hx) ((P.in_range k.val _).mp hy) m
  opposite := by
    intro i T all
    obtain ⟨v,hv,nv⟩ := P.live i.val
    obtain ⟨y,ey⟩ := P.lift K l range i.property hv
    let S := modeSpan (adjointWeakModule X.V) {v}
    have top : S = ⊤ := by
      refine (simple.2 S (fun u x m hx => act_mem_modeSpan _ _ u m hx)).resolve_left ?_
      exact fun e => nv (e.le (subset_modeSpan _ _ rfl))
    have inc : S ≤ (T.map l.f).comap (P.p 0) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u,k,x,hx,rfl⟩
      have e : x = v := hx
      subst x
      change P.p 0 (X.V.smul u k v) ∈ T.map l.f
      apply P.toBlocks.total_of_add u (fun a => P.p 0 (X.V.smul a k v) ∈ T.map l.f)
        (fun _ _ a b => by rw [X.V.smul_add_left,map_add];exact Submodule.add_mem _ a b)
      intro b
      have prod := P.product (P.same b u) hv k
      by_cases eq : b+i.val = 0
      · have e : b = -i.val := eq_neg_of_add_eq_zero_left eq
        subst b
        obtain ⟨a,ea⟩ := P.lift K l range (K.neg_mem i.property) (P.same _ u)
        rw [neg_add_cancel] at prod
        rw [prod]
        refine ⟨_,all a (show l.f a ∈ LinearMap.range (P.p (-i.val)) from ⟨u,ea.symm⟩)
          y (show l.f y ∈ LinearMap.range (P.p i.val) from
            (P.in_range _ _).mpr (ey.symm ▸ hv)) k,?_⟩
        rw [l.hom.map_smul,ea,ey]
      · rw [P.off prod 0 (Ne.symm eq)]
        exact zero_mem _
    have t : P.p 0 X.V.vacuum ∈ T.map l.f := inc (top.ge trivial)
    rw [P.unit,← l.hom.map_vacuum] at t
    obtain ⟨x,m,e⟩ := t
    exact l.inj e ▸ m

end Grading

#print axioms Grading.restrict
end MonsterRoute.Canonical.Subdivision
