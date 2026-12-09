import PrimeBoxBuild
import VOA.Core.QuotientVOA

/-! Project an arbitrary ideal onto a coordinate where it is nonzero.
The opposite arrow reaches the neutral coordinate. Grading then
isolates the vacuum. This works even without distinct labels. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision.Boxes
open VOA VOA.VertexOperatorAlgebra Module Gluing RowSum
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [AddCommGroup G] [Fintype G] {B : Type} [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra B} {L : G → LWModule V}

namespace Normalized
variable (A : Normalized L) (s : Spectrum L) {P : Cocycle G Phase}
    (e : A.Exchange P) (c : P.Solution)

theorem old (u k i v) :
    put L i (mode ((L i).isMod.YM u) k v) = (A.build s e c).smul (A.base u) k (put L i v) := by
  change _ = mode ((A.build s e c).Y (A.base u)) k _
  rw [A.diagonal]
  exact (act_put L u k i v).symm

def inclusion : Inclusion V (A.build s e c) where
  f := A.base
  inj := A.base_inj
  hom := ⟨rfl,fun u k v => by
    change put L 0 (A.unit (V.smul u k v)) = _
    rw [A.act,A.old s e c]
    rfl⟩
  conformal := rfl

theorem single_corrected (k : ℤ) (i j l : G) (h : i+j=l) (u v) :
    (A.build s e c).smul (put L i u) k (put L j v) =
      scalar (c.c i j) • put L l ((A.op i j l h).1 k u v) := by
  have eq := (A.fields e).product c i j _ _ (proj_same i u) (proj_same j v) (-k-1)
  exact eq.trans (congrArg (scalar (c.c i j) • ·)
    ((congrArg (fun f : End ℂ (Space L) => f (put L j v)) (A.modes (put L i u) k)).trans
      (A.single k i j l h u v)))

omit [Fintype G] in
theorem live_coeff (s : Spectrum L) (i : G) :
    ∃ (k : ℤ), ∃ u v, (A.op (-i) i 0 (neg_add_cancel i)).1 k u v ≠ 0 := by
  by_contra! no
  apply A.live i
  apply Subtype.ext
  funext z
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  change (A.op (-i) i 0 (neg_add_cancel i)).1 z u v = 0
  by_cases h : z ∈ Set.range (fun k : ℤ => (L (-i)).h+(L i).h-(L 0).h-k-1)
  · obtain ⟨k,rfl⟩ := h
    obtain ⟨a,ha⟩ := s.integral _ _ (L (-i)).realized
    obtain ⟨b,hb⟩ := s.integral _ _ (L i).realized
    obtain ⟨d,hd⟩ := s.integral _ _ (L 0).realized
    simpa only [ha,hb,hd,Int.cast_add,Int.cast_sub,Int.cast_one] using no (a+b-d-k-1) u v
  exact Channels.weight_coset (A.op (-i) i 0 (neg_add_cancel i)).2 z h u v

theorem returns (k : ℤ) (i : G) (u) (x : Space L) :
    (A.build s e c).smul (put L (-i) u) k x 0 =
      scalar (c.c (-i) i) • (A.op (-i) i 0 (neg_add_cancel i)).1 k u (x i) := by
  let f := mode ((A.build s e c).Y (put L (-i) u)) k
  change f x 0 = _
  rw [on_sum f x,Finset.sum_apply,Finset.sum_eq_single i]
  · change (A.build s e c).smul _ k (put L i (x i)) 0 = _
    rw [A.single_corrected _ _ _ _ _ _ _ (neg_add_cancel i),Pi.smul_apply,RowSum.same]
  · intro j _ ne
    have nz : 0 ≠ -i+j := fun h => ne (add_left_cancel ((neg_add_cancel i).trans h).symm)
    change (A.build s e c).smul _ k (put L j (x j)) 0 = _
    rw [A.single_corrected _ _ _ _ _ _ _ rfl,Pi.smul_apply,off L nz,smul_zero]
  · simp

theorem full (I : Submodule ℂ (Space L)) (ideal : (A.build s e c).IsIdeal I)
    (i : G) (live : ∃ x ∈ I, x i ≠ 0) : I.map (get L i) = ⊤ := by
  let K : WeakModule.Submodule' (L i).isMod.toWeakModule :=
    { carrier := I.map (get L i)
      act_mem := by
        rintro u k _ ⟨x,hx,rfl⟩
        refine ⟨_,ideal (A.base u) x k hx,?_⟩
        change get L i (mode ((A.build s e c).Y (A.base u)) k x) = _
        rw [A.diagonal]
        rfl }
  obtain ⟨x,hx,nx⟩ := live
  exact (((s.simple i).2 K).resolve_left (fun z => nx (z.le (show x i ∈ K.carrier from ⟨x,hx,rfl⟩))))

theorem reaches (I : Submodule ℂ (Space L)) (ideal : (A.build s e c).IsIdeal I)
    (nz : I ≠ ⊥) : ∃ y ∈ I, proj L 0 y = A.base V.vacuum := by
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  obtain ⟨i,ni⟩ : ∃ i, x i ≠ 0 := Classical.byContradiction fun t =>
    nx (funext fun i => Classical.byContradiction fun v => t ⟨i,v⟩)
  obtain ⟨k,u,v,ne⟩ := A.live_coeff s i
  have all := A.full s e c I ideal i ⟨x,hx,ni⟩
  obtain ⟨z,hz,h⟩ := (show v ∈ I.map (get L i) by rw [all];trivial)
  have no : (A.build s e c).smul (put L (-i) u) k z 0 ≠ 0 := by
    rw [A.returns,show z i = v from h]
    exact smul_ne_zero (scalar_ne _) ne
  have top := A.full s e c I ideal 0 ⟨_,ideal _ z k hz,no⟩
  obtain ⟨y,hy,t⟩ := (show A.unit V.vacuum ∈ I.map (get L 0) by rw [top];trivial)
  exact ⟨y,hy,congrArg (put L 0) t⟩

#print axioms reaches
end Normalized
end MonsterRoute.Canonical.Subdivision.Boxes
