import PrimeProducts

/-! A conformal extension presented as a sum of ordinary modules gives
an actual graded copy. The source needs only its generator phases. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision.Presentation
open VOA VOA.VertexOperatorAlgebra Products Fractional Fractional.Column
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} [NeZero n] {U X : Obj} {L : Label n → LWModule U.V}
    {S : AddSubgroup (Label n)} (A : Presentation U X L S)

def build (C : A.Coordinates)
    (vac : LinearMap.range (A.put 0) = LinearMap.range A.j.f)
    (mul : ∀ i j v w k, X.V.smul (A.put i v) k (A.put j w) ∈ LinearMap.range (A.put (i+j))) :
    Copy U X L S := by
  let P : Blocks S X.A :=
    { p := fun i => (A.put i).comp (C.get i)
      total := C.total
      same := fun i x => congrArg (A.put i) (C.same _ _)
      other := fun i j ne x => (congrArg (A.put i) (C.off _ _ ne _)).trans (map_zero _) }
  have mem (i x) : P.In i x ↔ x ∈ LinearMap.range (A.put i) := by
    refine ⟨fun h => ⟨C.get i x,h⟩,?_⟩
    rintro ⟨v,rfl⟩
    exact congrArg (A.put i) (C.same _ _)
  have unit (x) : P.In 0 x ↔ x ∈ LinearMap.range A.j.f := by rw [mem,vac]
  let G : Grading X.V S :=
    { toBlocks := P
      unit := (unit _).mpr ⟨_,A.j.hom.map_vacuum⟩
      stress := (unit _).mpr ⟨_,A.j.conformal⟩
      product := by
        intro i j x y a b k
        obtain ⟨v,rfl⟩ := (mem i _).mp a
        obtain ⟨w,rfl⟩ := (mem j _).mp b
        exact (mem _ _).mpr (mul i j v w k)
      live := fun i => by
        obtain ⟨v,_,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (L i.val).realized
        exact ⟨A.put i v,(mem _ _).mpr ⟨_,rfl⟩,
          fun z => nz (A.inj i (z.trans (map_zero _).symm))⟩ }
  exact ⟨A.j,G,unit,A.put,C.get,C.same,fun _ _ => rfl,A.act,C.read⟩

def box {Y : Obj} (B : Copy U Y L (H n n)) (nz : U.V.vacuum ≠ 0)
    (simple : ∀ i, (L i).isMod.IsIrreducible) (dis : Distinct U L)
    (fusion : FusionSupport U L) : Copy U X L S :=
  let C := A.coordinates simple dis
  A.build C (by
    obtain ⟨f,t⟩ := B.neutral
    exact Presentation.base C (simple 0) dis nz f t) (Presentation.products C fusion)

variable (B : Presentation U X L (H n n)) {g : Aut X.V}
    (phase : ∀ j x, g (B.put j x) = Fractional.root n ^ j.val.2.val • B.put j x)
include phase in
theorem source_part (C : B.Coordinates) (i : H n n) (x : X.A) :
    x ∈ LinearMap.range (B.put i) ↔ x ∈ Products.part g (Fractional.root n ^ i.val.2.val) := by
  constructor
  · rintro ⟨v,rfl⟩
    exact Products.mem.mpr (phase _ _)
  intro h
  apply keep C
  intro j ne
  have eq : C.get j (g x) = Fractional.root n ^ j.val.2.val • C.get j x := by
    rw [← C.total x,map_sum,map_sum,map_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [phase,map_smul]
    by_cases e : j = k
    · subst k; rfl
    rw [C.off _ _ e,smul_zero,smul_zero]
  rw [Products.mem.mp h,map_smul] at eq
  by_contra nz
  have z := (primitive (NeZero.pos n)).pow_inj i.val.2.val_lt j.val.2.val_lt
    (smul_left_injective ℂ nz eq)
  exact ne (Subtype.ext (Prod.ext ((source.mp j.property).trans (source.mp i.property).symm)
    (ZMod.val_injective n z.symm)))

include phase in
def old (I : FixedCopy U.V g) (base : ∀ u, B.j.f u = I.j.f u)
    (simple : ∀ i, (L i).isMod.IsIrreducible) (dis : Distinct U L) : Copy U X L (H n n) :=
  let C := B.coordinates simple dis
  B.build C (by
    ext x
    rw [B.source_part phase C,show (0 : H n n).val.2 = 0 from rfl,ZMod.val_zero,pow_zero,
      Products.fixed,I.range,show B.j.f = I.j.f from LinearMap.ext base])
    (fun i j v w k => by
      rw [B.source_part phase C,show (i+j).val.2 = i.val.2 + j.val.2 from rfl,
        Line.add_label (primitive (NeZero.pos n))]
      exact Products.multiply (Products.mem.mpr (phase _ _)) (Products.mem.mpr (phase _ _)) k)

#print axioms box
#print axioms old
end MonsterRoute.Canonical.Subdivision.Presentation
