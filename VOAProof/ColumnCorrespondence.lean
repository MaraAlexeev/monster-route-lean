import TensorRecognition
import ColumnAxes
import MovingColumn

/-! The very same ordinary tensor correspondence used for odd Leech
recognition suffices to check every column of a realized return grid. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute
open VOA VOA.VertexOperatorAlgebra Products Fractional Canonical Canonical.Quartic
open OppositeTensor PowerSectors.Desc
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192

namespace OppositeTensor.Ordinary.Dictionary
variable {D : Type} [AddCommGroup D] [Module ℂ D] {U : VertexOperatorAlgebra D}
    {C : Type 1} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] [Abelian C]
    [Linear ℂ C] {F : Image U C} (H : Dictionary F)

theorem all_arrows : H.realization.Full where
  simple := H.one
  zero a b p := H.zero (H.rep _ a) (H.rep _ b) (H.rep _ p)
  onto a b p := (H.arrow (H.rep _ a) (H.rep _ b) (H.rep _ p)).surjective

theorem all_simples : H.realization.Simples := by
  intro M ir
  let r : Rep F (F.obj (ofLW M)) M := ⟨ir,⟨Iso.refl _⟩⟩
  refine ⟨_,H.simple M ir,?_,fun x => ⟨H.equiv (ofLW M) x,(H.full.back (H.rep _ x).iso.hom).act⟩⟩
  intro A P a p J live
  obtain ⟨f,h⟩ := (H.arrow (H.rep _ a) r (H.rep _ p)).surjective J
  exact ⟨f,fun eq => live (h.symm.trans (eq ▸ H.zero _ _ _))⟩

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

theorem axis_of_extension (s : U.IsSimple) (lift : ExtensionLaw F)
    (Y : Obj) (hy : Good Y) (z : Aut Y.V) {n : ℕ} [NeZero n] (o : orderOf z = n)
    (I : FixedCopy U z) :
    ∃ (P : Phases C (Fin n)) (p : P.Onto) (L : Phases.Axis P p H.realization Y.V),
      (∀ i x, L.split.put i x ∈ part z (Fractional.root n ^ i.val)) ∧
      (∀ u, L.split.put 0 (L.base u) = I.j.f u) := by
  have per : z^n = 1 := by rw [← o,pow_orderOf_eq_one]
  obtain ⟨P,b,m,k⟩ := lift (Ordinary.whole I) Y.V hy I.j (Ordinary.inclusion I) rfl
    (fun _ _ _ => rfl)
  let L : Ordinary.Lift F I := ⟨P,b,m,k⟩
  let a := L.onto per H.one hy.2.1.simple (occupied_all n Y hy z o)
  have t := L.presents (H.models s) per a
  cases n with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ n => exact ⟨_,a,L.axis (H.models s) per a,t.1.2,t.2.1⟩

#print axioms all_arrows
#print axioms all_simples
#print axioms axis_of_extension
end OppositeTensor.Ordinary.Dictionary

namespace PowerSectors.Desc.ReturnGrid
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {n : ℕ} [NeZero n] {e : ExtendsFixed g W}
    (T : ReturnGrid e n)

/-- Read the second symmetry using the same primitive root as the first. -/
theorem aligned_generator :
    ∃ (z : Aut W) (I : FixedCopy (fixedTheory g) z), orderOf z = n ∧ I.j = e ∧
      ∀ i : Fin n, part z (Fractional.root n ^ i.val) ≤ part T.z (T.a ^ i.val) := by
  have pr := Fractional.primitive T.pos
  obtain ⟨k,_,hk⟩ := T.pr.eq_pow_of_pow_eq_one pr.pow_eq_one
  obtain ⟨l,_,hl⟩ := pr.eq_pow_of_pow_eq_one T.pr.pow_eq_one
  have mod : k*l%n = 1%n := T.pr.pow_inj (Nat.mod_lt _ T.pos) (Nat.mod_lt _ T.pos)
    (by rw [← pow_eq_pow_mod _ T.pr.pow_eq_one,← pow_eq_pow_mod _ T.pr.pow_eq_one,pow_mul,hk,hl,pow_one])
  have inv : (T.z^k)^l = T.z := by
    have per : T.z^n = 1 := (congrArg (fun t => T.z^t) T.oz.symm).trans (pow_orderOf_eq_one _)
    rw [← pow_mul,pow_eq_pow_mod _ per,mod,← pow_eq_pow_mod _ per,pow_one]
  have cop : (orderOf T.z).Coprime k := T.oz.symm ▸ (Nat.coprime_of_mul_modEq_one l mod).symm
  have fx (x) : (T.z^k) x = x ↔ T.z x = x := by
    constructor
    · intro h
      have a := power (fixed.mpr h) l
      rwa [inv,one_pow,one_smul] at a
    intro h
    simpa using power (fixed.mpr h) k
  refine ⟨T.z^k,⟨e,fun x => (fx x).trans (T.fx x)⟩,cop.orderOf_pow.trans T.oz,rfl,?_⟩
  intro i x hx
  have a := power hx l
  rw [inv,pow_right_comm,hl] at a
  exact mem.mpr a

theorem joint_from_tensor (hv : Good (pack V)) (hw : Good (pack W)) (ord : orderOf g = n)
    (input : Ordinary.HasCorrespondence (fixedTheory g)) {j} (K : T.Column j) : K.JointJacobi := by
  have sf := CyclicFinite.strong_copy (Reflection.original g) hv.2.1.toStronglyFinite T.pos T.per
  obtain ⟨C,c,m,b,ab,lin,p,t,F,⟨H⟩,ext⟩ := input.tensor
  obtain ⟨P,a,L,label,unit⟩ := H.axis_of_extension sf.simple ext (pack V) hv g ord (Reflection.original g)
  obtain ⟨z,I,o,eq,le⟩ := T.aligned_generator
  obtain ⟨Q,d,R,other,base⟩ := H.axis_of_extension sf.simple ext (pack W) hw z o I
  rw [eq] at base
  exact (K.moving_iff hv.2.1.simple).mp
    (K.moving_of_axes hv.2.1.simple (F := L) (L := R) ⟨label,unit⟩
      ⟨fun i x => le i (other i x),base⟩ H.all_arrows H.all_simples sf.c2Cofinite)

theorem reverse_from_tensor (hv : Good (pack V)) (hw : Good (pack W)) (ord : orderOf g = n)
    (hn : 1 < n) (pos : PositiveRows T) (input : Ordinary.HasCorrespondence (fixedTheory g)) :
    Cyclic n T.back :=
  T.reverse_move hv.2.1.simple ord hn pos (fun d _ _ => T.joint_from_tensor hv hw ord input (T.atPower d))

/-- One ordinary tensor theorem would give a reverse for every good
cyclic move, including composite orders and all non-generator powers. -/
theorem reverse_every (theory : StrongComparison) (hv : Good (pack V)) (hw : Good (pack W))
    (cy : Cyclic n e) : ∃ G : ReturnGrid e n, PositiveRows G ∧ Cyclic n G.back := by
  obtain ⟨G,pos⟩ := positive_rows hv.2.1 hw.2.1 cy
  have sf := CyclicFinite.strong_copy (Reflection.original g) hv.2.1.toStronglyFinite G.pos G.per
  exact ⟨G,pos,G.reverse_from_tensor hv hw cy.2.1 cy.1 pos (theory _ sf)⟩

#print axioms reverse_every
#print axioms aligned_generator
#print axioms joint_from_tensor
#print axioms reverse_from_tensor
end PowerSectors.Desc.ReturnGrid
end MonsterRoute
end
