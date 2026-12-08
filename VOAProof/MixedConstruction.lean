import ColumnAssembly
import ThinMove

/-! A construction on a cyclic line and one half-column.
The original fields are projective. Normalizing them builds the mixed
multiplication, its dual automorphism and a simple reverse half-twist.
Strong rationality and holomorphicity of the line extension remain
hypotheses, as does existence of the indicated raw fields. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine AutMonster Products Fractional Fractional.Column
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {g h : Aut leechVOA} {n : ℕ} [NeZero n]
    {D : Gluing.Fields (ZMod (2*n)) A} {C : Gluing.Conformal D}

/-- The line uses the ordinary isotropic projective fields. We need
current inclusion only at the primitive block and a nonzero projection
at block n+1. On the half-column we need the neutral action on the
old negative phase. None of these data mention the quiet successor. -/
structure LineAndColumn (g h : Aut leechVOA) (n : ℕ) [NeZero n]
    {D : Gluing.Fields (ZMod (2*n)) A} (C : Gluing.Conformal D)
    (M : Type) [AddCommGroup M] [Module ℂ M] where
  iso : ∀ i, D.P.O i i = 0
  j : (orbifold (Subgroup.zpowers (g*h))).carrier →ₗ[ℂ] A
  inj : Function.Injective j
  neutral : ∀ x, D.proj 0 x = x ↔ x ∈ LinearMap.range j
  unit : j (fixedTheory (g*h)).vacuum = C.vac
  stress : j (fixedTheory (g*h)).conformalVector = C.ω
  product : ∀ u i v, j ((fixedTheory (g*h)).smul u i v) = mode (D.Y (j u)) i (j v)
  generator : Sample (g*h) (2*n)
  currents : generator.twist.weight 1 →ₗ[ℂ] A
  faithful : Function.Injective currents
  current_grade : ∀ x, currents x ∈ C.grading 1
  primitive_block : ∀ x, D.proj 1 (currents x) = currents x
  original : Sample g n
  even : A →ₗ[ℂ] original.carrier
  even_action : ∀ u i x, even (mode (D.Y (j u)) i x) =
    original.twist.YM u.val ((n:ℤ)*i) (even x)
  even_live : ∃ x, D.proj ((n+1:ℕ) : ZMod (2*n)) x = x ∧ even x ≠ 0
  column : Raw C M
  old : (pack leechVOA).A →ₗ[ℂ] M
  old_action : ∀ (u : (orbifold (Subgroup.zpowers (g*h))).carrier) i x, old (leechVOA.smul u.val i x) = column.Y (j u) (2*i) (old x)
  old_live : ∃ x ∈ part (g*h) (-1), old x ≠ 0

namespace LineAndColumn
variable (B : LineAndColumn g h n C M) (S : D.P.Solution)

theorem at_zero (u) : D.proj 0 (B.j u) = B.j u := (B.neutral _).mpr ⟨u,rfl⟩

theorem acts (u i x) : (C.build S).smul (B.j u) i x = mode (D.Y (B.j u)) i x := by
  change mode (D.corrected S (B.j u)) i x = _
  rw [D.neutral S _ (B.at_zero u)]

def base {a : ℂ} (pr : IsPrimitiveRoot a (2*n)) :
    FixedCopy (fixedTheory (g*h)) ((normalizedLine C S).turn pr) where
  j := {
    f := B.j
    inj := B.inj
    hom := ⟨B.unit,fun u i v => (B.product u i v).trans (B.acts S u i _).symm⟩
    conformal := B.stress }
  range := fun x => ((normalizedLine C S).fixed pr x).trans (B.neutral x)

include B in
theorem good (regular : StronglyRational (C.build S) ∧ Holomorphic (C.build S)) : Good (pack (C.build S)) := by
  refine ⟨?_,regular⟩
  intro z
  have e : (fixedTheory (g*h)).vacuum = 0 := B.inj (B.unit.trans (z.trans (map_zero B.j).symm))
  exact leech_good.1 (congrArg Subtype.val e)

theorem has_column {a : ℂ} (pr : IsPrimitiveRoot a (2*n)) :
    HasColumn (X := pack leechVOA) (Z := pack (C.build S)) (B.base S pr).j ((normalizedLine C S).turn pr ^ n) := by
  exact ⟨ZMod (2*n),inferInstance,inferInstance,M,inferInstance,inferInstance,
    B.column.fields S pr rfl,B.column.grading S pr rfl,B.old,B.at_zero,B.old_action,B.old_live⟩

variable {Y : Obj} {e : ExtendsFixed g Y.V}

include B in
theorem compare (regular : ∀ S : D.P.Solution, StronglyRational (C.build S) ∧ Holomorphic (C.build S))
    (hy : Good Y) (cy : Cyclic n e) (quiet : Y.quiet)
    (odd : Odd n) (comm : Commute g h) (oh : orderOf h = 2)
    (neg : ∀ x ∈ leechVOA.grading 1, h x = -x) : point Y = moonPoint := by
  have hn := cy.1
  have pn : 0 < 2*n := by omega
  have pg : g^n = 1 := by rw [← cy.2.1,pow_orderOf_eq_one]
  have ph : h^2 = 1 := by rw [← oh,pow_orderOf_eq_one]
  have hh : (g*h)^n = h := by
    obtain ⟨k,hk⟩ := odd
    rw [comm.mul_pow,pg,one_mul,hk,pow_succ,pow_mul,ph,one_pow,one_mul]
  have hg : (g*h)^(n+1) = g := by
    rw [pow_succ,hh,← mul_assoc,← comm.eq,mul_assoc,← pow_two,ph,mul_one]
  have per : (g*h)^(2*n) = 1 := by rw [mul_comm,pow_mul,hh,ph]
  obtain ⟨s⟩ := Gluing.normalize_cycle pn D.P B.iso
  let L := normalizedLine C s
  have pr := primitive pn
  have pa := (odd_labels (X := pack leechVOA) hn odd hg hh _ pr).2.1
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mixed_current cy quiet odd per neg B.generator)
  let y := B.currents ⟨x,hx⟩
  have ny : y ≠ 0 := fun z => nx (congrArg Subtype.val (B.faithful (z.trans (map_zero B.currents).symm)))
  have loud : ¬ (pack (C.build s)).quiet := fun q => ny (q.le (B.current_grade _))
  have ord := L.exact_order pr (by omega) ⟨y,B.primitive_block _,ny⟩
  refine sparse_recognizes hy (B.good s (regular s)) cy quiet odd comm oh (B.base s pr) ord loud pa
    B.original B.even ?_ ?_ (B.has_column s pr)
  · intro u i t
    change B.even ((C.build s).smul (B.j u) i t) = _
    rw [B.acts,B.even_action]
    rfl
  · obtain ⟨u,hu,nu⟩ := B.even_live
    have t := L.eigen pr (show L.toBlocks.In ((n+1:ℕ) : ZMod (2*n)) u from hu)
    rw [ZMod.val_natCast_of_lt (by omega : n+1 < 2*n)] at t
    exact ⟨u,t,nu⟩

#print axioms compare
end LineAndColumn
end MonsterRoute.Canonical.Quartic
