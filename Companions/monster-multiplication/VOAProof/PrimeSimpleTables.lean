import PrimeTables
import PrimeRegular

/-! Use simple divisor extensions. The fixed theory inherits strong
finiteness by cyclic descent. The integral orbit criterion supplies
strong rationality and holomorphicity of each divisor extension. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.Moonshine AutMonster Products
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

def SimpleTables (D : Data) : Prop :=
  ∀ (X : Obj) (g : Aut X.V) (n : ℕ) [NeZero n], Good X → AdmissibleTurn X g n →
    ∃ L : Label n → LWModule (fixedTheory g),
      Nonempty (RowList (F:=pack (fixedTheory g)) (MonsterRoute.Reflection.original g) L) ∧
      (∀ x w, (L x).isMod.weight w ≠ ⊥ → ∃ k : ℤ, w = ((x.1*x.2).val:ℂ)/n + k) ∧
      FusionSupport (pack (fixedTheory g)) L ∧
      (∀ d, d ∣ n → ∃ Y : Obj, Y.V.IsSimple ∧ Nonempty (Copy (pack (fixedTheory g)) Y L (H n d))) ∧
      D n (pack (fixedTheory g)) L

variable {D : Data}

theorem split_of_simple (s : SimpleTables D) : SplitTables D := by
  intro X g n _ hx adm
  obtain ⟨L,⟨R⟩,res,fusion,boxes,d⟩ := s X g n hx adm
  have per : g^n = 1 := by rw [← adm.2.1,pow_orderOf_eq_one]
  have sf := CyclicFinite.strong_copy (MonsterRoute.Reflection.original g)
    hx.2.1.toStronglyFinite (NeZero.pos n) per
  refine ⟨L,⟨R⟩,res,fun k hk => ?_,d⟩
  obtain ⟨Y,sy,⟨B⟩⟩ := boxes k hk
  exact ⟨⟨Y,good_box hk sf (R.ordinary adm res) fusion B sy,B⟩⟩

theorem from_simple_tables {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (prime : PrimeTables) (split : SimpleTables D) (uniq : OverlapUniqueness D)
    (mirror : Reflection (Report D)) (current : Current (Report D)) : Goal G :=
  through_tables iso prime (split_of_simple split) uniq mirror current

#print axioms split_of_simple
#print axioms from_simple_tables
end MonsterRoute.Canonical.Subdivision
