import OppositePole
import SilentPairs
import VOA.Modules.OrdSubmodule

/-! A zero product on a nonzero pair would give a zero product
on a pair of homogeneous quasi-primary vectors. -/
noncomputable section
namespace MonsterRoute.Opposite
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
open PowerSectors PowerSectors.Desc VOA.LogTensor
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {V : VertexOperatorAlgebra A} {g : Aut V} {n i j : ℕ} [NeZero n]
    (s : Sample (g^i) n) (t : Sample (g^j) n)
local notation "pos" => (NeZero.pos n)
local notation "U" => (orbifoldVOA (Subgroup.zpowers g))
local notation "X" => (fixedRow s pos)
local notation "Y" => (fixedRow t pos)


open VOA.Huang.LiRegular

theorem short_in {B M : Type} [AddCommGroup B] [Module ℂ B] [AddCommGroup M] [Module ℂ M]
    {W : VertexOperatorAlgebra B} (L : OrdVModule W M)
    (Q : M → Prop) (zero : Q 0) (add : ∀ x y, Q x → Q y → Q (x+y))
    (scale : ∀ (c : ℂ) x, Q x → Q (c • x)) (closed : ∀ u k x, Q x → Q (mode (L.YM u) k x))
    {x : M} (hx : Q x) (nx : x ≠ 0) :
    ∃ w y, y ∈ L.weight w ∧ y ≠ 0 ∧ L1m L y = 0 ∧ Q y := by
  classical
  let S : WeakModule.Submodule' L.toWeakModule :=
    ⟨{ carrier := {x | Q x}
       add_mem' := fun {a b} => add a b
       zero_mem' := zero
       smul_mem' := scale },fun u k {x} => closed u k x⟩
  have live : ∃ w, L.submoduleWeight S w ≠ ⊥ := by
    by_contra! no
    have z := (L.submoduleWeight_isInternal S).submodule_iSup_eq_top
    have eq : (⨆ w, L.submoduleWeight S w) = ⊥ := le_bot_iff.mp (iSup_le fun w => (no w).le)
    rw [eq] at z
    have m : (⟨x,hx⟩ : S.carrier) ∈ (⊥ : Submodule ℂ S.carrier) := by rw [z];trivial
    exact nx (congrArg Subtype.val (show (⟨x,hx⟩ : S.carrier) = 0 from m))
  obtain ⟨w,nw⟩ := live
  obtain ⟨y,hy,ny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nw
  have stop := L1m_locNil L y.val
  have p : 0 < Nat.find stop := by
    by_contra! h
    have e := Nat.find_spec stop
    rw [Nat.eq_zero_of_le_zero h,pow_zero,End.one_apply] at e
    exact ny (Subtype.ext e)
  have all (j : ℕ) : Q ((L1m L ^ j) y.val) := by
    induction j with
    | zero => rw [pow_zero,End.one_apply];exact y.property
    | succ j ih => rw [pow_succ',End.mul_apply];exact closed W.conformalVector 2 _ ih
  refine ⟨_,_,L1m_pow_mem L (show y.val ∈ L.weight w from hy) (Nat.find stop-1),
    Nat.find_min stop (by omega),?_,all _⟩
  rw [← End.mul_apply,← pow_succ',Nat.sub_add_cancel p]
  exact Nat.find_spec stop

theorem reads_one (per : g^n = 1) {x : s.carrier} (nx : x ≠ 0)
    {f : RestrictedDual X} (nf : f ≠ 0) :
    ∃ v k, pair X f (s.twist.YM v k x) ≠ 0 := by
  by_contra! no
  let D : Unit → Sample (g^i) n := fun _ => s
  let seed : Tuple D := fun _ => x
  let L : Tuple D →ₗ[ℂ] ℂ := (pair X f).comp (LinearMap.proj ())
  have sub : Fractional.span D seed ≤ L.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v,k,rfl⟩
    exact no v k
  apply nf
  apply separates X
  intro y
  have pi : (g^i)^n = 1 := by rw [pow_right_comm,per,one_pow]
  obtain ⟨v,hv,eq⟩ := coordinate D (Fractional.span D seed)
    (fun u k _ h => Fractional.stable D pos pi seed u k h) () seed (initial D seed) nx y
  have z : pair X f (v ()) = 0 := sub hv
  rw [show v () = y from eq] at z
  rw [z,map_zero,LinearMap.zero_apply]

#print axioms short_in
#print axioms reads_one
end MonsterRoute.Opposite
end
