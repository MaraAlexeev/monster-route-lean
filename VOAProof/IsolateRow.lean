import ColumnFixedJacobi
import BranchDetection

/-! Isolate one row in any nonzero stable subspace. A shortest
support gives a graph between two rows if more than one survives.
Branch detection rules this out even for composite orders. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}


open Fractional.Recovery
variable {e : ExtendsFixed g W} {j : Fin n}
namespace ReturnGrid
variable (T : ReturnGrid e n)

namespace Column
variable {T} (C : T.Column j)

def Stable (S : Submodule ℂ (T.space j)) : Prop :=
  ∀ v q x, x ∈ S → C.field v q x ∈ S

theorem isolate (sv : V.IsSimple) (ord : orderOf g = n)
    {S : Submodule ℂ (T.space j)} (stable : C.Stable S) (live : S ≠ ⊥) :
    ∃ (i : Fin n) (y : T.cell j i), y ≠ 0 ∧ T.put j i y ∈ S := by
  classical
  let supp (x : T.space j) := univ.filter (fun i => x i ≠ 0)
  have ex : ∃ m, ∃ x ∈ S, x ≠ 0 ∧ (supp x).card = m := by
    obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
    exact ⟨_,x,hx,nx,rfl⟩
  obtain ⟨x,hx,nx,size⟩ := Nat.find_spec ex
  obtain ⟨i,ni⟩ : ∃ i, x i ≠ 0 := by
    by_contra! no
    exact nx (funext no)
  let R : Submodule ℂ (T.space j) :=
    { carrier := {y | y ∈ S ∧ ∀ k, x k = 0 → y k = 0}
      zero_mem' := ⟨S.zero_mem,fun _ _ => rfl⟩
      add_mem' := fun a b => ⟨S.add_mem a.1 b.1,fun k h => by
        rw [Pi.add_apply,a.2 k h,b.2 k h,add_zero]⟩
      smul_mem' := fun c _ a => ⟨S.smul_mem c a.1,fun k h => by
        rw [Pi.smul_apply,a.2 k h,smul_zero]⟩ }
  have rx : x ∈ R := ⟨hx,fun _ h => h⟩
  let f := (T.read j i).comp R.subtype
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro y hy
    rw [Submodule.mem_bot]
    by_contra ne
    have ny : y.val ≠ 0 := fun h => ne (Subtype.ext h)
    have zero : y.val i = 0 := Subtype.ext (show f y = 0 from hy)
    have sub : supp y.val ⊂ supp x := by
      refine ⟨fun k hk => mem_filter.mpr ⟨mem_univ _,fun h =>
        (mem_filter.mp hk).2 (y.property.2 k h)⟩,fun rev => ?_⟩
      exact (mem_filter.mp (rev (show i ∈ supp x from mem_filter.mpr ⟨mem_univ _,ni⟩))).2 zero
    exact Nat.find_min ex ((card_lt_card sub).trans_eq size) ⟨y.val,y.property.1,ny,rfl⟩
  obtain ⟨J,left⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have back (y) (hy : y ∈ R) : J (T.read j i y) = ⟨y,hy⟩ := LinearMap.congr_fun left ⟨y,hy⟩
  refine ⟨i,x i,ni,?_⟩
  suffices eq : T.put j i (x i) = x by rwa [eq]
  funext k
  rw [put,LinearMap.single_apply]
  by_cases eq : k = i
  · subst k
    rw [Pi.single_eq_same]
  rw [Pi.single_eq_of_ne eq]
  have diff : g^i.val ≠ g^k.val := fun same =>
    eq (Fin.ext (pow_injOn_Iio_orderOf (show k.val < orderOf g by rw [ord]; exact k.isLt)
      (show i.val < orderOf g by rw [ord]; exact i.isLt) same.symm))
  let L := (T.read j k).comp (R.subtype.comp J)
  have project (y) (hy : y ∈ R) : L (T.read j i y) = T.read j k y := by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,back y hy]
    rfl
  have kill := Branches.disjoint (T.rows i).X.twist (T.rows k).X.twist sv T.pos T.per diff
    L (T.read j i x)
  apply Eq.symm
  apply Subtype.ext
  change T.read j k x = 0
  rw [← project x rx]
  apply kill
  intro u hu p
  let v : (orbifold (Subgroup.zpowers g)).carrier := ⟨u,fixed_mem g hu⟩
  have keep : C.field (e.f v) (p*n) x ∈ R := by
    refine ⟨stable _ _ _ hx,fun t h => Subtype.ext ?_⟩
    rw [C.fixed_field,h,Submodule.coe_zero,map_zero]
  rw [project x rx,← show T.read j i (C.field (e.f v) (p*n) x) =
      (T.rows i).X.twist.YM u (p*n) (T.read j i x) from C.read_fixed i v _ x,
    project _ keep]
  exact C.read_fixed k v _ x

#print axioms isolate
end Column
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
