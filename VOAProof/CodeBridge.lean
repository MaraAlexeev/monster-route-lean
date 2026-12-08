import BinaryShadow

/-! The lattice recognition problem reduces to permutation uniqueness
of a doubly even self-dual binary code of length 24 and distance at least 8. -/
noncomputable section
namespace MonsterRoute.Canonical.Kissing
open scoped Matrix
open VOA.Moonshine

structure Extremal (C : Code 2 24) : Prop where
  dual : C.IsSelfDual
  even : C.IsDoublyEven
  minimum : ∀ x ∈ C, x ≠ 0 → 8 ≤ Code.weight x

def CodeUniqueness : Prop :=
  ∀ C : Code 2 24, Extremal C → ∃ σ : Equiv.Perm E,
    ∀ x ∈ Code.golay, Code.permEquiv σ x ∈ C

variable {L : Lat}
namespace Axes
variable (a : Axes L) (geo : Frame.Geometry L) (normal : a.Normal)

include geo normal in
theorem extremal : Extremal a.binary := by
  refine ⟨a.self_dual geo normal,a.doubly_even geo,?_⟩
  intro c hc ne
  have pos := Code.weight_pos.mpr ne
  have div := a.doubly_even geo c hc
  by_contra! small
  have four : Code.weight c = 4 := by omega
  let z : ZV := fun i => if c i = 0 then 0 else 1
  have redz : red z = c := by
    funext i
    change (z i : ZMod 2) = c i
    have : c i = 0 ∨ c i = 1 := by generalize c i = t; revert t; decide
    rcases this with e|e <;> simp [z,e]
  have sum : ∑ i, z i = 4 := by
    have t := weight_reduceMod_eq_sum z
    change (Code.weight (red z) : ℤ) = _ at t
    rw [redz,four] at t
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) t.symm
    dsimp only [z]
    split <;> norm_num
  obtain ⟨x,h⟩ := (a.even_iff geo normal z).mpr ⟨redz.symm ▸ hc,by rw [sum]⟩
  have sq : z ⬝ᵥ z = 4 := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) sum
    dsimp only [z]
    split <;> norm_num
  have t : a.coord x ⬝ᵥ a.coord x = 8 * L.form x x := a.dot geo x x
  rw [h,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,sq] at t
  have nz : x ≠ 0 := fun e => by simp [e] at t
  have m := geo.2.2.2.1 x nz
  omega

def reorder (σ : Equiv.Perm E) : ZV →ₗ[ℤ] ZV where
  toFun z i := z (σ i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {σ : Equiv.Perm E}

include geo normal in
private theorem copy_even (inc : ∀ x ∈ Code.golay, Code.permEquiv σ x ∈ a.binary)
    {x : ZV} (hx : x ∈ Leech.subA2) : a.Contains (reorder σ x) := by
  obtain ⟨v,hv,rfl⟩ := Leech.mem_subA2.mp hx
  rw [map_smul,a.even_iff geo normal]
  exact ⟨inc _ hv.1,by change 4 ∣ ∑ i, v (σ i); rw [Equiv.sum_comp]; exact hv.2⟩

include normal in
private theorem copy_odd_seed (σ : Equiv.Perm E) : a.Contains (reorder σ Leech.uVec) := by
  obtain ⟨u,hu⟩ := normal
  obtain ⟨x,h⟩ := a.pair_coord (σ.symm 0) 0
  refine ⟨u+x,?_⟩
  rw [map_add,hu]
  funext i
  change Leech.uVec i + a.coord x i = Leech.uVec (σ i)
  rw [h]
  simp only [Equiv.eq_symm_apply]
  unfold Leech.uVec
  split_ifs <;> omega

include geo normal in
theorem copy_leech (inc : ∀ x ∈ Code.golay, Code.permEquiv σ x ∈ a.binary)
    (v : ↥Leech.carrier) : a.Contains (reorder σ v.val) := by
  rcases v.property with h|h
  · exact a.copy_even geo normal inc h
  obtain ⟨x,hx⟩ := a.copy_even geo normal inc h
  obtain ⟨y,hy⟩ := a.copy_odd_seed normal σ
  exact ⟨x+y,by rw [map_add,hx,hy,map_sub,sub_add_cancel]⟩

include geo normal in
theorem match_of_code (inc : ∀ x ∈ Code.golay, Code.permEquiv σ x ∈ a.binary) : ShellMatch L := by
  choose f hf using a.copy_leech geo normal inc
  have iso (x y : ↥Leech.carrier) : L.form (f x) (f y) = Leech.lattice.bilin x y := by
    have t := a.dot geo (f x) (f y)
    rw [hf,hf] at t
    have e : ∑ i, reorder σ x.val i * reorder σ y.val i = x.val ⬝ᵥ y.val :=
      Equiv.sum_comp σ (fun i => x.val i * y.val i)
    rw [e,← Leech.eight_mul_lattice_bilin] at t
    omega
  exact ⟨fun x => ⟨f x.val,(iso x.val x.val).trans x.property⟩,fun x y => iso x.val y.val⟩

end Axes

theorem geometry_of_code (uniq : CodeUniqueness) (geo : Frame.Geometry L) : ShellMatch L := by
  obtain ⟨a⟩ := axes_exist geo
  obtain ⟨b,n⟩ := a.normalized geo
  obtain ⟨_,inc⟩ := uniq b.binary (b.extremal geo n)
  exact b.match_of_code geo n inc

#print axioms Axes.extremal
#print axioms geometry_of_code
end MonsterRoute.Canonical.Kissing
