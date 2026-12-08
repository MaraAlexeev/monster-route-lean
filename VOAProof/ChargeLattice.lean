import Shell24

/-! Bundle the full charge group as a LeanVOA integral lattice. A
complex basis of shortest charges gives 24 integral coordinates by
pairing. This bounds the integral rank from above as well as below. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA Module
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
namespace Frame
variable (F : Frame V) (sr : StronglyRational V) (hol : Holomorphic V)
    (c : V.centralCharge = 24)
local notation "D" => Dual ℂ (V.grading 1)

private def polar (x : D) : D →ₗ[ℂ] ℂ where
  toFun y := F.innerCharge x y
  map_add' y z := by
    simp only [innerCharge,normSq,LinearMap.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
    ring
  map_smul' a y := by
    simp only [innerCharge,normSq,LinearMap.add_apply,LinearMap.smul_apply,RingHom.id_apply,
      smul_eq_mul,← Finset.sum_sub_distrib,Finset.sum_div,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

private theorem symmetric (x y : D) : F.innerCharge x y = F.innerCharge y x := by
  rw [innerCharge,innerCharge,add_comm x y]
  ring

private theorem self_pair (x : D) : F.innerCharge x x = F.normSq x := by
  simp only [innerCharge,normSq,LinearMap.add_apply,add_mul,mul_add,Finset.sum_add_distrib]
  ring

variable {sr}
private def pairing (x y : ↥(F.chargeGroup sr)) : ℤ := (F.integral sr hol c x.property y.property).choose

private theorem cast_pair (x y : ↥(F.chargeGroup sr)) :
    (F.pairing hol c x y : ℂ) = F.innerCharge x.val y.val :=
  (F.integral sr hol c x.property y.property).choose_spec.symm

private theorem pair_symm (x y : ↥(F.chargeGroup sr)) : F.pairing hol c x y = F.pairing hol c y x := by
  apply Int.cast_injective (α := ℂ)
  rw [cast_pair,cast_pair,symmetric]

private theorem pair_add (x y z : ↥(F.chargeGroup sr)) :
    F.pairing hol c x (y+z) = F.pairing hol c x y + F.pairing hol c x z := by
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_add,cast_pair,cast_pair,cast_pair]
  exact map_add (F.polar x.val) y.val z.val

private def row (x : ↥(F.chargeGroup sr)) : ↥(F.chargeGroup sr) →+ ℤ where
  toFun y := F.pairing hol c x y
  map_add' := F.pair_add hol c x
  map_zero' := by
    have t := F.pair_add hol c x 0 0
    rw [add_zero] at t
    omega

variable (sr)
def gram : LinearMap.BilinForm ℤ ↥(F.chargeGroup sr) :=
  LinearMap.mk₂ ℤ (F.pairing hol c)
    (by intro x y z; rw [pair_symm, pair_add,pair_symm F hol c z x,pair_symm F hol c z y])
    (by intro k x y; rw [pair_symm,pair_symm F hol c x y]; exact map_zsmul (F.row hol c y) k x)
    (F.pair_add hol c)
    (fun k x y => map_zsmul (F.row hol c x) k y)

theorem gram_self (x : ↥(F.chargeGroup sr)) : (F.gram sr hol c x x : ℂ) = F.normSq x.val :=
  (F.cast_pair hol c x x).trans (F.self_pair x.val)

theorem gram_min (x : ↥(F.chargeGroup sr)) (ne : x ≠ 0) : ∃ n : ℤ, 2 ≤ n ∧ F.gram sr hol c x x = 2*n := by
  obtain ⟨n,h,e⟩ := F.even_minimum sr hol c x.property (fun z => ne (Subtype.ext z))
  refine ⟨n,h,Int.cast_injective (α := ℂ) ?_⟩
  rw [gram_self,e,Int.cast_mul,Int.cast_ofNat]

include hol c in
theorem rank_data : Module.Finite ℤ ↥(F.chargeGroup sr) ∧ Module.Free ℤ ↥(F.chargeGroup sr) ∧ finrank ℤ ↥(F.chargeGroup sr) = 24 := by
  classical
  have := V.finrank 1
  have dim : finrank ℂ (V.grading 1) = 24 := by rw [finrank_eq_card_basis F.b]; simp [Axis]
  obtain ⟨s,sub,span,li⟩ := exists_linearIndependent ℂ (charges V)
  rw [charges_span V sr hol c F.comm dim] at span
  let b : Basis s ℂ D := Basis.mk li (by simpa using span.ge)
  let := li.finite_of_isNoetherian
  let := Fintype.ofFinite s
  have card : Fintype.card s = 24 := by
    rw [← finrank_eq_card_basis b,Subspace.dual_finrank_eq,dim]
  let v : s → ↥(F.chargeGroup sr) := fun i => ⟨i.val,charge_mem V (sub i.property)⟩
  let f : ↥(F.chargeGroup sr) →ₗ[ℤ] (s → ℤ) := LinearMap.pi fun i => F.gram sr hol c (v i)
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra ne
    have z : F.polar x.val = 0 := b.ext (fun i => by
      rw [show b i = i.val from Basis.mk_apply _ _ i,LinearMap.zero_apply]
      change F.innerCharge x.val (v i).val = 0
      have e : F.pairing hol c (v i) x = 0 := congrFun hx i
      rw [symmetric,← F.cast_pair hol c (v i) x,e,Int.cast_zero])
    have e : F.innerCharge x.val x.val = 0 := LinearMap.congr_fun z x.val
    rw [self_pair,← F.gram_self sr hol c x,Int.cast_eq_zero] at e
    obtain ⟨n,h,t⟩ := F.gram_min sr hol c x ne
    omega
  have fin := Module.Finite.of_injective f inj
  have free := Module.Free.of_equiv (LinearEquiv.ofInjective f inj).symm
  have lower : LinearIndependent ℤ v := by
    apply LinearIndependent.of_comp (F.chargeGroup sr).subtype.toIntLinearMap
    exact li.restrict_scalars (R := ℤ) (by
      intro a b h
      simpa using h)
  have hi := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi,card] at hi
  exact ⟨fin,free,le_antisymm hi (card ▸ lower.fintype_card_le_finrank)⟩

def lattice : VOA.IntegralLattice where
  carrier := ↥(F.chargeGroup sr)
  free := (F.rank_data sr hol c).2.1
  finite := (F.rank_data sr hol c).1
  form := F.gram sr hol c
  isSymm := by
    rw [LinearMap.BilinForm.isSymm_def]
    exact F.pair_symm hol c

def shellEquiv : charges V ≃ {x : ↥(F.chargeGroup sr) // F.gram sr hol c x x = 4} where
  toFun i := ⟨⟨i.val,charge_mem V i.property⟩,by
    apply Int.cast_injective (α := ℂ)
    rw [gram_self,Int.cast_ofNat]
    exact F.charge_norm_four sr hol c i.property⟩
  invFun x := ⟨x.val.val,(F.shortest_iff sr hol c).mpr ⟨x.val.property,by
    rw [← F.gram_self sr hol c x.val,x.property,Int.cast_ofNat]⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def Geometry (L : VOA.IntegralLattice) : Prop :=
  finrank ℤ L.carrier = 24 ∧ L.Even ∧ L.PosDef ∧
    (∀ x : L.carrier, x ≠ 0 → 4 ≤ L.form x x) ∧
    Nat.card {x : L.carrier // L.form x x = 4} = 196560

theorem lattice_geometry : Geometry (F.lattice sr hol c) := by
  refine ⟨(F.rank_data sr hol c).2.2,?_,?_,?_,?_⟩
  · change ∀ x : ↥(F.chargeGroup sr), (2:ℤ) ∣ F.gram sr hol c x x
    intro x
    by_cases z : x = 0
    · rw [z,map_zero]; exact dvd_zero _
    obtain ⟨n,_,e⟩ := F.gram_min sr hol c x z
    exact ⟨n,e⟩
  · intro (x : ↥(F.chargeGroup sr)) ne
    obtain ⟨n,h,e⟩ := F.gram_min sr hol c x ne
    change 0 < F.gram sr hol c x x
    omega
  · intro (x : ↥(F.chargeGroup sr)) ne
    obtain ⟨n,h,e⟩ := F.gram_min sr hol c x ne
    change 4 ≤ F.gram sr hol c x x
    omega
  · have dim : finrank ℂ (V.grading 1) = 24 := by rw [finrank_eq_card_basis F.b]; simp [Axis]
    exact (Nat.card_congr (F.shellEquiv sr hol c)).symm.trans (shortest_count sr hol c F.comm dim)

#print axioms lattice_geometry
#check lattice_geometry
end Frame
end MonsterRoute.Canonical
