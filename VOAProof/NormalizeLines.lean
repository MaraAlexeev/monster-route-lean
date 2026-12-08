import LeadingAlgebra
import CocycleSplit
import LeechUnique

/-! Match the leading products with the actual cocycle used by LeanVOA.
The ratio of the two multiplication tables is symmetric. Splitting the
resulting abelian extension fixes all phases simultaneously. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine Neighbour

theorem normalize_factor (L : VOA.IntegralLattice.{0}) (ev : L.Even)
    (f : L.carrier → L.carrier → ℂ) (nz : ∀ x y, f x y ≠ 0)
    (law : ∀ x y z, f x y * f (x+y) z = f y z * f x (y+z))
    (swap : ∀ x y, f y x = (-1 : ℂ) ^ L.form x y * f x y) :
    ∃ a : L.carrier → ℂ, (∀ x, a x ≠ 0) ∧
      ∀ x y, a x * a y * f x y = L.latticeCocycle x y * a (x+y) := by
  have nonzero (x y) : L.latticeCocycle x y ≠ 0 := by
    intro e
    have h := L.latticeCocycle_sq x y
    rw [e,zero_mul] at h
    exact zero_ne_one h
  let r (x y) : ℂˣ := Units.mk0 (f x y / L.latticeCocycle x y)
    (div_ne_zero (nz _ _) (nonzero _ _))
  have sym (x y) : r x y = r y x := by
    apply Units.ext
    change f x y / L.latticeCocycle x y = f y x / L.latticeCocycle y x
    rw [div_eq_div_iff (nonzero _ _) (nonzero _ _),swap x y,← L.latticeCocycle_comm ev x y]
    linear_combination -f x y * L.latticeCocycle y x * L.latticeCocycle_sq x y
  have assoc (x y z) : r x y * r (x+y) z = r y z * r x (y+z) := by
    apply Units.ext
    simp only [r,Units.val_mul,Units.val_mk0,div_mul_div_comm,law x y z,
      L.latticeCocycle_cocycleLaw x y z]
  let d : SymFactor L.carrier ℂˣ := ⟨r,sym,assoc⟩
  obtain ⟨a,ha⟩ := d.split
  refine ⟨fun x => a x,fun x => (a x).ne_zero,fun x y => ?_⟩
  have h := congrArg Units.val (ha x y)
  change (a (x+y) : ℂ) = (a x : ℂ) * (a y : ℂ) * (f x y / L.latticeCocycle x y) at h
  dsimp only
  rw [h,← mul_div_assoc,mul_comm (L.latticeCocycle x y),div_mul_cancel₀ _ (nonzero _ _)]

variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
namespace Frame
variable (F : Frame V) (sr : StronglyRational V) (hol : Holomorphic V)
    (c : V.centralCharge = 24)

structure LeechLines (e : leech.carrier ≃ₗ[ℤ] ↥(F.chargeGroup sr)) where
  v : leech.carrier → A
  nz : ∀ x, v x ≠ 0
  homogeneous : ∀ x, ∃ n, v x ∈ V.grading n
  high : ∀ x, Highest V (e x).val (v x)
  product : ∀ x y, V.smul (v x) (-leech.form x y - 1) (v y) =
    leech.latticeCocycle x y • v (x+y)
  above : ∀ x y i, -leech.form x y - 1 < i → V.smul (v x) i (v y) = 0

theorem normalized_lines (e : leech.carrier ≃ₗ[ℤ] ↥(F.chargeGroup sr))
    (iso : ∀ x y, F.gram sr hol c (e x) (e y) = leech.form x y) :
    Nonempty (F.LeechLines sr e) := by
  obtain ⟨l⟩ := F.lines_exist sr
  obtain ⟨a,nz,law⟩ := normalize_factor leech leech_even (fun x y => l.coeff hol c (e x) (e y))
    (fun x y => l.nonzero hol c (e x) (e y))
    (fun x y z => by simp only [map_add]; exact l.cocycle hol c _ _ _)
    (fun x y => by rw [l.exchange hol c,iso,neg_one_zpow_eq_ite])
  have idx (x y) : -leech.form x y - 1 = F.lastMode sr hol c (e x) (e y) := by
    rw [lastMode,iso]
  refine ⟨⟨fun x => a x • l.v (e x),fun x => smul_ne_zero (nz x) (l.nz _),
    fun x => ⟨_,Submodule.smul_mem _ _ (l.mem _)⟩,?_,?_,?_⟩⟩
  · intro x
    constructor
    · intro u i hi
      rw [V.smul_smul_right,(l.high _).kill u i hi,smul_zero]
    · intro u
      rw [V.smul_smul_right,(l.high _).eig,smul_comm]
  · intro x y
    rw [idx,V.smul_smul_left,V.smul_smul_right,l.product hol c,map_add,
      smul_smul,smul_smul,smul_smul,law]
  · intro x y i hi
    rw [idx] at hi
    rw [V.smul_smul_left,V.smul_smul_right,(l.top hol c _ _).2 i hi,smul_zero,smul_zero]

theorem leech_products :
    ∃ e : leech.carrier ≃ₗ[ℤ] ↥(F.chargeGroup sr),
      (∀ x y, F.gram sr hol c (e x) (e y) = leech.form x y) ∧
      Nonempty (F.LeechLines sr e) := by
  obtain ⟨e,h⟩ := F.leech_isometry sr hol c
  exact ⟨e,h,F.normalized_lines sr hol c e h⟩

end Frame
#print axioms normalize_factor
#print axioms Frame.leech_products
#print Frame.LeechLines
#check Frame.leech_products
end MonsterRoute.Canonical
