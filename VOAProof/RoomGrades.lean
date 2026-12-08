import GridSpace
import OscillatorDegree
import ColumnGrading
import ChargedSectors
import RoomConditions

/-! An integer grade is specified coefficient by coefficient. The charge
and the oscillator monomial determine the weight left for the row. -/
noncomputable section
namespace MonsterRoute.Oscillators
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Reflection
open PowerSectors PowerSectors.Desc
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {n : ℕ} [NeZero n] {e : ExtendsFixed g W}
    (T : ReturnGrid e n)


def shift (n : ℕ) (d : ℤ × ℤ) (w : Word) : ℂ :=
  PowerSectors.total n (first d) (second n d) (degree w)

def costLeft (n : ℕ) (d : ℤ × ℤ) (w : Word) (k : ℤ) : ℂ := k - shift n d w

def readAt (d : ℤ × ℤ) (w : Word) :
    Room T →ₗ[ℂ] (T.rows (residue n d.1)).X.carrier where
  toFun x := (x d w).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def grade (k : ℤ) : Submodule ℂ (Room T) :=
  ⨅ d, ⨅ w, ((T.rows (residue n d.1)).X.twist.weight (costLeft n d w k)).comap (readAt T d w)

theorem grade_iff (k : ℤ) (x : Room T) :
    x ∈ grade T k ↔ ∀ d w, (x d w).val ∈ (T.rows (residue n d.1)).X.twist.weight (costLeft n d w k) := by
  simp only [grade,Submodule.mem_iInf,Submodule.mem_comap]
  rfl

def monomial (d : ℤ × ℤ) (w : Word) : fiber T d →ₗ[ℂ] Room T :=
  (DirectSum.lof ℂ _ (fun j => Space (fiber T j)) d).comp (Finsupp.lsingle w)

theorem mono_grade (d w k) (x : fiber T d)
    (hx : x.val ∈ (T.rows (residue n d.1)).X.twist.weight (costLeft n d w k)) :
    monomial T d w x ∈ grade T k := by
  apply (grade_iff T _ _).mpr
  intro t u
  change ((DirectSum.component ℂ _ (fun j => Space (fiber T j)) t
    (DirectSum.lof ℂ _ _ d (Finsupp.single w x))) u).val ∈ _
  by_cases h : d = t
  · subst t
    rw [DirectSum.component.lof_self]
    by_cases a : w = u
    · subst u
      rwa [Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne' a]
    exact Submodule.zero_mem _
  rw [DirectSum.component.of,dite_eq_right h]
  exact Submodule.zero_mem _

theorem pure_grade (d) (x : fiber T d) (h) (hx : x.val ∈ (T.rows (residue n d.1)).X.twist.weight h)
    (k : ℤ) (eq : PowerSectors.total n (first d) (second n d) h = k) :
    put (fiber T) d x ∈ grade T k := by
  apply mono_grade T d 0 k x
  rwa [show costLeft n d 0 k = h by simp [costLeft,shift,← eq,PowerSectors.total]]

theorem independent : iSupIndep (grade T) := by
  rw [iSupIndep_def]
  intro k
  apply Submodule.disjoint_def.mpr
  intro x hx hy
  apply DFinsupp.ext
  intro d
  apply Finsupp.ext
  intro w
  apply Subtype.ext
  let M := (T.rows (residue n d.1)).X.twist
  have indep : iSupIndep M.weight :=
    M.isInternal.submodule_iSupIndep
  have inj : Function.Injective (costLeft n d w) := by
    intro a b e
    exact Int.cast_injective (α := ℂ) (sub_left_inj.mp e)
  have dis := iSupIndep_def.mp (indep.comp inj) k
  apply Submodule.disjoint_def.mp dis _ ((grade_iff T _ _).mp hx d w)
  have le : (⨆ t, ⨆ _ : t ≠ k, grade T t) ≤
      (⨆ t, ⨆ _ : t ≠ k, M.weight (costLeft n d w t)).comap (readAt T d w) := by
    refine iSup_le fun t => iSup_le fun ne y m => ?_
    exact (le_iSup₂ (f := fun a (_ : a ≠ k) => M.weight (costLeft n d w a)) t ne)
      ((grade_iff T _ _).mp m d w)
  exact le hy

#print axioms pure_grade
#print axioms independent
end MonsterRoute.Oscillators
end

/-! The spin and isotropy laws force integral total weight on the entire
space. This includes arbitrary oscillator excitations. -/
noncomputable section
namespace MonsterRoute.Oscillators
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Reflection
open PowerSectors PowerSectors.Desc
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {n : ℕ} [NeZero n] {e : ExtendsFixed g W}
    (T : ReturnGrid e n)


theorem mono_integral (hn : 1 < n) (d w) (x : fiber T d) (h)
    (hx : x.val ∈ (T.rows (residue n d.1)).X.twist.weight h) :
    ∃ k, monomial T d w x ∈ grade T k := by
  by_cases nz : x.val = 0
  · exact ⟨0,by rw [show x = 0 from Subtype.ext nz,map_zero];exact Submodule.zero_mem _⟩
  obtain ⟨j,eq⟩ := integral_charge (T.rows (residue n d.1)).law.row.lift hn
    (residue_label (n := n) d) hx x.property nz
  refine ⟨j + degree w,mono_grade T d w _ x ?_⟩
  have a : costLeft n d w (j + degree w) = h := by
    unfold costLeft shift
    push_cast
    rw [← eq]
    unfold PowerSectors.total
    ring
  rwa [a]

theorem internal_grade (hn : 1 < n) : DirectSum.IsInternal (grade T) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (independent T) (top_unique ?_)
  intro x hx
  clear hx
  induction x using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | add _ _ h k => exact Submodule.add_mem _ h k
  | of d p =>
    let L := DirectSum.lof ℂ _ (fun j => Space (fiber T j)) d
    change L p ∈ ⨆ k, grade T k
    induction p using Finsupp.induction_linear with
    | zero => rw [map_zero];exact Submodule.zero_mem _
    | add _ _ h k => rw [map_add];exact Submodule.add_mem _ h k
    | single w y =>
      refine T.by_cell (j := residue n d.2) (residue n d.1)
        (fun u => monomial T d w u ∈ ⨆ k, grade T k) ?_ ?_ y
      · intro h u hu
        obtain ⟨k,hk⟩ := mono_integral T hn d w u h hu
        exact le_iSup (grade T) k hk
      · intro u v a b
        rw [map_add]
        exact Submodule.add_mem _ a b

#print axioms internal_grade
end MonsterRoute.Oscillators
end

/-! An explicit finite box for every homogeneous state. Nonnegativity of
the row weights suffices, including the vacuum row. -/
noncomputable section
namespace MonsterRoute.Oscillators
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Reflection
open PowerSectors PowerSectors.Desc
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {n : ℕ} [NeZero n] {e : ExtendsFixed g W}
    (T : ReturnGrid e n)


def radius (n : ℕ) (k : ℤ) : ℤ := 4*n*factor n*k

omit [NeZero n] in
theorem box_bound (hn : 1 < n) (d w k) (h : 0 ≤ (costLeft n d w k).re) :
    0 ≤ k ∧ (degree w : ℤ) ≤ k ∧
    first d ∈ Set.Icc (-(radius n k)) (radius n k) ∧
    second n d ∈ Set.Icc (-(radius n k)) (radius n k) := by
  let p : ℝ := first d
  let q : ℝ := second n d
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have pm : (1:ℝ) ≤ factor n := by exact_mod_cast (show 1 ≤ factor n from factor_pos hn)
  have mm : (0:ℝ) < factor n := by linarith
  have eq : costLeft n d w k =
      (((k:ℝ)-(p^2/(4*n)+q^2/(4*n*factor n)+degree w) : ℝ) : ℂ) := by
    simp [costLeft,shift,PowerSectors.total,p,q]
  rw [eq,Complex.ofReal_re] at h
  have a : 0 ≤ p^2/(4*n) := by positivity
  have b : 0 ≤ q^2/(4*n*factor n) := by positivity
  have c : (0:ℝ) ≤ degree w := by positivity
  have hk : (0:ℝ) ≤ k := by linarith
  have hw : (degree w:ℝ) ≤ k := by linarith
  have hp := (div_le_iff₀ (by positivity : (0:ℝ) < 4*n)).mp
    (show p^2/(4*n) ≤ k by linarith)
  have hq := (div_le_iff₀ (by positivity : (0:ℝ) < 4*n*factor n)).mp
    (show q^2/(4*n*factor n) ≤ k by linarith)
  have bigger := mul_le_mul_of_nonneg_left pm (show (0:ℝ) ≤ k*(4*n) by positivity)
  have hp' : (first d:ℝ)^2 ≤ 4*n*factor n*(k:ℝ) := by change p^2 ≤ _;linarith
  have hq' : (second n d:ℝ)^2 ≤ 4*n*factor n*(k:ℝ) := by change q^2 ≤ _;linarith
  have bound (x : ℤ) (hx : x^2 ≤ radius n k) : x ∈ Set.Icc (-(radius n k)) (radius n k) := by
    have a : x ≤ -1 ∨ x = 0 ∨ 1 ≤ x := by omega
    rcases a with h|h|h <;> constructor <;> nlinarith
  unfold radius
  exact ⟨by exact_mod_cast hk,by exact_mod_cast hw,
    bound _ (by unfold radius;exact_mod_cast hp'),bound _ (by unfold radius;exact_mod_cast hq')⟩

theorem live_box (hn : 1 < n) {k} {x : Room T} (hx : x ∈ grade T k)
    (d w) (ne : x d w ≠ 0) :
    0 ≤ k ∧ (degree w : ℤ) ≤ k ∧
    first d ∈ Set.Icc (-(radius n k)) (radius n k) ∧
    second n d ∈ Set.Icc (-(radius n k)) (radius n k) := by
  have m := (grade_iff T _ _).mp hx d w
  let S := T.rows (residue n d.1)
  exact box_bound hn d w k (S.low.trans (S.X.low _ (fun eq => ne (Subtype.ext (eq.le m)))))

theorem negative_grade (hn : 1 < n) (k : ℤ) (hk : k < 0) : grade T k = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  rw [Submodule.mem_bot]
  apply DFinsupp.ext
  intro d
  apply Finsupp.ext
  intro w
  by_contra ne
  exact hk.not_ge (live_box T hn hx d w ne).1

#print axioms live_box
#print axioms negative_grade
end MonsterRoute.Oscillators
end

/-! Restrict to the finite box and retain one finite-dimensional
twisted weight space at each coordinate. This loses no information. -/
noncomputable section
namespace MonsterRoute.Oscillators
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Reflection
open PowerSectors PowerSectors.Desc
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {n : ℕ} [NeZero n] {e : ExtendsFixed g W}
    (T : ReturnGrid e n)


def Inside (n : ℕ) (k : ℤ) (a : (ℤ × ℤ) × Word) : Prop :=
  degree a.2 ≤ k.toNat ∧
  first a.1 ∈ Set.Icc (-(radius n k)) (radius n k) ∧
  second n a.1 ∈ Set.Icc (-(radius n k)) (radius n k)

omit [NeZero n] in
theorem finite_inside (hn : 1 < n) (k : ℤ) : Finite {a // Inside n k a} := by
  let I := Set.Icc (-(radius n k)) (radius n k)
  let _ : Finite I := (Set.finite_Icc _ _).to_subtype
  let _ := finite_words k.toNat
  let f : {a // Inside n k a} → I × I × {w : Word // degree w ≤ k.toNat} :=
    fun a => (⟨_,a.property.2.1⟩,⟨_,a.property.2.2⟩,⟨_,a.property.1⟩)
  apply Finite.of_injective f
  intro a b h
  exact Subtype.ext (Prod.ext
    (exact_injective hn (congrArg (fun t => t.1.val) h) (congrArg (fun t => t.2.1.val) h))
    (congrArg (fun t => t.2.2.val) h))

theorem outside_zero (hn : 1 < n) {k} {x : Room T} (hx : x ∈ grade T k)
    {d w} (out : ¬ Inside n k (d,w)) : x d w = 0 := by
  by_contra ne
  obtain ⟨_,a,h⟩ := live_box T hn hx d w ne
  exact out ⟨by dsimp;omega,h⟩

theorem finite_grade (hn : 1 < n) (k : ℤ) : FiniteDimensional ℂ (grade T k) := by
  classical
  let I := {a // Inside n k a}
  let _ : Finite I := finite_inside hn k
  let _ := Fintype.ofFinite I
  let U (a : I) := (T.rows (residue n a.val.1.1)).X.twist.weight (costLeft n a.val.1 a.val.2 k)
  let _ : ∀ a : I, FiniteDimensional ℂ (U a) := fun a =>
    (T.rows (residue n a.val.1.1)).X.twist.finrank _
  let f : grade T k →ₗ[ℂ] ∀ a : I, U a :=
    LinearMap.pi fun a => ((readAt T a.val.1 a.val.2).comp (grade T k).subtype).codRestrict _
      (fun x => (grade_iff T _ _).mp x.property _ _)
  refine Module.Finite.of_injective f ?_
  intro x y eq
  apply Subtype.ext
  apply DFinsupp.ext
  intro d
  apply Finsupp.ext
  intro w
  by_cases h : Inside n k (d,w)
  · let a : I := ⟨(d,w),h⟩
    exact Subtype.ext (congrArg (fun z : U a => z.val) (congrFun eq a))
  exact (outside_zero T hn x.property h).trans (outside_zero T hn y.property h).symm

#print axioms finite_inside
#print axioms finite_grade
end MonsterRoute.Oscillators
end

/-! Only the constant monomial at zero momentum can have energy zero.
There the prescribed neutral action identifies the vacuum line. -/
noncomputable section
namespace MonsterRoute.Oscillators
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Reflection
open PowerSectors PowerSectors.Desc
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {n : ℕ} [NeZero n] {e : ExtendsFixed g W}
    (T : ReturnGrid e n)


theorem zero_only (hn : 1 < n) {x : Room T} (hx : x ∈ grade T 0) :
    put (fiber T) (0,0) (x (0,0) 0) = x := by
  have vanish (d w) (ne : ¬ (d = (0,0) ∧ w = 0)) : x d w = 0 := by
    by_contra nz
    obtain ⟨_,a,⟨b,c⟩,u,v⟩ := live_box T hn hx d w nz
    simp only [radius,mul_zero,neg_zero] at b c u v
    exact ne ⟨exact_injective hn ((le_antisymm c b).trans (by simp [first]))
      ((le_antisymm v u).trans (by simp [second])),degree_eq_zero (by omega)⟩
  apply DFinsupp.ext
  intro d
  apply Finsupp.ext
  intro w
  by_cases hd : (0,0) = d
  · subst d
    by_cases hw : w = 0
    · subst w
      exact ground_at _ _ _
    rw [at_put,vanish (0,0) w (by simp [hw])]
    exact Finsupp.single_eq_of_ne' (Ne.symm hw)
  rw [off_put _ hd,vanish d w (fun h => hd h.1.symm)]
  rfl

theorem peak_grade (x : fiber T (0,0)) (k : ℤ) :
    put (fiber T) (0,0) x ∈ grade T k ↔
      fixedMode T (fixedTheory g).conformalVector 1 (put (fiber T) (0,0) x) =
        (k:ℂ) • put (fiber T) (0,0) x := by
  rw [fixed_put,← map_smul,(put_injective _ _).eq_iff]
  have eq : costLeft n (0,0) 0 k = k := by simp [costLeft,shift,PowerSectors.total,first,second]
  have iff : put (fiber T) (0,0) x ∈ grade T k ↔
      x.val ∈ (T.rows (residue n 0)).X.twist.weight k := by
    constructor
    · intro h
      have a := (grade_iff T _ _).mp h (0,0) 0
      rwa [ground_at,eq] at a
    intro h
    exact pure_grade T _ _ _ h k (by simp [PowerSectors.total,first,second])
  rw [iff,Fractional.weight_iff,Subtype.ext_iff]
  change _ ↔ mode ((restrictedY (T.rows (residue n 0)).X) (fixedTheory g).conformalVector) 1 x.val = _
  rw [restricted_mode,one_mul]
  rfl

theorem neutral_grade (hn : 1 < n) (P : Neutral T) (u) (k : ℤ) :
    P.map u ∈ grade T k ↔ u ∈ (fixedTheory g).grading k := by
  obtain ⟨x,h⟩ := (current_peak (fiber T) (n := n) (m := factor n)
    (by exact_mod_cast (NeZero.ne n)) (by exact_mod_cast (factor_pos hn).ne') _ _).mp
    (Neutral.peak T P u)
  rw [← h,peak_grade,h,← P.act,← map_smul,P.inj.eq_iff,
    Deform.grading_eq_L_zero_eigenspace,End.mem_eigenspace_iff]
  rfl

theorem vacuum_line (hn : 1 < n) (P : Neutral T) :
    grade T 0 = ℂ ∙ Neutral.vac T P := by
  apply le_antisymm
  · intro x hx
    have peak : AtCharge T (0,0) x :=
      (current_peak (fiber T) (n := n) (m := factor n)
        (by exact_mod_cast (NeZero.ne n)) (by exact_mod_cast (factor_pos hn).ne') _ _).mpr
        ⟨_,zero_only T hn hx⟩
    obtain ⟨u,rfl⟩ := (P.exactImage x).mp peak
    rw [neutral_grade T hn P,(fixedTheory g).vacuum_grade,Submodule.mem_span_singleton] at hx
    obtain ⟨a,rfl⟩ := hx
    exact Submodule.mem_span_singleton.mpr ⟨a,(map_smul P.map a _).symm⟩
  rw [Submodule.span_singleton_le_iff_mem]
  exact (neutral_grade T hn P _ _).mpr (fixedTheory g).vacuum_mem

#print axioms neutral_grade
#print axioms vacuum_line
end MonsterRoute.Oscillators
end
