import RoomGrades
import NeutralPlacement
import AxisLocality

/-! All current modes have the required integral weight shifts. -/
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


theorem create_at {M : Type} [AddCommGroup M] [Module ℂ M] (i : Letter) (x : Space M) (w : Word) :
    create i x (w + step i) = x w := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ a b => simp only [map_add,Finsupp.add_apply,a,b]
  | single t y =>
    rw [create_word]
    by_cases h : t = w
    · subst t
      simp
    rw [Finsupp.single_eq_of_ne' (show t + step i ≠ w + step i from fun e => h (add_right_cancel e)),
      Finsupp.single_eq_of_ne' h]

theorem create_zero {M : Type} [AddCommGroup M] [Module ℂ M] (i : Letter) (x : Space M) (w : Word)
    (h : w i = 0) : create i x w = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ a b => simp only [map_add,Finsupp.add_apply,a,b,add_zero]
  | single t y =>
    rw [create_word,Finsupp.single_eq_of_ne']
    rintro rfl
    simp [step] at h

theorem up_grade {x : Room T} {k} (hx : x ∈ grade T k) (i : Letter) :
    up (fiber T) i x ∈ grade T (k + (i.2+1)) := by
  apply (grade_iff T _ _).mpr
  intro d w
  change (create i (x d) w).val ∈ _
  by_cases h : w i = 0
  · rw [create_zero _ _ _ h]
    exact Submodule.zero_mem _
  obtain ⟨u,rfl⟩ : ∃ u, w = u + step i := ⟨_,(tsub_add_cancel_of_le (step_le i h)).symm⟩
  rw [create_at,show costLeft n d (u+step i) (k+(i.2+1)) = costLeft n d u k by
    unfold costLeft shift PowerSectors.total
    rw [degree_add,degree_step]
    push_cast
    ring]
  exact (grade_iff T _ _).mp hx d u

theorem down_grade {x : Room T} {k} (hx : x ∈ grade T k) (i : Letter) :
    down (fiber T) i x ∈ grade T (k - (i.2+1)) := by
  apply (grade_iff T _ _).mpr
  intro d w
  change (erase i (x d) w).val ∈ _
  rw [erase_at,show costLeft n d w (k-(i.2+1)) = costLeft n d (w+step i) k by
    unfold costLeft shift PowerSectors.total
    rw [degree_add,degree_step]
    push_cast
    ring]
  exact Submodule.smul_mem _ _ ((grade_iff T _ _).mp hx d (w+step i))

theorem current_grade {x : Room T} {k} (hx : x ∈ grade T k) (c : Bool) (l : ℤ) :
    axisMode T c l x ∈ grade T (k-l) := by
  match l with
  | .ofNat 0 =>
    rw [show k - (Int.ofNat 0) = k from sub_zero k]
    apply (grade_iff T _ _).mpr
    intro d w
    exact Submodule.smul_mem _ (charge (factor n) c d) ((grade_iff T _ _).mp hx d w)
  | .ofNat (j+1) =>
    rw [show k - Int.ofNat (j+1) = k - ((j:ℤ)+1) by change k - ((j+1:ℕ):ℤ) = _;push_cast;rfl]
    exact Submodule.smul_mem _ (freq (c,j) * level n (factor n) c) (down_grade T hx (c,j))
  | .negSucc j =>
    rw [show k - Int.negSucc j = k + ((j:ℤ)+1) by omega]
    exact up_grade T hx (c,j)

#print axioms current_grade
end MonsterRoute.Oscillators
end

/-! The sector projections collect exact charges with the same residue.
They preserve energy and resolve the identity. -/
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


open Gluing
open scoped Classical

def sector (i : glue n) : End ℂ (Room T) :=
  DirectSum.lmap fun d => if axes n d = i then LinearMap.id else 0

theorem sector_at (i : glue n) (x : Room T) (d) :
    sector T i x d = if axes n d = i then x d else 0 := by
  change (if axes n d = i then LinearMap.id else (0 : End ℂ (Space (fiber T d)))) (x d) = _
  split <;> rfl

theorem sectors_sum [Fintype (glue n)] (x : Room T) : ∑ i, sector T i x = x := by
  apply DFinsupp.ext
  intro d
  let L := DirectSum.component ℂ _ (fun j => Space (fiber T j)) d
  change L (∑ i, sector T i x) = x d
  rw [map_sum]
  change ∑ i, sector T i x d = x d
  simp [sector_at]

theorem sector_idem (i) (x : Room T) : sector T i (sector T i x) = sector T i x := by
  apply DFinsupp.ext
  intro d
  simp only [sector_at]
  split <;> rfl

theorem sector_off (i j) (ne : i ≠ j) (x : Room T) : sector T i (sector T j x) = 0 := by
  apply DFinsupp.ext
  intro d
  rw [sector_at,sector_at]
  by_cases e : axes n d = i
  · rw [e,ite_eq_left rfl,ite_eq_right ne]
    rfl
  rw [ite_eq_right e]
  rfl

theorem sector_pure (d) (x : Room T) (h : ∀ t, d ≠ t → x t = 0) : sector T (axes n d) x = x := by
  apply DFinsupp.ext
  intro t
  rw [sector_at]
  by_cases e : d = t
  · subst t
    simp
  simp [h t e]

theorem sector_grade (i k) (x : Room T) (hx : x ∈ grade T k) : sector T i x ∈ grade T k := by
  apply (grade_iff T _ _).mpr
  intro d w
  rw [sector_at]
  split
  · exact (grade_iff T _ _).mp hx d w
  exact Submodule.zero_mem _

#print axioms sectors_sum
#print axioms sector_off
#print axioms sector_grade
end MonsterRoute.Oscillators
end

/-! The prescribed stress vector is neutral of energy two. -/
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


open Gluing
def stress (P : Neutral T) :=
  P.map (fixedTheory g).conformalVector +
    (1/(4*(n:ℂ))) • axisMode T false (-1) (axisState T (Neutral.vac T P) false) +
    (1/(4*(n:ℂ)*factor n)) • axisMode T true (-1) (axisState T (Neutral.vac T P) true)

theorem neutral_sector (hn : 1 < n) (P : Neutral T) (u) : sector T 0 (P.map u) = P.map u := by
  obtain ⟨x,h⟩ := (current_peak (fiber T) (n := n) (m := factor n)
    (by exact_mod_cast (NeZero.ne n)) (by exact_mod_cast (factor_pos hn).ne') _ _).mp
    (Neutral.peak T P u)
  rw [← h,← map_zero (axes n)]
  exact sector_pure T 0 _ (fun t ne => off_put _ (show ((0,0):ℤ × ℤ) ≠ t from ne) x)

theorem up_sector (i : glue n) (a : Letter) (x : Room T) :
    sector T i (up (fiber T) a x) = up (fiber T) a (sector T i x) := by
  apply DFinsupp.ext
  intro d
  rw [sector_at]
  change (if axes n d = i then create a (x d) else 0) = create a (sector T i x d)
  rw [sector_at]
  split
  · rfl
  exact (map_zero _).symm

theorem stress_sector (hn : 1 < n) (P : Neutral T) : sector T 0 (stress T P) = stress T P := by
  have h (c) : sector T 0 (axisMode T c (-1) (axisState T (Neutral.vac T P) c)) =
      axisMode T c (-1) (axisState T (Neutral.vac T P) c) := by
    let L := up (fiber T) (c,0)
    change sector T 0 (L (L (P.map (fixedTheory g).vacuum))) = _
    unfold L
    rw [up_sector,up_sector,neutral_sector T hn]
    rfl
  unfold stress
  rw [map_add,map_add,map_smul,map_smul,h,h,neutral_sector T hn]

theorem stress_grade (hn : 1 < n) (P : Neutral T) : stress T P ∈ grade T 2 := by
  have v : Neutral.vac T P ∈ grade T 0 := (neutral_grade T hn P _ _).mpr (fixedTheory g).vacuum_mem
  have a (c) : axisMode T c (-1) (axisState T (Neutral.vac T P) c) ∈ grade T 2 := by
    have b := current_grade T v c (-1)
    rw [show (0:ℤ)-(-1) = 1 by decide] at b
    have t := current_grade T b c (-1)
    rw [show (1:ℤ)-(-1) = 2 by decide] at t
    exact t
  unfold stress
  refine (grade T 2).add_mem ((grade T 2).add_mem ?_ ((grade T 2).smul_mem _ (a false)))
    ((grade T 2).smul_mem _ (a true))
  exact (neutral_grade T hn P (fixedTheory g).conformalVector 2).mpr (fixedTheory g).conformal_mem

#print axioms stress_grade
#print axioms stress_sector
end MonsterRoute.Oscillators
end

/-! The vector-space data for a conformal extension are fixed. This
file isolates the identities involving its as yet unknown fields. -/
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


open Gluing

theorem coefficients_at {M : Type} [AddCommGroup M] [Module ℂ M]
    (L : End ℂ M) (x : Space M) (w) : coefficients L x w = L (x w) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => simp only [map_add,Finsupp.add_apply,h,k]
  | single u v =>
    unfold coefficients
    rw [Finsupp.lsum_single]
    change Finsupp.single u (L v) w = _
    by_cases a : u = w
    · subst u
      simp
    rw [Finsupp.single_eq_of_ne' a,Finsupp.single_eq_of_ne' a,map_zero]

theorem fixed_unit (k : ℤ) (x : Room T) :
    fixedMode T (fixedTheory g).vacuum k x = mode (1 : FormalDist (End ℂ (Room T))) k x := by
  apply DFinsupp.ext
  intro d
  apply Finsupp.ext
  intro w
  change coefficients (cellAction T (residue n d.1) (residue n d.2) (fixedTheory g).vacuum k) (x d) w = _
  rw [coefficients_at]
  apply Subtype.ext
  change mode ((fixedRow (T.rows (residue n d.1)).X T.pos).YM (fixedTheory g).vacuum) k
    (x d w).val = _
  rw [(fixedRow _ T.pos).vacuum_YM,mode_one,mode_one]
  split <;> rfl

variable [Fintype (glue n)]
structure Laws (P : Neutral T) (D : Fields (glue n) (Room T)) where
  projections : D.proj = sector T
  fixed : ∀ u k x, mode (D.Y (P.map u)) k x = fixedMode T u k x
  currents : ∀ c k x, mode (D.Y (axisState T (Neutral.vac T P) c)) k x = axisMode T c k x
  weight : ∀ {a b} x, x ∈ grade T a → ∀ y, y ∈ grade T b → ∀ m,
    mode (D.Y x) m y ∈ grade T (a+b-m-1)
  create : ∀ x, mode (D.Y x) (-1) (Neutral.vac T P) = x ∧
    ∀ l : ℤ, 0 ≤ l → mode (D.Y x) l (Neutral.vac T P) = 0
  central : ℂ
  vir : ∀ m l : ℤ, ⁅mode (D.Y (stress T P)) (m+1),mode (D.Y (stress T P)) (l+1)⁆ =
    ((m:ℂ)-l) • mode (D.Y (stress T P)) (m+l+1) +
    (if m+l = 0 then (((m:ℂ)^3-m)/12 * central) • (1 : End ℂ (Room T)) else 0)
  energy : ∀ {k : ℤ} x, x ∈ grade T k → mode (D.Y (stress T P)) 1 x = (k:ℂ) • x
  translate : ∀ x, D.Y (mode (D.Y (stress T P)) 0 x) = deriv (D.Y x)

variable {T} {P : Neutral T} {D : Fields (glue n) (Room T)}

def Laws.conformal (H : Laws T P D) (hn : 1 < n) : Conformal D where
  grading := grade T
  internal := internal_grade T hn
  finite := finite_grade T hn
  positive := negative_grade T hn
  project := by rw [H.projections];exact sector_grade T
  weight := H.weight
  vac := Neutral.vac T P
  vac_mem := (neutral_grade T hn P _ _).mpr (fixedTheory g).vacuum_mem
  vac_zero := by rw [H.projections];exact neutral_sector T hn P _
  vac_grade := vacuum_line T hn P
  unit := by
    funext j
    apply LinearMap.ext
    intro x
    have h := (H.fixed (fixedTheory g).vacuum (-j-1) x).trans (fixed_unit T _ x)
    unfold mode at h
    rw [show -(-j-1)-1 = j by omega] at h
    exact h
  create := H.create
  ω := stress T P
  stress_mem := stress_grade T hn P
  stress_zero := by rw [H.projections];exact stress_sector T hn P
  charge := H.central
  vir := H.vir
  energy := H.energy
  translate := H.translate

theorem Laws.on_room (H : Laws T P D) (hn : 1 < n) (axesOK : AxisTests (H.conformal hn)) :
    OnRoom T P D (H.conformal hn) where
  axesTest := axesOK
  vacuum := rfl
  fixed := H.fixed
  currents := H.currents
  project := by rw [H.projections];exact sector_pure T
  raise := by
    intro c k x hx
    change x ∈ grade T k at hx
    have a := current_grade T hx c (-1)
    rw [sub_neg_eq_add] at a
    exact a
  grade := pure_grade T
  stress := rfl

#print axioms fixed_unit
#print axioms Laws.conformal
#print axioms Laws.on_room
end MonsterRoute.Oscillators
end
