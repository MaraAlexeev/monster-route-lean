import OrderChange

/-! The finite input coordinate changes. On the two strings of
L₁ descendants use exp(-L₁) on each input and change sign on
alternate levels of the second (twisted) string. The common scalar
for a choice of branch is left free. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA Module Finset
set_option maxHeartbeats 1400000
variable {A : Type} [AddCommGroup A] [Module ℂ A]

def coeff (j : ℕ) : ℂ := (-1)^j / j.factorial

theorem step (j : ℕ) : coeff (j+1) * ((j+1:ℕ):ℂ) = -coeff j := by
  have a : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  have b : ((j+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero j)
  unfold coeff
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
  field_simp

/-- A cutoff N means that the terms at and beyond N vanish. -/
def fold (N : ℕ) : (ℕ → A) →ₗ[ℂ] A where
  toFun f := ∑ j ∈ range N, coeff j • f j
  map_add' := by intros; simp [smul_add,sum_add_distrib]
  map_smul' := by
    intro c f
    simp only [Pi.smul_apply,RingHom.id_apply,smul_sum]
    exact sum_congr rfl fun j _ => smul_comm _ _ _

theorem apply_fold (N) (f : ℕ → A) :
    fold N f = ∑ j ∈ range N, coeff j • f j := rfl

theorem map_fold {B : Type} [AddCommGroup B] [Module ℂ B]
    (L : A →ₗ[ℂ] B) (N) (f : ℕ → A) :
    L (fold N f) = fold N (fun j => L (f j)) := by
  simp [apply_fold]

theorem moment (N) (f : ℕ → A) (endpt : f N = 0) :
    fold N (fun j : ℕ => (j:ℂ) • f j) = -fold N (fun j => f (j+1)) := by
  let t := fun j => coeff j • (j:ℂ) • f j
  have e := (sum_range_succ t N).symm.trans (sum_range_succ' t N)
  have z : t N = 0 := by simp [t,endpt]
  have z' : t 0 = 0 := by simp [t]
  rw [z,z',add_zero,add_zero] at e
  rw [apply_fold,apply_fold,← sum_neg_distrib]
  exact e.trans (sum_congr rfl fun j _ => by simp only [t,smul_smul,step,neg_smul])

theorem stable {N M : ℕ} (le : N ≤ M) (f : ℕ → A)
    (cut : ∀ j, N ≤ j → f j = 0) : fold M f = fold N f := by
  rw [apply_fold,apply_fold]
  exact (sum_subset (range_mono le) (fun j _ hj => by
    rw [cut j (by simpa using hj),smul_zero])).symm

theorem leading {N : ℕ} (pos : 0 < N) (f : ℕ → A) (cut : ∀ j, 0 < j → f j = 0) :
    fold N f = f 0 := by
  rw [stable pos f (fun j h => cut j h),apply_fold]
  simp [coeff]

/-- A finite string is determined by all its translated tails. -/
theorem recover {N : ℕ} (pos : 0 < N) (f : ℕ → A)
    (cut : ∀ j, N ≤ j → f j = 0)
    (zero : ∀ j, fold N (fun p => f (j+p)) = 0) (j : ℕ) : f j = 0 := by
  induction j using WellFounded.induction (measure fun j => N-j).wf with
  | h j ih =>
    by_cases big : N ≤ j
    · exact cut j big
    have t := zero j
    rw [leading pos _ (fun p hp => ih (j+p) (by change N-(j+p) < N-j; omega)),add_zero] at t
    exact t

abbrev Table (A : Type) := ℕ → ℕ → ℕ → A

/-- First index counts descendants of y, second of x, last is output weight. -/
def changeAt (M N : ℕ) (f : Table A) (l j d : ℕ) :=
  (-1:ℂ)^j • fold M (fun p => fold N (fun q => f (l+p) (j+q) d))

def Bounded (M N : ℕ) (f : Table A) : Prop :=
  ∀ l j d, M ≤ l ∨ N ≤ j → f l j d = 0

theorem change_stable {M N U T : ℕ} {f : Table A} (cut : Bounded M N f)
    (lm : M ≤ U) (ln : N ≤ T) (l j d) :
    changeAt U T f l j d = changeAt M N f l j d := by
  unfold changeAt
  rw [stable lm _ (fun p hp => by
    have e : (fun q => f (l+p) (j+q) d) = 0 := funext fun q => cut _ _ _ (Or.inl (by omega))
    rw [e,map_zero])]
  exact congrArg _ (congrArg (fold M) (funext fun p =>
    stable ln _ (fun q hq => cut _ _ _ (Or.inr (by omega)))))

theorem change_injective {M N : ℕ} {f : Table A} (pm : 0 < M) (pn : 0 < N)
    (cut : Bounded M N f) (d : ℕ) (zero : ∀ l j, changeAt M N f l j d = 0)
    (l j) : f l j d = 0 := by
  apply recover pn (fun t => f l t d) (fun t h => cut _ _ _ (.inr h)) _ j
  intro t
  apply recover pm (fun v => fold N (fun q => f v (t+q) d)) _ _ l
  · intro v hv
    exact (congrArg (fold N) (show (fun q => f v (t+q) d) = 0 from
      funext fun _ => cut _ _ _ (.inl hv))).trans (map_zero _)
  intro v
  exact (smul_eq_zero.mp (zero v t)).resolve_left (pow_ne_zero _ (by norm_num))

private theorem weighted (N) (f : ℕ → A) (endpt : f N = 0) (a : ℂ) :
    fold N (fun j : ℕ => (a+j) • f j) = a • fold N f - fold N (fun j => f (j+1)) := by
  have eq : (fun j : ℕ => (a+j) • f j) = a • f + (fun j : ℕ => (j:ℂ) • f j) :=
    funext fun j => add_smul _ _ _
  rw [eq,map_add,map_smul,moment N f endpt,sub_eq_add_neg]

private theorem weighted_sub (N) (f : ℕ → A) (endpt : f N = 0) (a : ℂ) :
    fold N (fun j : ℕ => (a-j) • f j) = a • fold N f + fold N (fun j => f (j+1)) := by
  have eq : (fun j : ℕ => (a-j) • f j) = a • f - (fun j : ℕ => (j:ℂ) • f j) :=
    funext fun j => sub_smul _ _ _
  rw [eq,map_sub,map_smul,moment N f endpt,sub_neg_eq_add]

/-- Both descendant terms occur with positive sign after the coordinate
change. No highest-vector hypothesis is used. -/
theorem change_ward {M N : ℕ} {f : Table A} (cut : Bounded M N f)
    (L : End ℂ A) (a : ℂ)
    (ward : ∀ l j d, L (f l j (d+1)) = (a-l+j+d) • f l j d)
    (l j d : ℕ) :
    L (changeAt M N f l j (d+1)) =
      (a-l+j+d) • changeAt M N f l j d +
        changeAt M N f (l+1) j d + changeAt M N f l (j+1) d := by
  let U := fun p => fold N (fun q => f (l+p) (j+q) d)
  let T := fun p => fold N (fun q => f (l+p) (j+1+q) d)
  let c := a-l+j+d
  have inner (p : ℕ) :
      L (fold N (fun q => f (l+p) (j+q) (d+1))) = ((c-(p:ℂ)) • U - T) p := by
    rw [map_fold]
    have h := weighted N (fun q => f (l+p) (j+q) d)
      (cut _ _ _ (.inr (by omega))) (c-p)
    simp only [ward,Nat.cast_add,Pi.sub_apply,Pi.smul_apply,U,T]
    rw [← show (fun q => f (l+p) (j+(q+1)) d) = (fun q => f (l+p) (j+1+q) d) by
      funext q; rw [show j+(q+1) = j+1+q by omega],← h]
    apply congrArg (fold N)
    funext q
    dsimp [c]
    congr 1
    ring
  have last : U M = 0 := by
    unfold U
    rw [show (fun q => f (l+M) (j+q) d) = 0 from funext fun _ => cut _ _ _ (.inl (by omega)),map_zero]
  unfold changeAt
  rw [map_smul,map_fold]
  simp_rw [inner]
  have eq : (fun p : ℕ => ((c-(p:ℂ)) • U - T) p) = (fun p : ℕ => (c-p) • U p) - T := rfl
  rw [eq,map_sub,weighted_sub M U last c,pow_succ]
  have shift : (fun p => U (p+1)) = (fun p => fold N (fun q => f (l+1+p) (j+q) d)) := by
    funext p
    unfold U
    rw [show l+(p+1) = l+1+p by omega]
  rw [shift]
  unfold U T c
  module

theorem change_zero {M N : ℕ} {f : Table A} {l j}
    (zero : ∀ p q d, f (l+p) (j+q) d = 0) (d) : changeAt M N f l j d = 0 := by
  simp [changeAt,apply_fold,zero]

theorem change_mem {M N : ℕ} {f : Table A} (S : Submodule ℂ A) (l j d)
    (mem : ∀ p q, f (l+p) (j+q) d ∈ S) : changeAt M N f l j d ∈ S :=
  by
    simp only [changeAt,apply_fold]
    exact S.smul_mem _ (S.sum_mem fun p _ => S.smul_mem _ (S.sum_mem fun q _ => S.smul_mem _ (mem p q)))

/-- When either string ends immediately, the other may be arbitrarily
long. A zero transformed series at the inputs would force the entire
rectangle to vanish by the lowering identity. -/
theorem change_live {M N : ℕ} {f : Table A} (pm : 0 < M) (pn : 0 < N)
    (cut : Bounded M N f) (L : End ℂ A) (a : ℂ)
    (ward : ∀ l j d, L (f l j (d+1)) = (a-l+j+d) • f l j d)
    (live : ∃ d, f 0 0 d ≠ 0)
    (short : (∀ l j d, f (l+1) j d = 0) ∨ (∀ l j d, f l (j+1) d = 0)) :
    ∃ d, changeAt M N f 0 0 d ≠ 0 := by
  by_contra! no
  obtain ⟨d,nz⟩ := live
  apply nz
  apply change_injective pm pn cut
  intro l j
  rcases short with h|h
  · have z (p q t) : changeAt M N f (p+1) q t = 0 := by
      apply change_zero
      intro u v _
      rw [show p+1+u = p+u+1 by omega,h]
    cases l with
    | succ p => exact z p j d
    | zero =>
      suffices ∀ t, changeAt M N f 0 j t = 0 from this d
      induction j with
      | zero => exact no
      | succ j ih =>
        intro t
        have w := change_ward cut L a ward 0 j t
        rw [ih,ih,map_zero,smul_zero,z,zero_add,zero_add] at w
        exact w.symm
  · have z (p q t) : changeAt M N f p (q+1) t = 0 := by
      apply change_zero
      intro u v _
      rw [show q+1+v = q+v+1 by omega,h]
    cases j with
    | succ q => exact z l q d
    | zero =>
      suffices ∀ t, changeAt M N f l 0 t = 0 from this d
      induction l with
      | zero => exact no
      | succ l ih =>
        intro t
        have w := change_ward cut L a ward l 0 t
        rw [ih,ih,map_zero,smul_zero,z,zero_add,add_zero] at w
        exact w.symm

#print axioms change_live
#print axioms change_stable
#print axioms change_injective
#print axioms change_ward
end MonsterRoute.PowerSectors.Desc
end
