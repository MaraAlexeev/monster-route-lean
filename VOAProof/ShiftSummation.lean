import DescendantChange

/-! Two elementary summations behind the derivative identities. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA Module Finset
set_option maxHeartbeats 1400000
variable {A : Type} [AddCommGroup A] [Module ℂ A]

theorem shift_sum (M : ℕ) (g w v : ℕ → A) (last : v M = 0) (first : g 0 = w 0)
    (step' : ∀ i : ℕ, g (i+1) = w (i+1) + ((i+1:ℕ):ℂ) • v i) :
    fold (M+1) g = fold (M+1) w - fold (M+1) v := by
  simp only [apply_fold]
  rw [sum_range_succ' (fun j => coeff j • g j),sum_range_succ' (fun j => coeff j • w j),
    sum_range_succ (fun j => coeff j • v j),first,last,smul_zero,add_zero]
  have h : (∑ i ∈ range M, coeff (i+1) • g (i+1)) =
      (∑ i ∈ range M, coeff (i+1) • w (i+1)) - ∑ i ∈ range M, coeff i • v i := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [step',smul_add,smul_smul,step,neg_smul,sub_eq_add_neg]
  rw [h]
  abel

def both (M N : ℕ) (f : ℕ → ℕ → A) := fold M fun p => fold N (f p)

theorem swap (M N : ℕ) (f : ℕ → ℕ → A) :
    both M N f = both N M (fun j l => f l j) := by
  simp only [both,apply_fold,smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => smul_comm _ _ _

theorem collapse (M N : ℕ) (f g : ℕ → ℕ → A) (c b : ℂ)
    (last : ∀ j, f M j = 0) (side : ∀ l, f l N = 0)
    (first : ∀ j : ℕ, g 0 j = f 0 (j+1) + (c+j) • f 0 j)
    (step' : ∀ l j : ℕ, g (l+1) j =
      f (l+1) (j+1) + (c-((l+1:ℕ):ℂ)+j) • f (l+1) j +
      (((l+1:ℕ):ℂ)*(b-l)) • f l j) :
    both (M+1) N g = (c-b) • both (M+1) N f := by
  let w := fun (j l : ℕ) => f l (j+1) + (c-l+j) • f l j
  let v := fun (j l : ℕ) => (b-l) • f l j
  have one (j : ℕ) : fold (M+1) (fun l => g l j) =
      fold (M+1) (fun l => f l (j+1)) + (c-b+j) • fold (M+1) (fun l => f l j) := by
    have e := shift_sum M (fun l => g l j) (w j) (v j) (by simp [v,last])
      (by simp [w,first]) (fun l => by simp only [step',w,v,smul_smul])
    rw [e,← map_sub,← map_smul,← map_add]
    apply congrArg (fold (M+1))
    funext l
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,w,v]
    module
  let u := fun j => fold (M+1) (fun l => f l j)
  have z : u N = 0 := by simp [u,side,apply_fold]
  have eq : (fun j => fold (M+1) (fun l => g l j)) =
      (fun j => u (j+1)) + (c-b) • u + (fun j : ℕ => (j:ℂ) • u j) := by
    funext j
    simp only [one,Pi.add_apply,Pi.smul_apply,u,add_smul,add_assoc]
  rw [swap _ _ g,swap _ _ f]
  change fold N (fun j => fold (M+1) (fun l => g l j)) = (c-b) • fold N u
  rw [eq,map_add,map_add,map_smul,moment N u z]
  abel

/-- The same identity with a translation acting on the output. -/
theorem collapse_other (M N : ℕ) (f g t : ℕ → ℕ → A) (c b : ℂ) (D : End ℂ A)
    (last : ∀ l, f l N = 0) (side : ∀ j, f M j = 0)
    (first : ∀ l : ℕ, g l 0 = f (l+1) 0 + (c+l) • f l 0 - D (t l 0))
    (step' : ∀ l j : ℕ, g l (j+1) =
      f (l+1) (j+1) + (c-((j+1:ℕ):ℂ)+l) • f l (j+1) - D (t l (j+1)) +
      (((j+1:ℕ):ℂ)*(b-j)) • f l j) :
    both M (N+1) g = (c-b) • both M (N+1) f - D (both M (N+1) t) := by
  let u := fun j l => g l j + D (t l j)
  have e := collapse N M (fun j l => f l j) u c b last side
    (fun l => by simp [u,first])
    (fun j l => by dsimp [u]; rw [step']; abel)
  rw [swap _ _ u,← swap _ _ f] at e
  have eq : both M (N+1) (fun l j => u j l) =
      both M (N+1) g + D (both M (N+1) t) := by
    unfold both
    rw [map_fold,← map_add]
    apply congrArg (fold M)
    funext l
    rw [Pi.add_apply,map_fold,← map_add]
    rfl
  exact eq_sub_of_add_eq (eq.symm.trans e)

#print axioms collapse
#print axioms collapse_other
end MonsterRoute.PowerSectors.Desc
end
