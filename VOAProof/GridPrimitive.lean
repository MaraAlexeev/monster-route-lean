import Mathlib.Data.Int.Init
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-! Integrate a closed difference equation on the entire integer grid,
including negative coordinates. All coefficient groups are written
additively, even when the eventual application uses complex units. -/
namespace MonsterRoute.Gluing
abbrev Grid := ℤ × ℤ
def u : Grid := (1,0)
def v : Grid := (0,1)
variable {H : Type*} [AddCommGroup H]

theorem line (f : ℤ → H) : ∃ p : ℤ → H, p 0 = 0 ∧ ∀ n, p (n+1) = p n + f n := by
  let p (n : ℤ) := Int.inductionOn' (motive := fun _ => H) n 0 0
    (fun z _ a => a + f z) (fun z _ a => a - f (z-1))
  have up (n : ℤ) (hn : 0 ≤ n) : p (n+1) = p n + f n := Int.inductionOn'_add_one hn
  have down (n : ℤ) (hn : n ≤ 0) : p (n-1) = p n - f (n-1) := Int.inductionOn'_sub_one hn
  refine ⟨p,Int.inductionOn'_self,fun n => ?_⟩
  rcases le_or_gt 0 n with h|h
  · exact up n h
  have t := down (n+1) (by omega)
  rw [add_sub_cancel_right] at t
  rw [t,sub_add_cancel]

omit [AddCommGroup H] in
theorem line_const (p : ℤ → H) (step : ∀ i, p (i+1) = p i) (n : ℤ) : p n = p 0 := by
  refine Int.inductionOn' n 0 rfl (fun i _ ih => (step i).trans ih) (fun i _ ih => ?_)
  rw [← step (i-1),sub_add_cancel,ih]

omit [AddCommGroup H] in
theorem grid_const (p : Grid → H) (first : ∀ x, p (x+u) = p x)
    (second : ∀ x, p (x+v) = p x) (x : Grid) : p x = p 0 := by
  obtain ⟨i,j⟩ := x
  have a := line_const (fun t => p (t,j)) (fun t => by simpa [u] using first (t,j)) i
  exact a.trans (line_const (fun t => p (0,t)) (fun t => by simpa [v] using second (0,t)) j)




theorem primitive (f g : Grid → H)
    (flat : ∀ x, f x + g (x+u) = g x + f (x+v)) :
    ∃ p : Grid → H, p 0 = 0 ∧ (∀ x, p (x+u) = p x + f x) ∧
      (∀ x, p (x+v) = p x + g x) := by
  obtain ⟨a,az,asuc⟩ := line (fun i => f (i,0))
  choose b bz bsuc using fun i => line (fun j => g (i,j))
  let p := fun x : Grid => a x.1 + b x.1 x.2
  have vert (i j) : p (i,j+1) = p (i,j) + g (i,j) := by simp [p,bsuc,add_assoc]
  refine ⟨p,by change a 0 + b 0 0 = 0; rw [az,bz,add_zero],?_,?_⟩
  · rintro ⟨i,j⟩
    let d := fun t => p (i+1,t) - p (i,t) - f (i,t)
    have step (t : ℤ) : d (t+1) = d t := by
      dsimp only [d]
      rw [vert,vert]
      have e : f (i,t) + g (i+1,t) = g (i,t) + f (i,t+1) := by
        simpa [u,v] using flat (i,t)
      linear_combination (norm := abel) e
    have z : d 0 = 0 := by simp [d,p,bz,asuc]
    have t := (line_const d step j).trans z
    have eq := sub_eq_iff_eq_add.mp (sub_eq_zero.mp t)
    simpa [u,add_comm (f (i,j))] using eq
  · rintro ⟨i,j⟩
    simpa [v] using vert i j

#print axioms primitive
end MonsterRoute.Gluing
