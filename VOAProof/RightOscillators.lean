import OscillatorDegree

-- WordAction

/-! A family of commuting operations acts on oscillator monomials.
We construct the action by deleting one letter and prove the recursion
for every choice of the last letter. -/
noncomputable section
namespace MonsterRoute.Oscillators

theorem word_split (w : Word) (h : w ≠ 0) : ∃ i u, w = u + step i := by
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! no
    exact h (Finsupp.ext no)
  exact ⟨i,_,(tsub_add_cancel_of_le (step_le i hi)).symm⟩

theorem smaller (u : Word) (i : Letter) : degree u < degree (u + step i) := by
  rw [degree_add,degree_step]
  omega

theorem diamond {u v : Word} {i j : Letter} (eq : u + step i = v + step j) (ne : i ≠ j) :
    ∃ w, u = w + step j ∧ v = w + step i := by
  have h := DFunLike.congr_fun eq j
  simp only [Finsupp.add_apply,step,Finsupp.single_eq_of_ne' ne,Finsupp.single_eq_same] at h
  have a := (tsub_add_cancel_of_le (step_le j (show u j ≠ 0 by omega))).symm
  refine ⟨_,a,?_⟩
  exact add_right_cancel (eq.symm.trans ((congrArg (fun t => t + step i) a).trans (add_right_comm _ _ _)))

variable {X : Type*} (L : Letter → X → X)

def grow (x : X) (w : Word) : X :=
  if h : w = 0 then x else
    let i := (word_split w h).choose
    let u := (word_split w h).choose_spec.choose
    have _eq : w = u + step i := (word_split w h).choose_spec.choose_spec
    L i (grow x u)
termination_by degree w
decreasing_by exact lt_of_lt_of_eq (smaller _ _) (congrArg degree _eq.symm)

@[simp] theorem grow_zero (x : X) : grow L x 0 = x := by rw [grow,dite_eq_left rfl]

theorem grow_step (comm : ∀ i j x, L i (L j x) = L j (L i x)) (x : X) (w : Word) (i : Letter) :
    grow L x (w + step i) = L i (grow L x w) := by
  induction h : degree w using Nat.strong_induction_on generalizing w i with
  | h k ih =>
    have ne : w + step i ≠ 0 := fun z => by
      have a := smaller w i
      rw [z,degree_zero] at a
      omega
    rw [grow,dite_eq_right ne]
    let j := (word_split (w+step i) ne).choose
    let v := (word_split (w+step i) ne).choose_spec.choose
    have eq : w + step i = v + step j := (word_split (w+step i) ne).choose_spec.choose_spec
    change L j (grow L x v) = _
    suffices ∀ t v, w + step i = v + step t → L t (grow L x v) = L i (grow L x w) from this j v eq
    intro t u hu
    by_cases e : i = t
    · subst t
      rw [add_right_cancel hu]
    obtain ⟨z,a,b⟩ := diamond hu e
    have lt : degree z < k := by rw [← h,a];exact smaller _ _
    rw [a,b,ih _ lt z i rfl,ih _ lt z t rfl,comm]

theorem grow_induction (P : Word → Prop) (base : P 0)
    (more : ∀ w i, P w → P (w+step i)) (w : Word) : P w := by
  by_cases h : w = 0
  · exact h ▸ base
  obtain ⟨i,u,eq⟩ := word_split w h
  rw [eq]
  exact more u i (grow_induction P base more u)
termination_by degree w
decreasing_by rw [eq];exact smaller _ _

#print axioms grow_step
#print axioms grow_induction
end MonsterRoute.Oscillators
end

-- ThroughWord

/-! Move a creation operator on the second input through a charged
field. The correction shifts the mode by the frequency and multiplies
by the first charge. The recursion is independent of oscillator order. -/
noncomputable section
namespace MonsterRoute.Oscillators
open Module
set_option maxHeartbeats 1200000
variable {X Y M : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup M] [Module ℂ M] (U : Letter → End ℂ M) (a : Bool → ℂ)

def move (i : Letter) (f : ℤ → M) (k : ℤ) :=
  U i (f k) - a i.1 • f (k-(i.2+1))

theorem move_comm (comm : ∀ i j x, U i (U j x) = U j (U i x)) (i j) (f : ℤ → M) :
    move U a i (move U a j f) = move U a j (move U a i f) := by
  funext k
  simp only [move,map_sub,map_smul,smul_sub]
  rw [comm i j,sub_right_comm k ((i.2:ℤ)+1) ((j.2:ℤ)+1),smul_comm (a i.1) (a j.1)]
  abel

def pass (i : Letter) (J : ℤ → X →ₗ[ℂ] Y →ₗ[ℂ] M) (k : ℤ) : X →ₗ[ℂ] Y →ₗ[ℂ] M :=
  ((LinearMap.llcomp ℂ Y M M (U i)).comp (J k)) - a i.1 • J (k-(i.2+1))

theorem pass_apply (i : Letter) (J : ℤ → X →ₗ[ℂ] Y →ₗ[ℂ] M) (k x y) :
    pass U a i J k x y = move U a i (fun l => J l x y) k := rfl

theorem pass_comm (comm : ∀ i j x, U i (U j x) = U j (U i x)) (i j)
    (J : ℤ → X →ₗ[ℂ] Y →ₗ[ℂ] M) :
    pass U a i (pass U a j J) = pass U a j (pass U a i J) := by
  funext k
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  exact congrFun (move_comm U a comm i j (fun l => J l x y)) k

variable (J : ℤ → X →ₗ[ℂ] Y →ₗ[ℂ] M)

def rightModes (k : ℤ) : X →ₗ[ℂ] Space Y →ₗ[ℂ] M :=
  (Finsupp.lsum ℂ (fun w => (grow (pass U a) J w k).flip)).flip

theorem right_single (k x w y) :
    rightModes U a J k x (Finsupp.single w y) = grow (pass U a) J w k x y :=
  LinearMap.congr_fun (Finsupp.lsum_single ℂ (fun v => (grow (pass U a) J v k).flip) w y) x

theorem right_ground (k x y) : rightModes U a J k x (ground y) = J k x y := by
  change rightModes U a J k x (Finsupp.single 0 y) = _
  rw [right_single,grow_zero]

theorem right_create (comm : ∀ i j x, U i (U j x) = U j (U i x)) (i k x y) :
    rightModes U a J k x (create i y) =
      U i (rightModes U a J k x y) - a i.1 • rightModes U a J (k-(i.2+1)) x y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h t => simp only [map_add,h,t,smul_add];abel
  | single w y =>
    rw [create_word,right_single,grow_step _ (pass_comm U a comm),right_single,right_single]
    rfl

theorem right_unique (comm : ∀ i j x, U i (U j x) = U j (U i x))
    (K : ℤ → X →ₗ[ℂ] Space Y →ₗ[ℂ] M) (base : ∀ k x y, K k x (ground y) = J k x y)
    (stepLaw : ∀ i k x y, K k x (create i y) = U i (K k x y) - a i.1 • K (k-(i.2+1)) x y) :
    K = rightModes U a J := by
  funext k
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h t => simp only [map_add,h,t]
  | single w y =>
    revert k
    refine grow_induction (fun v => ∀ k, K k x (Finsupp.single v y) =
      rightModes U a J k x (Finsupp.single v y)) ?_ ?_ w
    · exact fun l => (base l x y).trans (right_ground U a J l x y).symm
    intro v i ih l
    rw [← create_word,stepLaw,right_create U a J comm,ih,ih]

#print axioms right_ground
#print axioms right_create
#print axioms right_unique
end MonsterRoute.Oscillators
end

-- RightBounds

/-! The recursion for second-input oscillators preserves truncation.
For a homogeneous monomial it contributes precisely its energy. -/
noncomputable section
namespace MonsterRoute.Oscillators
open Module
variable {X Y M : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup M] [Module ℂ M] (U : Letter → End ℂ M) (a : Bool → ℂ)
    (J : ℤ → X →ₗ[ℂ] Y →ₗ[ℂ] M)
    (comm : ∀ i j x, U i (U j x) = U j (U i x))
include comm

theorem right_cut (cut : ∀ x y, ∃ k : ℤ, ∀ l ≥ k, J l x y = 0) (x y) :
    ∃ k : ℤ, ∀ l ≥ k, rightModes U a J l x y = 0 := by
  induction y using Finsupp.induction_linear with
  | zero => exact ⟨0,by simp⟩
  | add _ _ h t =>
    obtain ⟨k,h⟩ := h
    obtain ⟨m,t⟩ := t
    exact ⟨max k m,fun l hl => by rw [map_add,h l (by omega),t l (by omega),add_zero]⟩
  | single w y =>
    refine grow_induction (fun v => ∃ k : ℤ, ∀ l ≥ k,
      rightModes U a J l x (Finsupp.single v y) = 0) ?_ ?_ w
    · obtain ⟨k,h⟩ := cut x y
      exact ⟨k,fun l hl => (right_ground U a J l x y).trans (h l hl)⟩
    rintro v i ⟨k,h⟩
    refine ⟨k+(i.2+1),fun l hl => ?_⟩
    rw [← create_word,right_create U a J comm,h _ (by omega),h _ (by omega),map_zero,smul_zero,sub_zero]

theorem right_grade (G : ℤ → Submodule ℂ M)
    (raises : ∀ i k z, z ∈ G k → U i z ∈ G (k+(i.2+1)))
    (x y b) (h : ∀ k, J k x y ∈ G (b-k-1)) (w : Word) (k : ℤ) :
    rightModes U a J k x (Finsupp.single w y) ∈ G (b+degree w-k-1) := by
  revert k
  refine grow_induction (fun v => ∀ k, rightModes U a J k x (Finsupp.single v y) ∈
    G (b+degree v-k-1)) ?_ ?_ w
  · intro k
    simpa only [degree_zero,Nat.cast_zero,add_zero,right_single,grow_zero] using h k
  intro v i ih k
  rw [← create_word,right_create U a J comm,degree_add,degree_step]
  push_cast
  refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ ?_)
  · have t := raises i _ _ (ih k)
    rw [show b + (degree v : ℤ) - k - 1 + (i.2 + 1) = b + (degree v + ((i.2:ℤ)+1)) - k - 1 by omega] at t
    exact t
  have t := ih (k-(i.2+1))
  rw [show b + (degree v : ℤ) - (k-(i.2+1)) - 1 = b + (degree v + ((i.2:ℤ)+1)) - k - 1 by omega] at t
  exact t

/-- A last nonzero mode remains detectable. If the charge is nonzero
the displaced mode is strictly later than the creation term. -/
theorem right_live (inj : ∀ i, Function.Injective (U i)) (x y)
    (lead : ∃ k, J k x y ≠ 0 ∧ ∀ l, k < l → J l x y = 0) (w : Word) :
    ∃ k, rightModes U a J k x (Finsupp.single w y) ≠ 0 ∧
      ∀ l, k < l → rightModes U a J l x (Finsupp.single w y) = 0 := by
  refine grow_induction (fun v => ∃ k, rightModes U a J k x (Finsupp.single v y) ≠ 0 ∧
    ∀ l, k < l → rightModes U a J l x (Finsupp.single v y) = 0) ?_ ?_ w
  · simpa only [right_single,grow_zero] using lead
  rintro v i ⟨k,h,top⟩
  simp only [← create_word,right_create U a J comm]
  by_cases z : a i.1 = 0
  · simp only [z,zero_smul,sub_zero]
    exact ⟨k,fun e => h (inj i (e.trans (map_zero _).symm)),fun l hl => by rw [top l hl,map_zero]⟩
  refine ⟨k+(i.2+1),?_,fun l hl => ?_⟩
  · rw [top _ (by omega),map_zero,add_sub_cancel_right,zero_sub]
    exact neg_ne_zero.mpr (smul_ne_zero z h)
  rw [top _ (by omega),top _ (by omega),map_zero,smul_zero,sub_zero]

#print axioms right_cut
#print axioms right_grade
#print axioms right_live
end MonsterRoute.Oscillators
end
