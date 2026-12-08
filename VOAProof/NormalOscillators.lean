import RightOscillators
import VOA.Foundations.Substitution

-- NormalSeries

/-! Normal ordering a current against a lower truncated field.
Negative current modes act after the field. Nonnegative modes act
before it. The two bounds used below are pointwise in both inputs. -/
noncomputable section
namespace MonsterRoute.Oscillators
open VOA Module
set_option maxHeartbeats 1600000
variable {X Y M : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup M] [Module ℂ M]

structure Series (X Y M : Type) [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup M] [Module ℂ M] where
  val : ℤ → X →ₗ[ℂ] Y →ₗ[ℂ] M
  cut : ∀ x y, ∃ k : ℤ, ∀ l ≥ k, val l x y = 0

structure Sides (Y M : Type) [AddCommGroup Y] [Module ℂ Y] [AddCommGroup M] [Module ℂ M] where
  after : Bool → ℤ → End ℂ M
  before : Bool → ℤ → End ℂ Y
  negative : ∀ c r, r < 0 → ∀ y, before c r y = y
  bound : ∀ c y, ∃ b, ∀ r ≥ b, before c r y = 0
  out_comm : ∀ c b r s z, after c r (after b s z) = after b s (after c r z)
  in_comm : ∀ c b r s y, before c r (before b s y) = before b s (before c r y)

namespace Sides
variable (D : Sides Y M) (F : Series X Y M)

theorem range_small (c y) : (Set.range (fun r => D.before c r y)).Finite := by
  obtain ⟨b,h⟩ := D.bound c y
  refine (((Set.finite_Icc (0:ℤ) b).image (fun r => D.before c r y)).insert y |>.insert 0).subset ?_
  rintro _ ⟨r,rfl⟩
  dsimp only
  by_cases a : r < 0
  · rw [D.negative c r a]
    simp
  by_cases t : b ≤ r
  · rw [h r t]
    simp
  exact Or.inr (Or.inr ⟨r,⟨by omega,by omega⟩,rfl⟩)

theorem uniform_cut (x) {S : Set Y} (hs : S.Finite) :
    ∃ k, ∀ y ∈ S, ∀ l ≥ k, F.val l x y = 0 := by
  choose t ht using F.cut x
  obtain ⟨k,h⟩ := (hs.image t).bddAbove
  exact ⟨k,fun y hy l hl => ht y l ((h ⟨y,hy,rfl⟩).trans hl)⟩

def index (i : Letter) (k r : ℤ) := k-r-(i.2+1)
def term (i : Letter) (k : ℤ) (x : X) (y : Y) (r : ℤ) :=
  cbz (-r-1) i.2 • D.after i.1 r (F.val (index i k r) x (D.before i.1 r y))

theorem finite_term (i k x y) : (Function.support (D.term F i k x y)).Finite := by
  obtain ⟨b,hb⟩ := D.bound i.1 y
  obtain ⟨t,ht⟩ := uniform_cut F x (D.range_small i.1 y)
  refine (Set.finite_Icc (k-(i.2+1)-t) b).subset ?_
  intro r ne
  change D.term F i k x y r ≠ 0 at ne
  constructor
  · by_contra bad
    exact ne (by rw [term,ht _ ⟨r,rfl⟩ _ (by unfold index;omega),map_zero,smul_zero])
  by_contra bad
  exact ne (by rw [term,hb _ (by omega),map_zero,map_zero,smul_zero])

def normal (i : Letter) : Series X Y M where
  val k :=
    { toFun := fun x =>
        { toFun := fun y => ∑ᶠ r, D.term F i k x y r
          map_add' := by
            intro u v
            rw [← finsum_add_distrib (D.finite_term F i k x u) (D.finite_term F i k x v)]
            simp only [term,map_add,smul_add]
          map_smul' := by
            intro c y
            rw [RingHom.id_apply,smul_finsum]
            exact finsum_congr fun r => by simp only [term,map_smul];exact smul_comm _ _ _ }
      map_add' := by
        intro u v
        apply LinearMap.ext
        intro y
        change (∑ᶠ r, D.term F i k (u+v) y r) = (∑ᶠ r, D.term F i k u y r) + ∑ᶠ r, D.term F i k v y r
        rw [← finsum_add_distrib (D.finite_term F i k u y) (D.finite_term F i k v y)]
        simp only [term,map_add,LinearMap.add_apply,smul_add]
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro y
        change (∑ᶠ r, D.term F i k (c • x) y r) = c • ∑ᶠ r, D.term F i k x y r
        rw [smul_finsum]
        exact finsum_congr fun r => by simp only [term,map_smul,LinearMap.smul_apply];exact smul_comm _ _ _ }
  cut x y := by
    obtain ⟨b,hb⟩ := D.bound i.1 y
    obtain ⟨t,ht⟩ := uniform_cut F x (D.range_small i.1 y)
    refine ⟨t+b+(i.2+1),fun l hl => finsum_eq_zero_of_forall_eq_zero fun r => ?_⟩
    unfold term
    by_cases a : b ≤ r
    · rw [hb _ a,map_zero,map_zero,smul_zero]
    rw [ht _ ⟨r,rfl⟩ _ (by unfold index;omega),map_zero,smul_zero]

#print axioms normal
end Sides
end MonsterRoute.Oscillators
end

-- NormalCommute

/-! The two normal ordering operations commute. The same finite
rectangle works in either summation order, even without a uniform
truncation bound on the module. -/
noncomputable section
namespace MonsterRoute.Oscillators
open VOA Module
set_option maxHeartbeats 1600000
variable {X Y M : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup M] [Module ℂ M]

namespace Sides
variable (D : Sides Y M) (F : Series X Y M)

def twice (i j : Letter) (k : ℤ) (x : X) (y : Y) (r s : ℤ) :=
  cbz (-r-1) i.2 • D.after i.1 r (D.term F j (index i k r) x (D.before i.1 r y) s)

theorem twice_swap (i j k x y r s) :
    D.twice F i j k x y r s = D.twice F j i k x y s r := by
  simp only [twice,term,map_smul]
  rw [D.out_comm,D.in_comm,smul_comm (cbz (-r-1) i.2) (cbz (-s-1) j.2),
    show index j (index i k r) s = index i (index j k s) r by unfold index;omega]

theorem twice_box (i j k x y) :
    ∃ R : Finset ℤ, ∀ r s, D.twice F i j k x y r s ≠ 0 → r ∈ R := by
  obtain ⟨a,ha⟩ := D.bound i.1 y
  obtain ⟨b,hb⟩ := D.bound j.1 y
  have small := (D.range_small i.1 y).biUnion (fun z _ => D.range_small j.1 z)
  obtain ⟨t,ht⟩ := uniform_cut F x small
  refine ⟨Finset.Icc (k-b-(i.2+1)-(j.2+1)-t) a,fun r s live => Finset.mem_Icc.mpr ?_⟩
  have hr : r < a := by
    by_contra! no
    exact live (by simp [twice,term,ha r no])
  have hs : s < b := by
    by_contra! no
    exact live (by rw [twice_swap];simp [twice,term,hb s no])
  refine ⟨?_,hr.le⟩
  by_contra bad
  have m : D.before j.1 s (D.before i.1 r y) ∈
      ⋃ z ∈ Set.range (fun r => D.before i.1 r y), Set.range (fun s => D.before j.1 s z) :=
    Set.mem_iUnion₂.mpr ⟨_,⟨r,rfl⟩,s,rfl⟩
  apply live
  rw [twice,term,ht _ m _ (by unfold index;omega),map_zero,smul_zero,map_zero,smul_zero]

theorem expand_twice (i j k x y) :
    (D.normal (D.normal F j) i).val k x y = ∑ᶠ r, ∑ᶠ s, D.twice F i j k x y r s := by
  apply finsum_congr
  intro r
  change cbz (-r-1) i.2 • D.after i.1 r
    (∑ᶠ s, D.term F j (index i k r) x (D.before i.1 r y) s) = _
  rw [map_finsum _ (D.finite_term F j _ _ _),smul_finsum]
  rfl

omit [Module ℂ M] in
private theorem rectangle (f : ℤ → ℤ → M) (R S : Finset ℤ)
    (hr : ∀ r s, f r s ≠ 0 → r ∈ R) (hs : ∀ r s, f r s ≠ 0 → s ∈ S) :
    (∑ᶠ r, ∑ᶠ s, f r s) = ∑ r ∈ R, ∑ s ∈ S, f r s := by
  rw [finsum_eq_sum_of_support_subset _ (s := R)]
  · exact Finset.sum_congr rfl fun r _ => finsum_eq_sum_of_support_subset _ (fun s h => hs r s h)
  intro r live
  by_contra out
  exact live (finsum_eq_zero_of_forall_eq_zero fun s => Classical.byContradiction fun h => out (hr r s h))

theorem normal_comm (i j : Letter) (F : Series X Y M) :
    D.normal (D.normal F j) i = D.normal (D.normal F i) j := by
  suffices h : (D.normal (D.normal F j) i).val = (D.normal (D.normal F i) j).val by
    cases e : D.normal (D.normal F j) i
    cases t : D.normal (D.normal F i) j
    rw [e,t] at h
    cases h
    rfl
  funext k
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  obtain ⟨R,hr⟩ := D.twice_box F i j k x y
  obtain ⟨S,hs⟩ := D.twice_box F j i k x y
  rw [expand_twice,expand_twice,rectangle _ R S hr (fun r s h => hs s r (by rwa [twice_swap])),
    rectangle _ S R hs (fun s r h => hr r s (by rwa [twice_swap])),Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => D.twice_swap F i j k x y r s

#print axioms normal_comm
end Sides
end MonsterRoute.Oscillators
end

-- NormalExtend

/-! All first-input oscillator monomials, including sums. -/
noncomputable section
namespace MonsterRoute.Oscillators
open VOA Module
set_option maxHeartbeats 1600000
variable {X Y M : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup M] [Module ℂ M]

namespace Sides
variable (D : Sides Y M) (F : Series X Y M)

def extendModes (k : ℤ) : Space X →ₗ[ℂ] Y →ₗ[ℂ] M :=
  Finsupp.lsum ℂ fun w => (grow (fun i G => D.normal G i) F w).val k

theorem on_single (w x k) :
    D.extendModes F k (Finsupp.single w x) = (grow (fun i G => D.normal G i) F w).val k x :=
  Finsupp.lsum_single ℂ _ _ _

def extend : Series (Space X) Y M where
  val := D.extendModes F
  cut x y := by
    induction x using Finsupp.induction_linear with
    | zero => exact ⟨0,by simp⟩
    | add _ _ h t =>
      obtain ⟨k,h⟩ := h
      obtain ⟨m,t⟩ := t
      exact ⟨max k m,fun l hl => by rw [map_add,LinearMap.add_apply,h l (by omega),t l (by omega),add_zero]⟩
    | single w x =>
      simp only [on_single]
      exact (grow (fun i G => D.normal G i) F w).cut x y

theorem extend_ground (x k) : (D.extend F).val k (ground x) = F.val k x := by
  change D.extendModes F k (Finsupp.single 0 x) = _
  rw [on_single,grow_zero]

theorem extend_create (i : Letter) (x k y) :
    (D.extend F).val k (create i x) y = (D.normal (D.extend F) i).val k x y := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h t => simp only [map_add,LinearMap.add_apply,h,t]
  | single w x =>
    rw [create_word]
    change D.extendModes F k (Finsupp.single (w+step i) x) y = _
    rw [on_single,grow_step _ (D.normal_comm)]
    apply finsum_congr
    intro r
    unfold term
    change _ = cbz (-r-1) i.2 • D.after i.1 r (D.extendModes F (index i k r) (Finsupp.single w x) (D.before i.1 r y))
    rw [on_single]

theorem extend_unique (K : Series (Space X) Y M)
    (base : ∀ x k, K.val k (ground x) = F.val k x)
    (law : ∀ i x k y, K.val k (create i x) y = (D.normal K i).val k x y) :
    K.val = (D.extend F).val := by
  funext k
  apply LinearMap.ext
  intro f
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h t => simp only [map_add,h,t]
  | single w x =>
    revert k
    refine grow_induction (fun v => ∀ k, K.val k (Finsupp.single v x) =
      (D.extend F).val k (Finsupp.single v x)) ?_ ?_ w
    · exact fun l => (base x l).trans (D.extend_ground F x l).symm
    intro v i ih l
    apply LinearMap.ext
    intro y
    rw [← create_word,law,extend_create]
    apply finsum_congr
    intro r
    rw [term,term,ih]

#print axioms extend
#print axioms extend_create
#print axioms extend_unique
end Sides
end MonsterRoute.Oscillators
end
