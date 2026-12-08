import ThreeProbes

/-! The trilinear form from a single mixed cube. Work on paired
columns so that each insertion keeps its own slash weight. -/
noncomputable section
namespace MonsterRoute.Three
open Finset
variable {D I : Type} [Fintype D] [DecidableEq D] [Zero D]
    {f g : I → D → ℂ}

def mix (K : D → D → ℂ) (u v w : D → ℂ) :=
  ∑ x, u x * v x * ∑ y, K x y * w y

variable {K : D → D → ℂ}

omit [DecidableEq D] [Zero D] in
theorem mix_span (h : ∀ i j k, mix K (f i) (f j) (f k) = mix K (g i) (g j) (g k))
    (x y z : Columns f g) :
    mix K x.val.1 y.val.1 z.val.1 = mix K x.val.2 y.val.2 z.val.2 := by
  obtain ⟨x,hx⟩ := x
  obtain ⟨y,hy⟩ := y
  obtain ⟨z,hz⟩ := z
  change mix K x.1 y.1 z.1 = mix K x.2 y.2 z.2
  unfold mix at *
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ia ib => simp [add_mul,sum_add_distrib,ia,ib]
  | smul c a _ ia => simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,mul_assoc c,← mul_sum,ia]
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    induction hy using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ia ib => simp [mul_add,add_mul,sum_add_distrib,ia,ib]
    | smul c a _ ia =>
      simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
        mul_left_comm (f i _) c,mul_left_comm (g i _) c,mul_assoc c,← mul_sum,ia]
    | mem b hb =>
      obtain ⟨j,rfl⟩ := hb
      induction hz using Submodule.span_induction with
      | zero => simp
      | add a b _ _ ia ib => simp [mul_add,sum_add_distrib,ia,ib]
      | smul c a _ ia =>
        simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
          mul_left_comm (K _ _),← mul_sum,mul_left_comm (_ * _),ia]
      | mem d hd => obtain ⟨k,rfl⟩ := hd; exact h i j k

omit [Fintype D] [DecidableEq D] in
theorem zero_span (h : ∀ i, f i 0 = g i 0) (x : Columns f g) : x.val.1 0 = x.val.2 0 := by
  obtain ⟨x,hx⟩ := x
  change x.1 0 = x.2 0
  induction hx using Submodule.span_induction with
  | zero => rfl
  | add a b _ _ ia ib => simp [ia,ib]
  | smul c a _ ia => simp [ia]
  | mem a ha => obtain ⟨i,rfl⟩ := ha; exact h i

theorem mix_right (unit : ∀ i, K i 0 = 1)
    (left : ∀ i, ∃ x : Columns f g, x.val.1 = delta i)
    (h : ∀ x y z : Columns f g,
      mix K x.val.1 y.val.1 z.val.1 = mix K x.val.2 y.val.2 z.val.2) :
    ∀ i, ∃ x : Columns f g, x.val.2 = delta i := by
  classical
  choose v hv using left
  let s : (D → ℂ) →ₗ[ℂ] Columns f g :=
    ∑ i, (LinearMap.proj i).smulRight (v i)
  have first (x : D → ℂ) : (s x).val.1 = x := by
    funext j
    simp [s,LinearMap.sum_apply,Prod.fst_sum,Finset.sum_apply,hv,delta]
  let t : (D → ℂ) →ₗ[ℂ] (D → ℂ) :=
    (LinearMap.snd ℂ _ _).comp ((Columns f g).subtype.comp s)
  have inj : Function.Injective t := by
    intro x y eq
    change (s x).val.2 = (s y).val.2 at eq
    funext i
    have e := h (s x) (v i) (v 0)
    rw [eq,← h (s y) (v i) (v 0)] at e
    simpa [mix,first,hv,delta,unit] using e
  intro i
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj (delta i)
  exact ⟨s x,hx⟩

theorem mix_permutation (row : ∀ i, K 0 i = 1) (col0 : ∀ i, K i 0 = 1)
    (detect : ∀ u : D → ℂ, (∀ j, ∑ i, u i * K i j = 0) → ∀ i, u i = 0)
    (left : ∀ i, ∃ x : Columns f g, x.val.1 = delta i)
    (fix : ∀ i, f i 0 = g i 0)
    (forms : ∀ i j k, mix K (f i) (f j) (f k) = mix K (g i) (g j) (g k)) :
    ∃ σ : D ≃ D, (∀ i j, K (σ i) (σ j) = K i j) ∧ ∀ v i, g v (σ i) = f v i := by
  have h := mix_span forms
  have right := mix_right col0 left h
  choose a ha using left
  have disj (i j : D) (ne : i ≠ j) (x : D) :
      (a i).val.2 x * (a j).val.2 x = 0 := by
    apply detect (fun y => (a i).val.2 y * (a j).val.2 y) _ x
    intro k
    obtain ⟨b,hb⟩ := right k
    have e := h (a i) (a j) b
    simpa [mix,ha,hb,delta,Ne.symm ne] using e.symm
  have live (i : D) : ∃ x, (a i).val.2 x ≠ 0 := by
    by_contra! van
    have e := h (a i) (a i) (a 0)
    simp [mix,ha,delta,col0,van] at e
  choose t ht using live
  have inj : Function.Injective t := by
    intro i j eq
    by_contra ne
    have h := disj i j ne (t i)
    exact mul_ne_zero (ht i) (by rw [eq]; exact ht j) h
  let σ := Equiv.ofBijective t ((Fintype.bijective_iff_injective_and_card t).mpr ⟨inj,rfl⟩)
  have nz (i) : (a i).val.2 (σ i) ≠ 0 := ht i
  have off (i x) (ne : x ≠ σ i) : (a i).val.2 x = 0 := by
    obtain ⟨j,rfl⟩ := σ.surjective x
    exact (mul_eq_zero.mp (disj j i (fun e => ne (congrArg σ e)) (σ j))).resolve_left (nz j)
  have origin : (a 0).val.2 0 = 1 := by
    rw [← zero_span fix,ha]
    simp [delta]
  have z : σ 0 = 0 := by
    by_contra e
    exact one_ne_zero (origin.symm.trans (off 0 0 (Ne.symm e)))
  have base : (a 0).val.2 = delta 0 := by
    funext x
    by_cases e : x = 0
    · subst x; simpa [delta] using origin
    · rw [off 0 x (by rwa [z])]
      simp [delta,e]
  have unit (i) : (a i).val.2 (σ i) = 1 := by
    have e := h (a 0) (a 0) (a i)
    have s : (∑ y, (a i).val.2 y) = (a i).val.2 (σ i) :=
      sum_eq_single_of_mem (σ i) (mem_univ _) fun x _ ne => off i x ne
    simpa [mix,ha,base,delta,row,s] using e.symm
  have image (i) : (a i).val.2 = delta (σ i) := by
    funext x
    by_cases e : x = σ i
    · subst x; simpa [delta] using unit i
    · simp [delta,e,off i x e]
  refine ⟨σ,?_,?_⟩
  · intro i j
    have e := h (a i) (a i) (a j)
    simpa [mix,ha,image,delta] using e.symm
  · intro v i
    let b : Columns f g := ⟨(f v,g v),Submodule.subset_span ⟨v,rfl⟩⟩
    have e := h (a i) b (a 0)
    simpa [mix,ha,image,z,col0,delta,b] using e.symm

#print axioms mix_span
#print axioms mix_right
#print axioms mix_permutation
end MonsterRoute.Three
