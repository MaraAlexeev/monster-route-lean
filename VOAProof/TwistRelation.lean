import TwistWeights

/-! Insert two fields into twisted Jacobi with the first index half a
step above the ground-preserving index. Both products vanish at the
bottom. The remaining iterate gives a relation common to all modules. -/
noncomputable section
namespace MonsterRoute.Twist
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 800000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} (T : TwistedModule g 2 M)

def topMode (w : ℂ) (k : ℤ) : A →ₗ[ℂ] End ℂ (T.weight w) where
  toFun u := T.weightBlock (T.YM u k) w
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro x
    change internalProjTo T.isInternal w (T.YM (u+v) k x.val) = _
    simp only [map_add,Pi.add_apply,LinearMap.add_apply]; rfl
  map_smul' := by
    intro c u
    apply LinearMap.ext
    intro x
    change internalProjTo T.isInternal w (T.YM (c • u) k x.val) = _
    simp only [map_smul,Pi.smul_apply,LinearMap.smul_apply,RingHom.id_apply]; rfl

abbrev zeroMode (w : ℂ) (d : ℤ) := topMode T w (2*d-2)

variable {N : Type} [AddCommGroup N] [Module ℂ N]

def Relation (g : Aut V) (Z : ℤ → A →ₗ[ℂ] N) : Prop :=
  ∀ (a b : ℤ) (u v : A), u ∈ V.grading a → v ∈ V.grading b → g u = -u →
  ∀ l : ℤ, l < 0 → ∀ D : ℕ, (∀ i : ℕ, D ≤ i → V.smul u (l+i) v = 0) →
    ∑ i ∈ Finset.range D, cbinom (((2*a-1:ℤ):ℂ)/2) i •
      Z (a+b-l-1-i) (V.smul u (l+i) v) = 0

theorem relation (hg : g^2 = 1) {w} (low : Bottom T w) : Relation g (zeroMode T w) := by
  intro a b u v hu hv odd l hl D cut
  apply LinearMap.ext
  intro x
  let k := 2*a-1
  let m := 2*b-2*l-3
  have h := T.jacobi 1 _ (odd_eigen odd) v x.val l k m (by dsimp [k]; norm_num)
  norm_num only [Nat.cast_ofNat] at h
  rw [finsum_eq_zero_of_forall_eq_zero,finsum_eq_sum_of_support_subset _ (s := Finset.range D)] at h
  · have t := congrArg (internalProjTo T.isInternal w) h.symm
    rw [map_sum,map_zero] at t
    rw [LinearMap.sum_apply,LinearMap.zero_apply,← t]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,LinearMap.smul_apply]
    change _ • internalProjTo T.isInternal w (T.YM _ (2*(a+b-l-1-i)-2) x.val) = _
    rw [show 2*(a+b-l-1-(i:ℤ))-2 = k+m-i*2 by dsimp [k,m]; ring]
  · intro i hi
    by_contra no
    have e := cut i (by simpa using no)
    exact hi (by simp [e])
  · intro i
    by_cases hi : i < 0
    · rw [cbz_apply_neg _ hi,mul_zero,zero_smul]
    · rw [above T hg hv low x.property _ (by dsimp [m]; omega),
        above T hg hu low x.property _ (by dsimp [k]; omega)]
      simp

theorem Relation.prod {P : Type} [AddCommGroup P] [Module ℂ P]
    {Z : ℤ → A →ₗ[ℂ] N} {Y : ℤ → A →ₗ[ℂ] P}
    (h : Relation g Z) (k : Relation g Y) : Relation g (fun d => (Z d).prod (Y d)) := by
  intro a b u v hu hv odd l hl D cut
  apply Prod.ext
  · simp only [Prod.fst_sum,Prod.smul_fst,Prod.fst_zero]
    exact h a b u v hu hv odd l hl D cut
  · simp only [Prod.snd_sum,Prod.smul_snd,Prod.snd_zero]
    exact k a b u v hu hv odd l hl D cut

theorem Relation.reduce {Z : ℤ → A →ₗ[ℂ] N} (h : Relation g Z)
    {a b u v} (hu : u ∈ V.grading a) (hv : v ∈ V.grading b) (odd : g u = -u)
    {l : ℤ} (hl : l < 0) (S : Submodule ℂ N)
    (higher : ∀ i : ℕ, 0 < i → Z (a+b-l-1-i) (V.smul u (l+i) v) ∈ S) :
    Z (a+b-l-1) (V.smul u l v) ∈ S := by
  obtain ⟨K,hK⟩ := V.toPreVertexAlgebra.smul_eventually_zero u v
  have t := h a b u v hu hv odd l hl ((K-l).toNat+1) (fun i hi => hK _ (by omega))
  rw [Finset.sum_range_succ',Nat.cast_zero,add_zero,sub_zero,
    show cbinom (((2*a-1:ℤ):ℂ)/2) 0 = 1 by simp [cbinom],one_smul] at t
  rw [eq_neg_of_add_eq_zero_right t]
  exact S.neg_mem (S.sum_mem (fun i _ => S.smul_mem _ (higher _ (Nat.succ_pos i))))

#print axioms relation
#print axioms Relation.reduce
end MonsterRoute.Twist
