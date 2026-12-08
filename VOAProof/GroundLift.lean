import JointSimple
import TwistRelation

/-! A linear rule transferring ground operators suffices to identify
the whole simple twist. Record the action on a basis of the first
ground space alongside the action on one vector of the second. -/
noncomputable section
namespace MonsterRoute.Twist
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 800000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} (T : TwistedModule g 2 M)
variable {N I : Type} [AddCommGroup N] [Module ℂ N] [Fintype I]
    (S : TwistedModule g 2 N)
local notation "P" => (I → M) × N

omit [Fintype I] in
theorem cannot_separate {v w : ℂ} (b : Basis I ℂ (T.weight v)) (y : S.weight w) (ne : y ≠ 0)
    (F : End ℂ (T.weight v) →ₗ[ℂ] End ℂ (S.weight w))
    (transfer : ∀ u k, F (topMode T v k u) = topMode S w k u) :
    ((0,y.val) : P) ∉ cyclic T S ((fun i => (b i).val),y.val) := by
  classical
  let read : (I → M) →ₗ[ℂ] End ℂ (T.weight v) := {
    toFun := fun f => b.constr ℂ (fun i => internalProjTo T.isInternal v (f i))
    map_add' := by
      intro a c
      apply b.ext
      intro i
      simp
    map_smul' := by
      intro c a
      apply b.ext
      intro i
      simp }
  let x : P := (fun i => (b i).val,y.val)
  have eq (u k) : read (op T S u k x).1 = topMode T v k u := by
    apply b.ext
    intro i
    change b.constr ℂ _ (b i) = _
    rw [Basis.constr_basis]
    rfl
  have all (p : P) (hp : p ∈ cyclic T S x) :
      F (read p.1) y = internalProjTo S.isInternal w p.2 := by
    unfold cyclic at hp
    induction hp using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨u,k,rfl⟩ := ht
      rw [eq,transfer]
      rfl
    | zero => simp
    | add _ _ _ _ a c => simp only [Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply,a,c]
    | smul _ _ _ a => simp only [Prod.smul_fst,Prod.smul_snd,map_smul,LinearMap.smul_apply,a]
  intro h
  have t := all _ h
  change F (read 0) y = internalProjTo S.isInternal w y.val at t
  rw [map_zero,map_zero,LinearMap.zero_apply,internalProjTo_coe] at t
  exact ne t.symm

theorem lift_ground (hg : g^2 = 1) (ht : SimpleTw T) (hs : SimpleTw S)
    {v w : ℂ} (occupied : S.weight w ≠ ⊥)
    (F : End ℂ (T.weight v) →ₗ[ℂ] End ℂ (S.weight w))
    (transfer : ∀ u k, F (topMode T v k u) = topMode S w k u) :
    ∃ f : M ≃ₗ[ℂ] N, ∀ u k x, f (T.YM u k x) = S.YM u k (f x) := by
  classical
  let := T.finrank v
  let b := finBasis ℂ (T.weight v)
  obtain ⟨y,hy,ny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot occupied
  let t : S.weight w := ⟨y,hy⟩
  let x := ((fun i => (b i).val),y)
  exact inseparable T S ht hs (cyclic T S x) (fun u k _ => stable_span T S hg x u k)
    x (seed T S x) ny (cannot_separate T S b t (fun h => ny (congrArg Subtype.val h)) F transfer)

theorem weight_map (f : M ≃ₗ[ℂ] N) (h : ∀ u k x, f (T.YM u k x) = S.YM u k (f x))
    (w : ℂ) : (T.weight w).map f.toLinearMap = S.weight w := by
  have eq (x) : x ∈ T.weight w ↔ f x ∈ S.weight w := by
    rw [weight_iff,weight_iff,← h,← map_smul,f.injective.eq_iff]
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact (eq x).mp hx
  · intro y hy
    obtain ⟨x,rfl⟩ := f.surjective y
    exact ⟨x,(eq x).mpr hy,rfl⟩

#print axioms lift_ground
end MonsterRoute.Twist
