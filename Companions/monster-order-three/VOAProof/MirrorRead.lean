import MirrorAssembly
import MirrorMatrix

/-! Resolve all three paths through the actual packet projections.
The two parenthesizations use one specified output label. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA Module Channels Crossing
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

private theorem null_branch : Branch (fun _ => 1) (fun _ => 1) 0 0 0 := by
  refine ⟨⟨0,fun _ _ => rfl⟩,⟨0,fun _ _ => rfl⟩,⟨0,fun _ _ => rfl⟩,
    fun z _ _ => ?_,fun z _ _ => ?_,fun _ => 0,fun _ _ => differentiableAt_const _,
    fun z _ => ?_,?_,?_⟩ <;> simp [value]

theorem null : FromFactors 0 0 0 := by
  have e : (0:ℤ → ℂ) = conv 0 0 := by funext i;simp [conv]
  exact ⟨_,_,_,_,_,_,_,_,_,_,null_branch,null_branch,by simp,by simp,e,e,e⟩

variable {n : ℕ} [NeZero n] {V W : ZMod n → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    (D : Packet V A) (R : Packet W M) (F : ListFields V V) (G : ListFields V W)

theorem at_mode (i j l) (e : i+j=l) (u x k) :
    action D R G (D.inc i u) k (R.inc j x) =
      R.inc l ((output G i j l e).atPower (-k-1) u x) :=
  specified D R G i j l e u x _

theorem outer_order (i j k b c : ZMod n) (e : j+k=b) (h : i+b=c)
    (u v x) (f : M →ₗ[ℂ] ℂ) (t m : ℤ) :
    outer (action D R G) 1 (D.inc i u) (D.inc j v) (R.inc k x) f 0 t m =
      f (R.inc c ((output G i b c h).atPower m u
        ((output G j k b e).atPower (-t-m-2) v x))) := by
  rw [outer,at_mode D R G j k b e,at_mode D R G i b c h]
  push_cast
  ring_nf

theorem inner_order (i j k b c : ZMod n) (e : i+k=b) (h : j+b=c)
    (u v x) (f : M →ₗ[ℂ] ℂ) (t m : ℤ) :
    Channels.inner (action D R G) 1 (D.inc i u) (D.inc j v) (R.inc k x) f 0 t m =
      f (R.inc c ((output G j b c h).atPower (-t-m-2) v
        ((output G i k b e).atPower m u x))) := by
  rw [Channels.inner,at_mode D R G i k b e,at_mode D R G j b c h]
  push_cast
  ring_nf

theorem collision_order (i j k b c : ZMod n) (e : i+j=b) (h : b+k=c)
    (u v x) (f : M →ₗ[ℂ] ℂ) (t m : ℤ) :
    iter (action D D F) (action D R G) (D.inc i u) (D.inc j v) (R.inc k x) f t m =
      f (R.inc c ((output G b k c h).atPower (-t-m-2)
        ((output F i j b e).atPower m u v) x)) := by
  rw [iter,at_mode D D F i j b e,at_mode D R G b k c h]
  ring_nf

/-- It suffices to test one projection on the three actual paths. -/
theorem projected (i j k c : ZMod n) (e : i+(j+k)=c) (r : j+(i+k)=c) (l : (i+j)+k=c)
    (u v x) (a b : ℂ) (q : ZMod n) (g : Piece W q →ₗ[ℂ] ℂ) (t : ℤ)
    (h : ∀ z : q=c, ∀ f : Piece W c →ₗ[ℂ] ℂ, (z ▸ g) = f →
      FromFactors
        (fun m => a * f ((output G i (j+k) c e).atPower m u
          ((G j k).atPower (-t-m-2) v x)))
        (fun m => b * f ((output G j (i+k) c r).atPower (-t-m-2) v ((G i k).atPower m u x)))
        (fun m => f ((output G (i+j) k c l).atPower (-t-m-2) ((F i j).atPower m u v) x))) :
    let f := g.comp (R.proj q)
    FromFactors
      (fun m => a * outer (action D R G) 1 (D.inc i u) (D.inc j v) (R.inc k x) f 0 t m)
      (fun m => b * Channels.inner (action D R G) 1 (D.inc i u) (D.inc j v) (R.inc k x) f 0 t m)
      (iter (action D D F) (action D R G) (D.inc i u) (D.inc j v) (R.inc k x) f t) := by
  dsimp only
  rw [funext (collision_order D R F G i j k _ c rfl l u v x (g.comp (R.proj q)) t)]
  simp only [outer_order D R G i j k _ c rfl e,inner_order D R G i j k _ c rfl r,
    LinearMap.comp_apply]
  by_cases z : q=c
  · subst q
    simp only [R.same]
    exact h rfl g rfl
  simp only [R.other q c z,map_zero,mul_zero]
  exact null

#print axioms projected
end MonsterRoute.Reflection.Single.Series
end
