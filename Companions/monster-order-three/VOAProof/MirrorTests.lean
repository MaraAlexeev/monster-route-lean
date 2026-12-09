import MirrorCrossing

/-! The analytic tests need only be made on spanning triples.
No uniform pole bound over the spanning vectors is required. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Crossing
open VOA Module Channels
set_option maxHeartbeats 950000
abbrev TripleSeries := (ℤ → ℂ) × (ℤ → ℂ) × (ℤ → ℂ)

def good : Submodule ℂ TripleSeries where
  carrier := {s | Matches 0 s.1 s.2.1 s.2.2}
  zero_mem' := by
    refine ⟨fun z _ _ => ?_,fun z _ _ => ?_,fun _ => 0,fun _ _ => differentiableAt_const _,
      fun z _ => ?_,?_,?_⟩ <;> simp [value]
  add_mem' := by
    rintro a b ⟨t,d,F,hf,o,l,r⟩ ⟨s,e,G,hg,p,m,n⟩
    have add (u v : ℤ → ℂ) {x : ℂ} (a : Summable (fun i => u i * x^i))
        (b : Summable (fun i => v i * x^i)) :
        HasSum (fun i => (u+v) i * x^i) (value u x + value v x) := by
      simpa only [Pi.add_apply,add_mul,value] using a.hasSum.add b.hasSum
    refine ⟨fun z nz h => (add _ _ (t z nz h) (s z nz h)).summable,
      fun z nz h => (add _ _ (d z nz h) (e z nz h)).summable,
      fun z => F z + G z,fun z h => (hf z h).add (hg z h),?_,?_,?_⟩
    · intro z h
      change HasSum (fun k => (a.1+b.1) k * z^k) (F z+G z)
      simpa only [Pi.add_apply,add_mul] using (o z h).add (p z h)
    · intro x u v
      have nz : (x:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast u.ne')
      have sm : ‖(x:ℂ)-1‖ < 1 := by
        rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
        exact abs_lt.mpr ⟨by linarith,by linarith⟩
      change F x + G x = _ * value (a.2.2+b.2.2) _
      rw [l x u v,m x u v,← mul_add]
      exact congrArg (_ * ·) (add _ _ (d _ nz sm) (e _ nz sm)).tsum_eq.symm
    · intro x u v
      have pos : 0 < x := by linarith
      have nz : (x:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast v.ne)
      have sm : ‖(x:ℂ)-1‖ < 1 := by
        rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
        exact abs_lt.mpr ⟨by linarith,by linarith⟩
      have z : (x:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
      have h : ‖(x:ℂ)‖ < 1 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
      refine (add _ _ (t _ z h) (s _ z h)).tsum_eq.trans ?_
      rw [r x u v,n x u v,← mul_add]
      exact congrArg (_ * ·) (add _ _ (d _ nz sm) (e _ nz sm)).tsum_eq.symm
  smul_mem' := by
    rintro c a ⟨t,d,F,hf,o,l,r⟩
    have scale (s : ℤ → ℂ) (x : ℂ) : value (c • s) x = c * value s x := by
      simp [value,mul_assoc,tsum_mul_left]
    refine ⟨fun z nz h => ?_,fun z nz h => ?_,fun z => c * F z,
      fun z h => (hf z h).const_mul c,?_,?_,?_⟩
    · change Summable (fun i => (c • a.2.1) i * z^i)
      simpa only [Pi.smul_apply,smul_eq_mul,mul_assoc] using (t z nz h).mul_left c
    · change Summable (fun i => (c • a.2.2) i * z^i)
      simpa only [Pi.smul_apply,smul_eq_mul,mul_assoc] using (d z nz h).mul_left c
    · intro z h
      change HasSum (fun i => (c • a.1) i * z^i) (c * F z)
      simpa only [Pi.smul_apply,smul_eq_mul,mul_assoc] using (o z h).mul_left c
    · intro x u v
      change c * F x = _ * value (c • a.2.2) _
      rw [l x u v,scale,mul_left_comm]
    · intro x u v
      change value (c • a.2.1) _ = _ * value (c • a.2.2) _
      rw [scale,scale,r x u v,mul_left_comm]

variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    (Z : A →ₗ[ℂ] ℤ → End ℂ A) (Y : A →ₗ[ℂ] ℤ → End ℂ M)
    (a b : ℂ)

def tests (f : M →ₗ[ℂ] ℂ) (t : ℤ) : A →ₗ[ℂ] A →ₗ[ℂ] M →ₗ[ℂ] TripleSeries where
  toFun u := LinearMap.mk₂ ℂ (fun v x =>
    ((fun i => a * outer Y 1 u v x f 0 t i),
     (fun i => b * Channels.inner Y 1 u v x f 0 t i),iter Z Y u v x f t))
    (by intros;ext <;> simp [outer,Channels.inner,iter,mul_add])
    (by intros;ext <;> simp [outer,Channels.inner,iter,mul_left_comm])
    (by intros;ext <;> simp [outer,Channels.inner,iter,mul_add])
    (by intros;ext <;> simp [outer,Channels.inner,iter,mul_left_comm])
  map_add' := by intros;ext <;> simp [outer,Channels.inner,iter,mul_add]
  map_smul' := by intros;ext <;> simp [outer,Channels.inner,iter,mul_left_comm]

private theorem span {S : Set A} (f : A →ₗ[ℂ] TripleSeries)
    (h : ∀ u ∈ S, f u ∈ good) {u} (m : u ∈ Submodule.span ℂ S) : f u ∈ good := by
  have e : Submodule.span ℂ S ≤ good.comap f := Submodule.span_le.mpr fun _ n => h _ n
  exact e m

theorem of_span {I J : Set A} {K : Set M} {L : Set (M →ₗ[ℂ] ℂ)} (sep : Separates L)
    (h : ∀ u ∈ I, ∀ v ∈ J, ∀ x ∈ K, ∀ f ∈ L, ∀ t, Matches 0
      (fun i => a * outer Y 1 u v x f 0 t i)
      (fun i => b * Channels.inner Y 1 u v x f 0 t i) (iter Z Y u v x f t))
    {u v x} (hu : u ∈ Submodule.span ℂ I) (hv : v ∈ Submodule.span ℂ J)
    (hx : x ∈ Submodule.span ℂ K) : Duality Z Y u v x a b := by
  refine ⟨L,sep,fun f hf t => ?_⟩
  let T := tests Z Y a b f t
  refine span (T u v) (fun y hy => ?_) hx
  refine span ((T u).flip y) (fun w hw => ?_) hv
  exact span ((T.flip w).flip y) (fun z hz => h z hz w hw y hy f hf t) hu

#print axioms of_span
end MonsterRoute.Reflection.Single.Crossing
end
