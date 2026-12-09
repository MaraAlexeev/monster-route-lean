import MirrorIntegral

/-! Construct an ordinary coset module simultaneously with the
isotropic extension. The input is a projective Jacobi law on one
coset, before either family of fields is normalized. The scalar
calculation is shared with ColumnFactor. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Integral
open VOA VOA.VertexOperatorAlgebra Module
open Fractional.Column (Blocks)
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {G A M : Type} [AddCommGroup G] [Fintype G] [AddCommGroup A] [Module ℂ A]
    [AddCommGroup M] [Module ℂ M] {D : Gluing.Fields G A}

def raw (E : Fractional.Column.Extension D.P) (Y : A →ₗ[ℂ] ℤ → End ℂ M)
    (a b c : G) (u v : A) (x : M) (l k m i : ℤ) :=
  (negOnePow i * cbz l i) •
    (Gluing.scalar (-E.F a b c) • Y u (l+k-i) (Y v (m+i) x) -
      negOnePow l • (Gluing.scalar (-D.P.O a b - E.F b a c) • Y v (l+m-i) (Y u (k+i) x)))

structure CosetFields (C : Gluing.Conformal D) (M : Type) [AddCommGroup M] [Module ℂ M] where
  E : Fractional.Column.Extension D.P
  Q : Blocks G M
  Y : A →ₗ[ℂ] ℤ → End ℂ M
  cut : Trunc Y
  acts : ∀ {a c u x}, D.proj a u = u → Q.In c x → ∀ k, Q.In (a+c) (Y u k x)
  jac : ∀ {a b c u v x}, D.proj a u = u → D.proj b v = v → Q.In c x →
    ∀ l k m, (∑ᶠ i, raw (D := D) E Y a b c u v x l k m i) =
      ∑ᶠ i : ℤ, cbz k i • Y (mode (D.Y u) (l+i) v) (k+m-i) x
  vacuum : ∀ k, Y C.vac k = if k = -1 then 1 else 0
  weight : ℂ → Submodule ℂ M
  internal : DirectSum.IsInternal weight
  finite : ∀ a, FiniteDimensional ℂ (weight a)
  lower : ∃ b : ℝ, ∀ a, weight a ≠ ⊥ → b ≤ a.re
  energy : ∀ a x, x ∈ weight a → Y C.ω 1 x = a • x

namespace CosetFields
variable {C : Gluing.Conformal D} (R : CosetFields C M) (S : D.P.Solution)

def parts (D : Gluing.Fields G A) : Blocks G A :=
  ⟨D.proj,D.total,D.idem,D.off⟩

def norm : A →ₗ[ℂ] ℤ → End ℂ M where
  toFun u k := ∑ a, ∑ c, (R.E.residual S).scale a c • ((R.Y ((parts D).p a u) k).comp (R.Q.p c))
  map_add' := by
    intro u v
    funext k
    simp only [map_add,Pi.add_apply,LinearMap.add_comp,smul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro r u
    funext k
    simp only [map_smul,Pi.smul_apply,LinearMap.smul_comp,Finset.smul_sum,RingHom.id_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem norm_apply (u k x) :
    R.norm S u k x = ∑ a, ∑ c, (R.E.residual S).scale a c • R.Y ((parts D).p a u) k (R.Q.p c x) := by
  simp only [norm,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply]

theorem on_blocks {a c u x} (hu : (parts D).In a u) (hx : R.Q.In c x) (k) :
    R.norm S u k x = (R.E.residual S).scale a c • R.Y u k x := by
  rw [R.norm_apply S,Finset.sum_eq_single a,Finset.sum_eq_single c,hu,hx]
  · intro b _ ne
    have z := R.Q.other b c ne x
    rw [hx] at z
    rw [z,map_zero,smul_zero]
  · simp
  · intro b _ ne
    have z := (parts D).other b a ne u
    rw [hu] at z
    simp [z]
  · simp

theorem neutral {u} (hu : (parts D).In 0 u) (k) : R.norm S u k = R.Y u k := by
  apply LinearMap.ext
  intro x
  apply R.Q.total_of_add x (fun y => R.norm S u k y = R.Y u k y)
    (fun _ _ h t => by rw [map_add,map_add,h,t])
  intro c
  rw [R.on_blocks S hu (R.Q.same c x),(R.E.residual S).scale_zero,one_smul]

theorem truncates : Trunc (R.norm S) := by
  intro u x
  choose K h using fun z : G × G => R.cut ((parts D).p z.1 u) (R.Q.p z.2 x)
  obtain ⟨b,hb⟩ := (Finset.univ.image K).exists_le
  refine ⟨b,fun k hk => ?_⟩
  rw [R.norm_apply S]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_
  have e := h (a,c) k ((hb _ (Finset.mem_image_of_mem K (Finset.mem_univ _))).trans hk)
  exact (congrArg ((R.E.residual S).scale a c • ·) e).trans (smul_zero _)

theorem compose {a b c u v x} (hu : (parts D).In a u) (hv : (parts D).In b v)
    (hx : R.Q.In c x) (k m) :
    R.norm S u k (R.norm S v m x) =
      (R.E.residual S).scale (a+b) c • ((R.E.residual S).inv a b c • R.Y u k (R.Y v m x)) := by
  rw [R.on_blocks S hv hx,map_smul,R.on_blocks S hu (R.acts hv hx m),smul_smul,(R.E.residual S).law,smul_smul]

theorem block_identity {a b c u v x} (hu : (parts D).In a u) (hv : (parts D).In b v)
    (hx : R.Q.In c x) (l k m) :
    identity (C.build S) (R.norm S) u v x l k m := by
  let r := (R.E.residual S).scale (a+b) c * Gluing.scalar (S.c a b)
  unfold identity
  refine Eq.trans ?_ ((congrArg (r • ·) (R.jac hu hv hx l k m)).trans ?_)
  · rw [smul_finsum]
    refine finsum_congr fun i => ?_
    rw [left,raw,R.compose S hu hv hx,R.compose S hv hu hx,add_comm b a,
      R.E.second S a b c,R.E.first S a b c]
    unfold r
    module
  · rw [smul_finsum]
    refine finsum_congr fun i => ?_
    have h : (parts D).In (a+b) (mode (D.Y u) (l+i) v) :=
      D.shifts a b u v hu hv _
    have e : (C.build S).smul u (l+i) v =
        Gluing.scalar (S.c a b) • mode (D.Y u) (l+i) v :=
      D.product S a b u v hu hv (-(l+i)-1)
    rw [right,e,map_smul,Pi.smul_apply,LinearMap.smul_apply,R.on_blocks S h hx]
    unfold r
    module

theorem jacobi (u v x l k m) : identity (C.build S) (R.norm S) u v x l k m := by
  refine (parts D).total_of_add u (fun r => identity (C.build S) (R.norm S) r v x l k m)
    (fun _ _ => add_first (R.truncates S)) (fun a => ?_)
  refine (parts D).total_of_add v (fun s => identity (C.build S) (R.norm S) (D.proj a u) s x l k m)
    (fun _ _ => add_second (R.truncates S)) (fun b => ?_)
  refine R.Q.total_of_add x
    (fun y => identity (C.build S) (R.norm S) (D.proj a u) (D.proj b v) y l k m)
    (fun _ _ => add_last (R.truncates S)) (fun c => ?_)
  exact R.block_identity S (D.idem a u) (D.idem b v) (R.Q.same c x) l k m

def fields : A →ₗ[ℂ] FormalDist (End ℂ M) where
  toFun u k := R.norm S u (-k-1)
  map_add' := by
    intro u v
    apply FormalDist.ext
    intro k
    exact congrFun ((R.norm S).map_add u v) (-k-1)
  map_smul' := by
    intro c u
    apply FormalDist.ext
    intro k
    exact congrFun ((R.norm S).map_smul c u) (-k-1)

theorem mode_fields (u k) : mode (R.fields S u) k = R.norm S u k := by
  change R.norm S u (-(-k-1)-1) = _
  rw [show -(-k-1)-1 = k by ring]

def ordinary : OrdVModule (C.build S) M where
  YM := R.fields S
  vacuum_YM := by
    apply FormalDist.ext
    intro k
    change R.norm S C.vac (-k-1) = _
    rw [R.neutral S C.vac_zero,R.vacuum]
    by_cases e : k = 0
    · subst k;simp
    simp [e,show -k-1 ≠ -1 by omega]
  truncation := by
    intro u x
    simp only [R.mode_fields]
    exact R.truncates S u x
  jacobi := by
    intro u v x l k m
    simp only [R.mode_fields]
    exact R.jacobi S u v x l k m
  weight := R.weight
  isInternal := R.internal
  finrank := R.finite
  boundedBelow := R.lower
  L0_weight := by
    intro a x h
    rw [R.mode_fields]
    change R.norm S C.ω 1 x = _
    rw [R.neutral S C.stress_zero]
    exact R.energy a x h

#print axioms ordinary
end CosetFields
end MonsterRoute.Reflection.Single.Integral
end
