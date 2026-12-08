import HalfJacobi

/-! Normalize projective half-integer fields on one free orbit of
charges. The product on the acting algebra is already fixed. The
associator here is a cocycle on the translation action, so its
normalization uses only a choice of origin on the orbit. -/
noncomputable section
namespace MonsterRoute.Fractional.Column
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M G : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup G] [Fintype G] {V : VertexOperatorAlgebra A} {g : Aut V}

structure Blocks (G A : Type) [AddCommGroup G] [Fintype G] [AddCommGroup A] [Module ℂ A] where
  p : G → End ℂ A
  total : ∀ x, ∑ i, p i x = x
  same : ∀ i x, p i (p i x) = p i x
  other : ∀ i j, i ≠ j → ∀ x, p i (p j x) = 0

def Blocks.In (P : Blocks G A) (i : G) (x : A) := P.p i x = x

theorem Blocks.total_of_add (P : Blocks G A) (x : A) (C : A → Prop)
    (add : ∀ x y, C x → C y → C (x+y)) (h : ∀ i, C (P.p i x)) : C x := by
  rw [← P.total x]
  exact Finset.sum_induction_nonempty _ _ add Finset.univ_nonempty (fun i _ => h i)

structure Factor (G : Type) [AddCommGroup G] where
  f : G → G → G → ℂˣ
  zero : ∀ j k, f 0 j k = 1
  assoc : ∀ i j k l, f j k l * f i (j+k) l = f i j (k+l) * f (i+j) k l

def Factor.inv (F : Factor G) (i j k : G) : ℂ := ↑((F.f i j k)⁻¹)
def Factor.scale (F : Factor G) (i k) := F.inv i k 0

omit [Fintype G] in
theorem Factor.scale_zero (F : Factor G) (k) : F.scale 0 k = 1 := by
  simp [scale,inv,F.zero]

omit [Fintype G] in
theorem Factor.nonzero (F : Factor G) (i k) : F.scale i k ≠ 0 :=
  Units.ne_zero _

omit [Fintype G] in
theorem Factor.law (F : Factor G) (i j k) :
    F.scale j k * F.scale i (j+k) = F.scale (i+j) k * F.inv i j k := by
  have e := F.assoc i j k 0
  rw [add_zero] at e
  change (↑((F.f j k 0)⁻¹) : ℂ) * ↑((F.f i (j+k) 0)⁻¹) =
    (↑((F.f (i+j) k 0)⁻¹) : ℂ) * ↑((F.f i j k)⁻¹)
  rw [← Units.val_mul,← Units.val_mul,← mul_inv,← mul_inv, e, mul_comm]

def before (F : Factor G) (Y : A →ₗ[ℂ] ℤ → End ℂ M) (a b c : G)
    (u v : A) (x : M) (l k m i : ℤ) :=
  (negOnePow i * cbz l i) •
    (F.inv a b c • Y u (l*2+k-i*2) (Y v (m+i*2) x) -
      negOnePow l • (F.inv b a c • Y v (l*2+m-i*2) (Y u (k+i*2) x)))

/-- The fractional Jacobi law is tested separately on homogeneous
triples. The two orders of composition carry their respective
associators. Only the acting line and its action on one column occur. -/
structure Fields (G : Type) [AddCommGroup G] [Fintype G] (g : Aut V)
    (M : Type) [AddCommGroup M] [Module ℂ M] where
  P : Blocks G A
  Q : Blocks G M
  F : Factor G
  Y : A →ₗ[ℂ] ℤ → End ℂ M
  cut : Trunc Y
  aligned : ∀ i j u, u ∈ g.twistedEigenspace 2 j → P.p i u ∈ g.twistedEigenspace 2 j
  support : ∀ j u, u ∈ g.twistedEigenspace 2 j → ∀ k : ℤ, (k+j)%2 ≠ 0 → Y u k = 0
  products : ∀ {a b u v}, P.In a u → P.In b v → ∀ l, P.In (a+b) (V.smul u l v)
  acts : ∀ {a c u x}, P.In a u → Q.In c x → ∀ l, Q.In (a+c) (Y u l x)
  jac : ∀ {a b c u v x}, P.In a u → P.In b v → Q.In c x →
    ∀ j, u ∈ g.twistedEigenspace 2 j → ∀ l k m : ℤ, (k+j)%2 = 0 →
    (∑ᶠ i, before F Y a b c u v x l k m i) = ∑ᶠ i, right V Y u v x l k m i

namespace Fields
variable (D : Fields G g M)

def norm : A →ₗ[ℂ] ℤ → End ℂ M where
  toFun u k := ∑ a, ∑ c, D.F.scale a c • ((D.Y (D.P.p a u) k).comp (D.Q.p c))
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
    D.norm u k x = ∑ a, ∑ c, D.F.scale a c • D.Y (D.P.p a u) k (D.Q.p c x) := by
  simp only [norm,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply]

theorem on_blocks {a c u x} (hu : D.P.In a u) (hx : D.Q.In c x) (k) :
    D.norm u k x = D.F.scale a c • D.Y u k x := by
  rw [D.norm_apply,Finset.sum_eq_single a,Finset.sum_eq_single c,hu,hx]
  · intro b _ ne
    have z := D.Q.other b c ne x
    rw [hx] at z
    rw [z,map_zero,smul_zero]
  · simp
  · intro b _ ne
    have z := D.P.other b a ne u
    rw [hu] at z
    simp [z]
  · simp

theorem neutral {u} (hu : D.P.In 0 u) (k) : D.norm u k = D.Y u k := by
  apply LinearMap.ext
  intro x
  apply D.Q.total_of_add x (fun y => D.norm u k y = D.Y u k y)
    (fun _ _ h t => by rw [map_add,map_add,h,t])
  intro c
  rw [D.on_blocks hu (D.Q.same c x),D.F.scale_zero,one_smul]

theorem truncates : Trunc D.norm := by
  intro u x
  choose K h using fun z : G × G => D.cut (D.P.p z.1 u) (D.Q.p z.2 x)
  obtain ⟨b,hb⟩ := (Finset.univ.image K).exists_le
  refine ⟨b,fun k hk => ?_⟩
  rw [D.norm_apply]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_
  have e := h (a,c) k ((hb _ (Finset.mem_image_of_mem K (Finset.mem_univ _))).trans hk)
  exact (congrArg (D.F.scale a c • ·) e).trans (smul_zero _)

theorem supported (j u) (hu : u ∈ g.twistedEigenspace 2 j) (k : ℤ) (hk : (k+j)%2 ≠ 0) :
    D.norm u k = 0 := by
  apply LinearMap.ext
  intro x
  rw [D.norm_apply,LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun _ _ => by
    rw [D.support _ _ (D.aligned a _ _ hu) _ hk,LinearMap.zero_apply,smul_zero]

theorem compose {a b c u v x} (hu : D.P.In a u) (hv : D.P.In b v)
    (hx : D.Q.In c x) (k m) :
    D.norm u k (D.norm v m x) =
      D.F.scale (a+b) c • (D.F.inv a b c • D.Y u k (D.Y v m x)) := by
  rw [D.on_blocks hv hx,map_smul,D.on_blocks hu (D.acts hv hx m),smul_smul,D.F.law,smul_smul]

theorem block_identity {a b c u v x} (hu : D.P.In a u) (hv : D.P.In b v)
    (hx : D.Q.In c x) (j) (ph : u ∈ g.twistedEigenspace 2 j)
    (l k m : ℤ) (hk : (k+j)%2 = 0) : identity V D.norm u v x l k m := by
  unfold identity
  refine Eq.trans ?_ ((congrArg (D.F.scale (a+b) c • ·) (D.jac hu hv hx j ph l k m hk)).trans ?_)
  · rw [smul_finsum]
    refine finsum_congr fun i => ?_
    rw [left,before,D.compose hu hv hx,D.compose hv hu hx,add_comm b a]
    module
  · rw [smul_finsum]
    refine finsum_congr fun i => ?_
    rw [right,right,D.on_blocks (D.products hu hv _) hx]
    exact smul_comm _ _ _

theorem norm_identity (j u) (hu : u ∈ g.twistedEigenspace 2 j) (v x) (l k m : ℤ)
    (hk : (k+j)%2 = 0) : identity V D.norm u v x l k m := by
  refine D.P.total_of_add u (fun r => identity V D.norm r v x l k m)
    (fun _ _ => add_first D.truncates) (fun a => ?_)
  refine D.P.total_of_add v (fun s => identity V D.norm (D.P.p a u) s x l k m)
    (fun _ _ => add_second D.truncates) (fun b => ?_)
  refine D.Q.total_of_add x (fun y => identity V D.norm (D.P.p a u) (D.P.p b v) y l k m)
    (fun _ _ => add_last D.truncates) (fun c => ?_)
  exact D.block_identity (D.P.same a u) (D.P.same b v) (D.Q.same c x) j (D.aligned _ _ _ hu) l k m hk

#print axioms norm_identity
end Fields
end MonsterRoute.Fractional.Column
