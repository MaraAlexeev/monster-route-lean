import OneIntertwiner
import Classes

/-! Only the integral part of a single generator twist enters the
comparison. Its placement in the reference theory need only be nonzero
and respect the action of the fixed algebra. -/
noncomputable section
namespace MonsterRoute.Products
open VOA VOA.VertexOperatorAlgebra
set_option maxHeartbeats 850000
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (V : VertexOperatorAlgebra A) (W : VertexOperatorAlgebra B)
local notation "P" => A × B
local notation "Space" => Submodule ℂ (A × B)

local notation "m" => act V W
local infixl:70 " ⊙ " => join V W
variable {V W} {g : Aut V} {z : Aut W} {n : ℕ} {a b : ℂ}
  {U X Y : Submodule ℂ (A × B)}
variable {C : Type} [AddCommGroup C] [Module ℂ C] {R : VertexOperatorAlgebra C}

variable {M : Type} [AddCommGroup M] [Module ℂ M]
  {S : Submodule ℂ M} {op : C → ℤ → M → M}

/-- The projection of an actual extension onto its generating sector. -/
structure Presentation (R : VertexOperatorAlgebra C) (op : C → ℤ → M → M)
    (S : Submodule ℂ M) (n : ℕ) (g : Aut V) (a : ℂ) where
  hn : 1 < n
  period : g^n = 1
  primitive : IsPrimitiveRoot a n
  base : FixedCopy R g
  p : A →ₗ[ℂ] M
  intertwine : ∀ u i x, p (V.smul (base.j.f u) i x) = op u i (p x)
  eigen : ∀ x, p (g x) = a • p x
  inj : ∀ x ∈ part g a, p x = 0 → x = 0
  live : ∃ x ∈ part g a, p x ≠ 0
  range : LinearMap.range p = S

/-- No products of two twisted states appear in this test. Values of
the linear map away from S are immaterial. -/
def Placement (R : VertexOperatorAlgebra C) (op : C → ℤ → M → M)
    (S : Submodule ℂ M) (n : ℕ) (W : VertexOperatorAlgebra B) : Prop :=
  ∃ (z : Aut W) (b : ℂ) (J : FixedCopy R z) (q : M →ₗ[ℂ] B),
    z^n = 1 ∧ IsPrimitiveRoot b n ∧
    (∀ u i x, x ∈ S → q (op u i x) = W.smul (J.j.f u) i (q x)) ∧
    (∀ x ∈ S, q x ∈ part z b) ∧ ∃ x ∈ S, q x ≠ 0

theorem relabel (hn : 0 < n) (per : z^n = 1) (pa : IsPrimitiveRoot a n) (pb : IsPrimitiveRoot b n) :
    ∃ k : ℕ, b^k = a ∧ (z^k)^n = 1 ∧ ∀ x, (z^k) x = x ↔ z x = x := by
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨k,_,hk⟩ := pb.eq_pow_of_pow_eq_one pa.pow_eq_one
  obtain ⟨j,_,hj⟩ := pa.eq_pow_of_pow_eq_one pb.pow_eq_one
  have inv : (z^k)^j = z := by
    let T := LinearMap.ker (((z^k)^j).toLinearEquiv.toLinearMap - z.toLinearEquiv.toLinearMap)
    have top := phases hn pb per T (by
      intro i x hx
      change ((z^k)^j) x - z x = 0
      rw [← pow_mul,power hx,mem.mp hx,← pow_mul,mul_comm i, pow_mul,pow_mul b k,hk,hj,sub_self])
    apply Aut.ext
    apply LinearEquiv.ext
    intro x
    exact sub_eq_zero.mp (show x ∈ T by rw [top]; trivial)
  refine ⟨k,hk,by rw [← pow_mul,mul_comm,pow_mul,per,one_pow],fun x => ⟨fun h => ?_,fun h => ?_⟩⟩
  · have t := power (fixed.mpr h) j
    rwa [inv,one_pow,one_smul] at t
  · simpa using power (fixed.mpr h) k

namespace Presentation
variable (D : Presentation R op S n g a)
include D in
theorem pos : 0 < n := lt_trans zero_lt_one D.hn

theorem onto (x : M) (hx : x ∈ S) : ∃ y ∈ part g a, D.p y = x := by
  rw [← D.range] at hx
  obtain ⟨y,rfl⟩ := hx
  have nz := D.primitive.ne_zero D.pos.ne'
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast D.pos.ne'
  have eq (i : ℕ) : D.p ((g^i) y) = a^i • D.p y := by
    induction i with
    | zero => rw [pow_zero,pow_zero,one_smul]; rfl
    | succ i ih => rw [pow_succ',Aut.mul_apply,D.eigen,ih,smul_smul,pow_succ']
  refine ⟨_,avg_mem D.period nz D.primitive.pow_eq_one y,?_⟩
  simp only [avg_val,map_smul,map_sum,eq,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ nz),
    one_smul,Finset.sum_const,Finset.card_range,← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ nn]

include D in
theorem identify (v : StronglyRational V) (w : StronglyRational W)
    (h : Placement R op S n W) : ∃ j : Inclusion V W, Function.Bijective j.f := by
  obtain ⟨z,b,J,q,per,pr,actq,phase,y,hy,ne⟩ := h
  obtain ⟨k,hk,p,f⟩ := relabel D.pos per D.primitive pr
  let K : FixedCopy R (z^k) := ⟨J.j,fun x => (f x).trans (J.range _)⟩
  have into (x) : D.p x ∈ S := D.range.le (LinearMap.mem_range_self D.p x)
  obtain ⟨x,hx,rfl⟩ := D.onto y hy
  apply D.base.compare K (q.comp D.p) _ _ ⟨x,hx,ne⟩ v w D.hn D.period p D.primitive
  · intro u i t
    simp only [LinearMap.comp_apply,D.intertwine,actq _ _ _ (into t)]
    rfl
  · intro t _
    exact mem.mpr (hk ▸ power (phase _ (into t)) k)

include D in
theorem place (j : Inclusion V W) (bij : Function.Bijective j.f) : Placement R op S n W := by
  let z := j.push bij g
  let J : FixedCopy R z :=
    { j := j.comp D.base.j
      range := by
        intro y
        obtain ⟨x,rfl⟩ := bij.2 y
        change j.push bij g (j.f x) = _ ↔ _
        rw [j.push_apply,j.inj.eq_iff,D.base.range]
        exact ⟨fun ⟨u,e⟩ => ⟨u,congrArg j.f e⟩,fun ⟨u,e⟩ => ⟨u,j.inj e⟩⟩ }
  let l := D.p.comp (part g a).subtype
  have inj : LinearMap.ker l = ⊥ := LinearMap.ker_eq_bot'.mpr fun x h =>
    Subtype.ext (D.inj _ x.property h)
  obtain ⟨r,hr⟩ := l.exists_leftInverse_of_injective inj
  let q := j.f.comp ((part g a).subtype.comp r)
  have eq (x) (h : x ∈ part g a) : q (D.p x) = j.f x :=
    congrArg (fun t : part g a => j.f t.val) (LinearMap.congr_fun hr ⟨x,h⟩)
  refine ⟨z,a,J,q,?_,D.primitive,?_,?_,?_⟩
  · change (j.pushHom bij g)^n = 1
    rw [← map_pow,D.period,map_one]
  · intro u i x hx
    obtain ⟨y,hy,rfl⟩ := D.onto x hx
    have t := multiply (fixed.mpr (D.base.fx u)) hy i
    rw [one_mul] at t
    rw [← D.intertwine,eq _ t,eq y hy,j.hom.map_smul]
    rfl
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := D.onto x hx
    rw [eq y hy,mem]
    exact (j.push_apply bij g y).trans (by rw [mem.mp hy,map_smul])
  · obtain ⟨x,hx,ne⟩ := D.live
    refine ⟨_,D.range ▸ LinearMap.mem_range_self D.p x,?_⟩
    rw [eq x hx]
    exact fun e => ne (by rw [j.inj (e.trans (map_zero j.f).symm),map_zero])

include D in
theorem equivalent (v : StronglyRational V) (w : StronglyRational W) :
    Placement R op S n W ↔ ∃ j : Inclusion V W, Function.Bijective j.f :=
  ⟨D.identify v w,fun ⟨j,h⟩ => D.place j h⟩

include D in
theorem unique (E : Presentation R op S n z b) (v : StronglyRational V) (w : StronglyRational W) :
    ∃ j : Inclusion V W, Function.Bijective j.f :=
  D.identify v w (E.place ⟨LinearMap.id,Function.injective_id,⟨rfl,fun _ _ _ => rfl⟩,rfl⟩ (Function.bijective_id))

end Presentation
#print axioms Presentation.equivalent
#print axioms Presentation.unique
end MonsterRoute.Products
