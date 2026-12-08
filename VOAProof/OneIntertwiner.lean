import CyclicRigidity

/-! A single nonzero intertwiner of the generating phases suffices.
The two fixed algebras are identified through their common source. -/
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

theorem avg_act (g : Aut V) (n : ℕ) (a : ℂ) {u} (hu : g u = u) (i x) :
    avg g n a (V.smul u i x) = V.smul u i (avg g n a x) := by
  have p (j) : (g^j) u = u := by simpa using power (fixed.mpr hu) j
  rw [avg_val,avg_val,V.smul_smul_right]
  congr 1
  let l : A →+ A := AddMonoidHom.mk' (V.smul u i) (fun _ _ => V.smul_add_right _ _ _ _)
  change _ = l _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change _ = V.smul u i _
  rw [Aut.map_smul,p,V.smul_smul_right]

structure FixedCopy (R : VertexOperatorAlgebra C) (g : Aut V) where
  j : Inclusion R V
  range : ∀ x, g x = x ↔ x ∈ LinearMap.range j.f

namespace FixedCopy
variable (I : FixedCopy R g) (J : FixedCopy R z)

theorem fx (u) : g (I.j.f u) = I.j.f u := (I.range _).mpr ⟨u,rfl⟩

def extract (per : g^n = 1) : A →ₗ[ℂ] C :=
  (LinearEquiv.ofInjective I.j.f I.j.inj).symm.toLinearMap.comp
    ((avg g n 1).codRestrict _ fun x => (I.range _).mp (fixed.mp (avg_mem per one_ne_zero (one_pow n) x)))

theorem extract_eq (per : g^n = 1) (x) : I.j.f (I.extract per x) = avg g n 1 x :=
  congrArg Subtype.val ((LinearEquiv.ofInjective I.j.f I.j.inj).apply_symm_apply
    ⟨_,(I.range _).mp (fixed.mp (avg_mem per one_ne_zero (one_pow n) x))⟩)

theorem extract_act (per : g^n = 1) (u i x) :
    I.extract per (V.smul (I.j.f u) i x) = R.smul u i (I.extract per x) :=
  I.j.inj (by rw [I.extract_eq,avg_act _ _ _ (I.fx _),I.j.hom.map_smul,I.extract_eq])

variable (p : A →ₗ[ℂ] B)
  (actp : ∀ u i x, p (V.smul (I.j.f u) i x) = W.smul (J.j.f u) i (p x))
  (phase : ∀ x ∈ part g a, p x ∈ part z a)
  (live : ∃ x ∈ part g a, p x ≠ 0)
include actp phase live

theorem phase_bij (c : Cycle g z n) (nz : a ≠ 0) :
    Set.BijOn p (part g a) (part z a) := by
  obtain ⟨x,hx,ne⟩ := live
  refine ⟨fun _ h => phase _ h,?_,?_⟩
  · intro y hy v hv e
    change p y = p v at e
    by_contra bad
    have inc := phase_span c.simple c.pos c.per one_ne_zero nz (one_pow n)
      ((part g a).sub_mem hy hv) (sub_ne_zero.mpr bad) (LinearMap.ker p) (by
        intro u hu i
        obtain ⟨w,rfl⟩ := (I.range _).mp (fixed.mp hu)
        rw [LinearMap.mem_ker,actp,map_sub,e,sub_self,W.smul_zero_right])
    rw [one_mul] at inc
    exact ne (inc hx)
  · have inc := phase_span c.simple' c.pos c.per' one_ne_zero nz (one_pow n)
      (phase _ hx) ne ((part g a).map p) (by
        intro u hu i
        obtain ⟨w,rfl⟩ := (J.range _).mp (fixed.mp hu)
        have t := multiply (fixed.mpr (I.fx w)) hx i
        rw [one_mul] at t
        exact ⟨_,t,actp _ _ _⟩)
    rw [one_mul] at inc
    exact fun _ h => inc h

theorem compare_over (v : StronglyRational V) (w : StronglyRational W)
    (hn : 1 < n) (per : g^n = 1) (per' : z^n = 1) (pr : IsPrimitiveRoot a n) :
    ∃ j : Inclusion V W, Function.Bijective j.f ∧
      (∀ u, j.f (I.j.f u) = J.j.f u) ∧ ∀ x, j.f (g x) = z (j.f x) := by
  have pos : 0 < n := by omega
  have nz := pr.ne_zero pos.ne'
  have na := pr.ne_one hn
  let F := (J.j.f.comp (I.extract per)) + p.comp (avg g n a)
  have base (u) : F (I.j.f u) = J.j.f u := by
    have h := fixed.mpr (I.fx u)
    have t : I.extract per (I.j.f u) = u := I.j.inj (by rw [I.extract_eq,avg_self pos one_ne_zero h])
    simp only [F,LinearMap.add_apply,LinearMap.comp_apply,t,
      avg_other pr.pow_eq_one nz (one_pow n) (Ne.symm na) h,map_zero,add_zero]
  have gen (x) (hx : x ∈ part g a) : F x = p x := by
    have t : I.extract per x = 0 := I.j.inj (by
      rw [I.extract_eq,avg_other (one_pow n) one_ne_zero pr.pow_eq_one na hx,map_zero])
    simp only [F,LinearMap.add_apply,LinearMap.comp_apply,t,map_zero,zero_add,avg_self pos nz hx]
  have bij := I.phase_bij J p actp phase live ⟨pos,per,per',v.simple,w.simple⟩ nz
  obtain ⟨x,hx,ne⟩ := live
  have occ : ∃ x ∈ part g a, x ≠ 0 := ⟨x,hx,fun h => ne (h.symm ▸ map_zero p)⟩
  suffices ∃ d : Match g z a, d.f = F by
    obtain ⟨d,eq⟩ := this
    obtain ⟨j,b,ext,h⟩ := d.rigid_over v w pos per per' pr occ
    exact ⟨j,b,fun u => (ext _ (fixed.mpr (I.fx u))).trans (eq.symm ▸ base u),h⟩
  refine ⟨⟨F,?_,?_,?_,?_,?_⟩,rfl⟩
  · simpa only [I.j.hom.map_vacuum,J.j.hom.map_vacuum] using base R.vacuum
  · simpa only [I.j.conformal,J.j.conformal] using base R.conformalVector
  · intro u hu i y
    obtain ⟨t,rfl⟩ := (I.range _).mp hu
    rw [base]
    simp only [F,LinearMap.add_apply,LinearMap.comp_apply,I.extract_act,J.j.hom.map_smul,
      avg_act _ _ _ (I.fx t),actp,W.smul_add_right]
  · constructor
    · intro y hy
      obtain ⟨u,rfl⟩ := (I.range _).mp (fixed.mp hy)
      rw [base]
      exact fixed.mpr (J.fx u)
    constructor
    · intro y hy t ht e
      obtain ⟨u,rfl⟩ := (I.range _).mp (fixed.mp hy)
      obtain ⟨r,rfl⟩ := (I.range _).mp (fixed.mp ht)
      rw [base,base] at e
      rw [J.j.inj e]
    · intro y hy
      obtain ⟨u,rfl⟩ := (J.range _).mp (fixed.mp hy)
      exact ⟨_,fixed.mpr (I.fx u),base u⟩
  · exact ⟨fun y hy => (gen y hy).symm ▸ phase y hy,
      fun y hy t ht e => bij.2.1 hy ht ((gen y hy).symm.trans (e.trans (gen t ht))),
      fun y hy => by
        obtain ⟨t,ht,h⟩ := bij.2.2 hy
        exact ⟨t,ht,(gen t ht).trans h⟩⟩
theorem compare (v : StronglyRational V) (w : StronglyRational W)
    (hn : 1 < n) (per : g^n = 1) (per' : z^n = 1) (pr : IsPrimitiveRoot a n) :
    ∃ j : Inclusion V W, Function.Bijective j.f := by
  obtain ⟨j,b,_⟩ := I.compare_over J p actp phase live v w hn per per' pr
  exact ⟨j,b⟩

end FixedCopy
#print axioms FixedCopy.compare
#check FixedCopy.compare
end MonsterRoute.Products
