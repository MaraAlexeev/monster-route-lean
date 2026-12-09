import MirrorFactor
import IntegralOrbit
import Orbifolds

/-! Two extensions with the same graded base modules. Restrict each
ordinary product to a base intertwiner. Multiplicity one supplies a
factor per pair of labels. The preceding scalar argument removes all
factors at once. -/
noncomputable section
namespace MonsterRoute.Products
open VOA VOA.VertexOperatorAlgebra Module Canonical
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 6144
variable {G : Type} [AddCommGroup G] [Fintype G] {U X Y : Obj}

structure Frame (U X : Obj) (L : G → LWModule U.V) where
  j : Inclusion U.V X.V
  simple : X.V.IsSimple
  put : ∀ i, (L i).carrier →ₗ[ℂ] X.A
  get : ∀ i, X.A →ₗ[ℂ] (L i).carrier
  same : ∀ i u, get i (put i u) = u
  off : ∀ i j, i ≠ j → ∀ u, get i (put j u) = 0
  total : ∀ x, ∑ i, put i (get i x) = x
  live : ∀ i, ∃ u, put i u ≠ 0
  act : ∀ i a k u, put i (mode ((L i).isMod.YM a) k u) = X.V.smul (j.f a) k (put i u)
  prod : ∀ i j u v k, X.V.smul (put i u) k (put j v) ∈ LinearMap.range (put (i+j))

namespace Frame
variable {L : G → LWModule U.V} (P : Frame U X L) (Q : Frame U Y L)

theorem inj (i) : Function.Injective (P.put i) := Function.LeftInverse.injective (P.same i)

def push (a : G → ℂˣ) : X.A →ₗ[ℂ] Y.A :=
  ∑ i, (a i:ℂ) • (Q.put i).comp (P.get i)

theorem push_put (a : G → ℂˣ) (i u) :
    P.push Q a (P.put i u) = (a i:ℂ) • Q.put i u := by
  classical
  rw [push,LinearMap.sum_apply,Finset.sum_eq_single i]
  · simp [P.same]
  · intro j _ ne
    simp [P.off j i ne]
  · simp

theorem inverse (a : G → ℂˣ) (x : X.A) : Q.push P a⁻¹ (P.push Q a x) = x := by
  rw [← P.total x,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [P.push_put,map_smul,Q.push_put,smul_smul,Pi.inv_apply,
    ← Units.val_mul,mul_inv_cancel,Units.val_one,one_smul]

theorem bij (a : G → ℂˣ) : Function.Bijective (P.push Q a) :=
  ⟨Function.LeftInverse.injective (P.inverse Q a),
    fun y => ⟨Q.push P a⁻¹ y,by simpa using Q.inverse P a⁻¹ y⟩⟩

theorem along (a : G → ℂˣ) (b k x) :
    P.push Q a (X.V.smul (P.j.f b) k x) = Y.V.smul (Q.j.f b) k (P.push Q a x) := by
  rw [← P.total x]
  change P.push Q a (mode (X.V.Y (P.j.f b)) k _) = mode (Y.V.Y (Q.j.f b)) k _
  rw [map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change P.push Q a (X.V.smul _ _ _) = Y.V.smul _ _ _
  rw [← P.act,P.push_put,P.push_put,Q.act,Y.V.smul_smul_right]

theorem conformal (a : G → ℂˣ) (k x) :
    P.push Q a (X.V.smul X.V.conformalVector k x) =
      Y.V.smul Y.V.conformalVector k (P.push Q a x) := by
  simpa only [P.j.conformal,Q.j.conformal] using P.along Q a U.V.conformalVector k x

abbrev Op (i j : G) := ↥(intertwiningSpace (L i).isMod (L j).isMod (L (i+j)).isMod)

theorem operator (i j : G) :
    ∃ I : Op (L := L) i j, I ≠ 0 ∧ ∀ (k : ℤ) u v,
      P.put (i+j) (I.val k u v) = X.V.smul (P.put i u) k (P.put j v) := by
  obtain ⟨I,h⟩ := Channels.restrict_arrow
    (Clifford.ordinary_action P.j (adjointModule X.V)) (f := P.put i) (g := P.put j)
    (h := P.put (i+j)) (P.act i) (P.act j) (P.act (i+j)) (P.inj _) (by
      intro z u v
      by_cases e : ∃ k : ℤ, (k:ℂ) = z
      · obtain ⟨k,rfl⟩ := e
        rw [moduleModes_apply_intCast]
        exact P.prod i j u v k
      rw [moduleModes_of_not_int _ (not_exists.mp e)]
      exact zero_mem _)
  have eq (k : ℤ) (u v) :
      P.put (i+j) (I.val k u v) = X.V.smul (P.put i u) k (P.put j v) := by
    have e := h k u v
    rw [moduleModes_apply_intCast] at e
    exact e
  refine ⟨I,?_,eq⟩
  obtain ⟨u,nu⟩ := P.live i
  obtain ⟨v,nv⟩ := P.live j
  obtain ⟨k,n⟩ := live_pair P.simple nu nv
  intro z
  apply n
  rw [← eq,z]
  exact map_zero _

def Lines (L : G → LWModule U.V) : Prop :=
  ∀ i j (I J : Op (L := L) i j), I ≠ 0 → J ≠ 0 → ∃ c : ℂˣ, J = (c:ℂ) • I

include P Q in
theorem factors (lines : Lines L) :
    ∃ c : G → G → ℂˣ, ∀ i j u v k z,
      X.V.smul (P.put i u) k (P.put j v) = P.put (i+j) z →
      Y.V.smul (Q.put i u) k (Q.put j v) = (c i j:ℂ) • Q.put (i+j) z := by
  suffices h : ∀ i j, ∃ c : ℂˣ, ∀ u v k z,
      X.V.smul (P.put i u) k (P.put j v) = P.put (i+j) z →
      Y.V.smul (Q.put i u) k (Q.put j v) = (c:ℂ) • Q.put (i+j) z by
    choose c hc using h
    exact ⟨c,hc⟩
  intro i j
  obtain ⟨I,a,p⟩ := P.operator i j
  obtain ⟨J,b,q⟩ := Q.operator i j
  obtain ⟨c,rfl⟩ := lines i j I J a b
  refine ⟨c,fun u v k z e => ?_⟩
  rw [← q,← P.inj _ ((p k u v).trans e),← map_smul]
  rfl

include P Q in
theorem compatible (lines : Lines L) : ∃ a,
    ∀ i j u v k, P.push Q a (X.V.smul (P.put i u) k (P.put j v)) =
      Y.V.smul (P.push Q a (P.put i u)) k (P.push Q a (P.put j v)) := by
  obtain ⟨c,h⟩ := P.factors Q lines
  let D : Comparison X.V Y.V (fun i x => x ∈ LinearMap.range (P.put i)) :=
    { simple := P.simple
      live := fun i => by obtain ⟨u,n⟩ := P.live i;exact ⟨_,⟨u,rfl⟩,n⟩
      prod := by rintro i j _ _ ⟨u,rfl⟩ ⟨v,rfl⟩;exact P.prod i j u v
      F := P.push Q 1
      inj := (P.bij Q 1).1
      vir := fun x => P.conformal Q 1 0 x
      c := c
      compare := by
        rintro i j _ _ ⟨u,rfl⟩ ⟨v,rfl⟩ k
        obtain ⟨z,e⟩ := P.prod i j u v k
        simpa only [← e,P.push_put,Pi.one_apply,Units.val_one,one_smul] using
          (show Y.V.smul (P.push Q 1 (P.put i u)) k (P.push Q 1 (P.put j v)) =
            (c i j:ℂ) • P.push Q 1 (P.put (i+j) z) by
              simp only [P.push_put,Pi.one_apply,Units.val_one,one_smul]
              exact h i j u v k z e.symm) }
  obtain ⟨a,ha⟩ := D.correct
  refine ⟨a,fun i j u v k => ?_⟩
  obtain ⟨z,e⟩ := P.prod i j u v k
  have p : a (i+j) = a i * a j * c i j := ha i j
  rw [← e,P.push_put,P.push_put,P.push_put,Y.V.smul_smul_left,Y.V.smul_smul_right,
    h i j u v k z e.symm,p,Units.val_mul,Units.val_mul,smul_smul,smul_smul]

theorem by_parts (C : X.A → Prop) (add : ∀ x y, C x → C y → C (x+y))
    (one : ∀ i u, C (P.put i u)) (x) : C x := by
  rw [← P.total x]
  exact Finset.sum_induction_nonempty _ _ add Finset.univ_nonempty (fun i _ => one i _)

include P Q in
theorem compare_over (lines : Lines L) :
    ∃ j : Inclusion X.V Y.V, Function.Bijective j.f ∧ ∀ u, j.f (P.j.f u) = Q.j.f u := by
  obtain ⟨a,h⟩ := P.compatible Q lines
  let f := P.push Q a
  have b := P.bij Q a
  have prod (x k y) : f (X.V.smul x k y) = Y.V.smul (f x) k (f y) := by
    refine P.by_parts (fun x => f (X.V.smul x k y) = Y.V.smul (f x) k (f y))
      (fun _ _ a b => by rw [X.V.smul_add_left,map_add,map_add,Y.V.smul_add_left,a,b]) ?_ x
    intro i u
    refine P.by_parts (fun y => f (X.V.smul (P.put i u) k y) = Y.V.smul (f (P.put i u)) k (f y))
      (fun _ _ a b => by rw [X.V.smul_add_right,map_add,map_add,Y.V.smul_add_right,a,b])
      (fun j v => h i j u v k) y
  have v : f X.V.vacuum = Y.V.vacuum := by
    obtain ⟨x,e⟩ : ∃ x, f x = Y.V.vacuum := b.2 _
    have p := prod X.V.vacuum (-1) x
    simpa only [X.V.smul_vacuum_left,ite_true,e,Y.V.smul_vacuum_neg_one] using p.symm
  have s := P.conformal Q a (-1) X.V.vacuum
  change f _ = Y.V.smul _ _ (f _) at s
  rw [X.V.smul_vacuum_neg_one,v,Y.V.smul_vacuum_neg_one] at s
  refine ⟨⟨f,b.1,⟨v,prod⟩,s⟩,b,fun u => ?_⟩
  have e := P.along Q a u (-1) X.V.vacuum
  change f _ = Y.V.smul _ _ (f _) at e
  rw [X.V.smul_vacuum_neg_one,v,Y.V.smul_vacuum_neg_one] at e
  exact e

include P Q in
theorem compare (lines : Lines L) : Iso X Y := by
  obtain ⟨j,b,_⟩ := P.compare_over Q lines
  exact ⟨j,b⟩

end Frame
#print axioms Frame.compare_over
#print axioms Frame.compare
end MonsterRoute.Products
end
