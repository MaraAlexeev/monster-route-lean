import CoprimeLift

/-! Every phase of an exact finite cyclic symmetry in a simple VOA occurs.
Consequently the commuting lifts of a fixed automorphism through one edge
form a single orbit under powers of its dual. Coprime lifts of the prescribed
order are unique once the dual is fixed. -/
noncomputable section
namespace MonsterRoute.Products
open VOA
set_option maxHeartbeats 1000000
variable {A : Type} [AddCommGroup A] [Module ℂ A]
  {V : VertexOperatorAlgebra A} {g : Aut V} {n : ℕ} {a : ℂ}

private theorem difference_live (simple : V.IsSimple) (pn : 0 < n) (per : g^n = 1)
    (pr : IsPrimitiveRoot a n) (i j : ℕ)
    (hi : ∃ x ∈ part g (a^i), x ≠ 0) (hij : ∃ x ∈ part g (a^(j+i)), x ≠ 0) :
    ∃ x ∈ part g (a^j), x ≠ 0 := by
  obtain ⟨x,hx,nx⟩ := hi
  obtain ⟨y,hy,ny⟩ := hij
  have nz := pr.ne_zero pn.ne'
  rw [pow_add] at hy
  by_contra! no
  have inc := phase_span simple pn per (pow_ne_zero j nz) (pow_ne_zero i nz)
    (by rw [← pow_mul,mul_comm j n,pow_mul,pr.pow_eq_one,one_pow]) hx nx ⊥ (by
      intro u hu k
      rw [no u hu,V.smul_zero_left]
      exact Submodule.zero_mem _)
  exact ny (inc hy)

theorem primitive_live (simple : V.IsSimple) (pn : 0 < n) (ord : orderOf g = n)
    (pr : IsPrimitiveRoot a n) : ∃ x ∈ part g a, x ≠ 0 := by
  classical
  have per : g^n = 1 := by rw [← ord,pow_orderOf_eq_one]
  let live (i : ℕ) := ∃ x ∈ part g (a^i), x ≠ 0
  have last : live n := ⟨V.vacuum,by rw [pr.pow_eq_one]; exact fixed.mpr g.map_vacuum,vac_ne simple⟩
  have ex : ∃ k, 0 < k ∧ live k := ⟨n,pn,last⟩
  let k := Nat.find ex
  have hk : 0 < k ∧ live k := Nat.find_spec ex
  have div (i) (h : live i) : k ∣ i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases zero : i = 0
      · rw [zero]; exact dvd_zero _
      have le : k ≤ i := Nat.find_min' ex ⟨Nat.pos_of_ne_zero zero,h⟩
      have small : live (i-k) := difference_live simple pn per pr k (i-k) hk.2
        (by rw [Nat.sub_add_cancel le]; exact h)
      have t := dvd_add (ih (i-k) (by have := hk.1; omega) small) (dvd_refl k)
      rwa [Nat.sub_add_cancel le] at t
  obtain ⟨d,hd⟩ := div n last
  have top := phases pn pr per (part (g^d) 1) (by
    intro i x hx
    by_cases ne : x = 0
    · rw [ne]; exact Submodule.zero_mem _
    obtain ⟨j,rfl⟩ := div i ⟨x,hx,ne⟩
    rw [fixed,power hx,← pow_mul,show k*j*d = n*j by rw [hd]; ring,pow_mul,pr.pow_eq_one,
      one_pow,one_smul])
  have gd : g^d = 1 := Aut.ext (LinearEquiv.ext fun x =>
    fixed.mp (show x ∈ part (g^d) 1 by rw [top]; trivial))
  have le : n ≤ d := by rw [← ord]; exact orderOf_le_of_pow_eq_one (by
    by_contra! h; have : d = 0 := by omega
    rw [this,mul_zero] at hd; omega) gd
  have one : k = 1 := by
    have dp : 0 < d := by omega
    have := (Nat.mul_le_mul_right_iff dp).mp (show k*d ≤ 1*d by rw [← hd,one_mul]; exact le)
    have := hk.1
    omega
  simpa [live,one] using hk.2


private theorem recover_factor {h : Aut V} {m : ℕ} {b : ℂ} {x : A}
    (hn : 1 < n) (cop : n.Coprime m) (c : Commute g h)
    (pg : g^n = 1) (ph : h^m = 1) (pa : a^n = 1) (pb : b^m = 1)
    (hx : x ∈ part (g*h) (a*b)) : x ∈ part g a := by
  obtain ⟨k,_,eq⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop.symm hn
  have t := power hx (m*k)
  rw [pow_mul,c.mul_pow,ph,mul_one,← pow_mul,pow_eq_pow_mod (m*k) pg,eq,pow_one,
    pow_mul,mul_pow,pb,mul_one,← pow_mul,pow_eq_pow_mod (m*k) pa,eq,pow_one] at t
  exact mem.mpr t

/-- In particular the primitive dual phase with negative inversion sign is live.
The two chosen eigenvalues may be prescribed independently. -/
theorem joint_live {h : Aut V} {m : ℕ} {b : ℂ}
    (simple : V.IsSimple) (hn : 1 < n) (hm : 1 < m) (cop : n.Coprime m) (c : Commute g h)
    (og : orderOf g = n) (oh : orderOf h = m)
    (pa : IsPrimitiveRoot a n) (pb : IsPrimitiveRoot b m) :
    IsPrimitiveRoot (a*b) (n*m) ∧ ∃ x ∈ part g a, x ∈ part h b ∧ x ≠ 0 := by
  have pr : IsPrimitiveRoot (a*b) (n*m) := by
    apply IsPrimitiveRoot.iff_orderOf.mpr
    rw [(Commute.all a b).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rwa [← pa.eq_orderOf,← pb.eq_orderOf]),← pa.eq_orderOf,← pb.eq_orderOf]
  have ord : orderOf (g*h) = n*m := by
    rw [c.orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [og,oh]),og,oh]
  obtain ⟨x,hx,ne⟩ := primitive_live simple (by positivity) ord pr
  have pg : g^n = 1 := by rw [← og,pow_orderOf_eq_one]
  have ph : h^m = 1 := by rw [← oh,pow_orderOf_eq_one]
  refine ⟨pr,x,recover_factor hn cop c pg ph pa.pow_eq_one pb.pow_eq_one hx,?_,ne⟩
  apply recover_factor hm cop.symm c.symm ph pg pb.pow_eq_one pa.pow_eq_one
  rwa [← c.eq,mul_comm b a]

end MonsterRoute.Products

namespace MonsterRoute.Canonical
open VOA Products
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
variable {X Y : Obj} {g h : Aut X.V} {z H B : Aut Y.V} {n m : ℕ}
  {e : ExtendsFixed g Y.V}

theorem coprime_lift_unique (hy : Good Y) (pn : 0 < n) (hm : 1 < m) (cop : n.Coprime m)
    (c : Commute g h) (oz : orderOf z = n)
    (fix : ∀ x, z x = x ↔ x ∈ LinearMap.range e.f)
    (ch : Commute z H) (cb : Commute z B)
    (ah : agrees e h H) (ab : agrees e h B) (ph : H^m = 1) (pb : B^m = 1) : H = B := by
  have per : z^n = 1 := by rw [← oz,pow_orderOf_eq_one]
  have pr := Complex.isPrimitiveRoot_exp n pn.ne'
  obtain ⟨i,_,eq⟩ := kernel_power hy.2.1.simple pn per pr
    (primitive_live hy.2.1.simple pn oz pr) (ch.inv_right.mul_right cb) (by
      intro x hx
      obtain ⟨u,rfl⟩ := (fix x).mp hx
      have gu : g u.val = u.val := u.property _ (Subgroup.mem_zpowers _)
      have f : g (h u.val) = h u.val := by rw [← Aut.mul_apply,c.eq,Aut.mul_apply,gu]
      let v : (orbifold (Subgroup.zpowers g)).carrier := ⟨_,fixed_mem g f⟩
      rw [Aut.mul_apply,ab u v rfl,← ah u v rfl,← Aut.mul_apply,inv_mul_cancel]
      rfl)
  have b : B = H * z^i := by rw [← eq,mul_inv_cancel_left]
  have p : (z^i)^m = 1 := by
    rw [b,(ch.symm.pow_right i).mul_pow,ph,one_mul] at pb
    exact pb
  obtain ⟨k,t⟩ := undo_unit hm cop p
  rw [← pow_mul z i n,mul_comm i n,pow_mul,per,one_pow,one_pow] at t
  rw [b,← t,mul_one]

#print axioms MonsterRoute.Products.primitive_live
#print axioms MonsterRoute.Products.joint_live
#print axioms coprime_lift_unique
end MonsterRoute.Canonical
