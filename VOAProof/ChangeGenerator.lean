import GeneratorPower

/-! The entire cyclic rule depends only on the subgroup. The old
sector at ki becomes sector i, with the same target projection. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B} {g : Aut V}
  {n k i j : ℕ}

theorem change_generator (unit : k.Coprime n) {e : ExtendsFixed g W} (cy : Cyclic n e) :
    ∃ a : ExtendsFixed (g^k) W, Cyclic n a := by
  obtain ⟨pn,ord,z,ξ,pr,oz,fix,sec⟩ := cy
  have per : g^n = 1 := ord ▸ pow_orderOf_eq_one g
  obtain ⟨b,hb⟩ := undo_unit pn unit per
  have inside (x) : (forgetFixed (g^k)).f x ∈ LinearMap.range (forgetFixed g).f := by
    have h : (g^k) x.val = x.val := x.property _ (Subgroup.mem_zpowers _)
    have t := aut_fixed_power h b
    rw [hb] at t
    exact ⟨⟨x.val,fixed_mem g t⟩,rfl⟩
  let j := (forgetFixed g).factor (forgetFixed (g^k)) inside
  have val (x) : (j.f x).val = x.val := (forgetFixed g).factor_apply _ inside x
  have o : (orderOf g).Coprime k := ord.symm ▸ unit.symm
  refine ⟨e.comp j,pn,o.orderOf_pow.trans ord,z,ξ^k,pr.pow_of_coprime k unit,oz,
    fun x => ?_,fun i hi lt => ?_⟩
  · rw [fix]
    constructor
    · rintro ⟨u,rfl⟩
      have t : g u.val = u.val := u.property _ (Subgroup.mem_zpowers _)
      let v := (⟨u.val,fixed_mem (g^k) (aut_fixed_power t k)⟩ :
        (orbifold (Subgroup.zpowers (g^k))).carrier)
      exact ⟨v,congrArg e.f (Subtype.ext (val v) : j.f v = u)⟩
    · rintro ⟨u,rfl⟩
      exact ⟨j.f u,rfl⟩
  obtain ⟨pos,lt',cop⟩ := unit_index pn unit hi lt
  have eq : g^(k*i%n) = (g^k)^i := by rw [← pow_mul,← pow_eq_pow_mod (k*i) per]
  rw [← pow_mul,pow_eq_pow_mod (k*i) pr.pow_eq_one]
  obtain ⟨M,ad,mo,T,f,ir,low,act,sign,inj,ne,ran,sel⟩ := sec _ pos lt'
  obtain ⟨weights,fields⟩ := transport_twist eq T
  refine ⟨M,ad,mo,eq ▸ T,f,?_,?_,?_,sign,inj,ne,?_,selected_power pn unit rfl cop eq T _ sel⟩
  · rw [fields]; exact ir
  · rw [weights]; exact low
  · intro x l y
    rw [fields,← val x]
    exact act (j.f x) l y
  · rw [weights]; exact ran

theorem generator_iff (pn : 1 < n) (ord : orderOf g = n) (unit : k.Coprime n) :
    (∃ e : ExtendsFixed g W, Cyclic n e) ↔ (∃ e : ExtendsFixed (g^k) W, Cyclic n e) := by
  constructor
  · exact fun ⟨_,cy⟩ => change_generator unit cy
  rintro ⟨_,cy⟩
  obtain ⟨b,_,eq⟩ := Nat.exists_mul_mod_eq_one_of_coprime unit pn
  have inv : b.Coprime n := Nat.coprime_of_mul_modEq_one k
    (show b*k%n = 1%n by rw [Nat.mul_comm,eq,Nat.mod_eq_of_lt pn])
  have h : (g^k)^b = g := by rw [← pow_mul,← pow_mod_orderOf g (k*b),ord,eq,pow_one]
  exact h ▸ change_generator inv cy

#print axioms change_generator
#print axioms generator_iff
#check generator_iff
end MonsterRoute.Canonical
