import PrimeGrid

/-! For the two axes and the two mixed supports required by the mirror,
coordinate sum is a faithful cyclic character. -/
namespace MonsterRoute.Canonical.Subdivision
variable {n : ℕ} [NeZero n]

def addBoth (S : AddSubgroup (Label n)) : S →+ ZMod n where
  toFun x := x.val.1 + x.val.2
  map_zero' := zero_add _
  map_add' _ _ := add_add_add_comm _ _ _ _

def FaithfulSum (S : AddSubgroup (Label n)) : Prop := Function.Bijective (addBoth S)

theorem swapped_sum {d} (hd : d ∣ n) (h : FaithfulSum (H n d)) :
    FaithfulSum (H n (n/d)) := by
  let u : H n (n/d) → H n d := fun i => ⟨i.val.swap,(swap_mem hd).mp (by simp)⟩
  have eq (i) : addBoth _ (u i) = addBoth _ i := add_comm _ _
  constructor
  · intro i j e
    have t := congrArg Subtype.val (h.1 ((eq i).trans (e.trans (eq j).symm)))
    exact Subtype.ext (by simpa [u] using congrArg Prod.swap t)
  · intro x
    obtain ⟨i,rfl⟩ := h.2 x
    exact ⟨⟨i.val.swap,(swap_mem hd).mpr i.property⟩,add_comm _ _⟩

theorem source_sum : FaithfulSum (H n n) := by
  have eq (i : H n n) : addBoth _ i = i.val.2 := by
    change i.val.1 + i.val.2 = _
    rw [source.mp i.property,zero_add]
  constructor
  · intro i j e
    exact Subtype.ext (Prod.ext ((source.mp i.property).trans (source.mp j.property).symm)
      ((eq i).symm.trans (e.trans (eq j))))
  · exact fun x => ⟨⟨(0,x),source.mpr rfl⟩,zero_add _⟩

omit [NeZero n] in
/-- Complementary multipliers add to one. On the given box each
annihilates the opposite coordinate. -/
theorem faithful_of_split {d : ℕ} (hd : d ∣ n) (a b : ZMod n)
    (ha : (d : ZMod n) ∣ a) (hb : ((n/d:ℕ) : ZMod n) ∣ b) (h : a+b = 1) :
    FaithfulSum (H n d) := by
  have recover (i : H n d) : (a * addBoth _ i,b * addBoth _ i) = i.val := by
    have l : a * i.val.2 = 0 := isotropic hd (x := (a,i.val.2)) ⟨ha,i.property.2⟩
    have r : b * i.val.1 = 0 := (mul_comm ..).trans
      (isotropic hd (x := (i.val.1,b)) ⟨i.property.1,hb⟩)
    have u := congrArg (fun z => z*i.val.1) h
    have v := congrArg (fun z => z*i.val.2) h
    simp only [add_mul,one_mul,l,r,zero_add,add_zero] at u v
    change (a*(i.val.1+i.val.2),b*(i.val.1+i.val.2)) = _
    rw [mul_add,mul_add,l,r,zero_add,add_zero,u,v]
  constructor
  · intro i j e
    apply Subtype.ext
    rw [← recover i,← recover j,e]
  · intro x
    refine ⟨⟨(a*x,b*x),ha.mul_right _,hb.mul_right _⟩,?_⟩
    change a*x+b*x = x
    rw [← add_mul,h,one_mul]

theorem mixed_sum {p : ℕ} [NeZero (2*p)] (odd : Odd p) :
    FaithfulSum (H (2*p) 2) := by
  have d : 2 ∣ 2*p := dvd_mul_right _ _
  apply faithful_of_split d ((p:ZMod (2*p))+1) (p:ZMod (2*p))
  · obtain ⟨k,hk⟩ := odd
    exact ⟨(k:ZMod (2*p))+1,by
      have a : p+1 = 2*(k+1) := by omega
      simpa using congrArg (fun i : ℕ => (i : ZMod (2*p))) a⟩
  · rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  · have z := ZMod.natCast_self (2*p)
    push_cast at z
    rw [add_right_comm,← two_mul,z,zero_add]

#print axioms swapped_sum
#print axioms source_sum
#print axioms mixed_sum
end MonsterRoute.Canonical.Subdivision
