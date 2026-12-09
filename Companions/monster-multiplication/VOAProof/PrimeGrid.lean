import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Ring

/-! Divisor subgroups of the split cyclic table. All statements allow
repeated prime factors. Coordinates record twist first and character second. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
abbrev Label (n : ℕ) := ZMod n × ZMod n

def box (n a b : ℕ) : AddSubgroup (Label n) where
  carrier := {x | (a : ZMod n) ∣ x.1 ∧ (b : ZMod n) ∣ x.2}
  zero_mem' := ⟨dvd_zero _, dvd_zero _⟩
  add_mem' h k := ⟨dvd_add h.1 k.1, dvd_add h.2 k.2⟩
  neg_mem' h := ⟨dvd_neg.mpr h.1, dvd_neg.mpr h.2⟩

def H (n d : ℕ) := box n d (n/d)

variable {n d e p : ℕ} {x : Label n}

theorem mem_H : x ∈ H n d ↔ (d : ZMod n) ∣ x.1 ∧ ((n/d:ℕ) : ZMod n) ∣ x.2 := Iff.rfl

theorem source [NeZero n] : x ∈ H n n ↔ x.1 = 0 := by
  have h := NeZero.ne n
  simp [mem_H, Nat.div_self (Nat.pos_of_ne_zero h)]

theorem target : x ∈ H n 1 ↔ x.2 = 0 := by simp [mem_H]

variable [NeZero n]

theorem complement (hd : d ∣ n) : n / (n/d) = d := by
  have a := Nat.div_mul_cancel hd
  have h : 0 < n/d := Nat.pos_of_ne_zero (by intro z; rw [z,zero_mul] at a; exact NeZero.ne n a.symm)
  conv_lhs => lhs; rw [← a]
  exact Nat.mul_div_cancel_left _ h

theorem swap_mem (hd : d ∣ n) : x.swap ∈ H n (n/d) ↔ x ∈ H n d := by
  rw [mem_H,complement hd,mem_H]
  exact and_comm

private theorem cancel (h : d * e = n) (z : ZMod n) :
    (d : ZMod n) * z = 0 ↔ (e : ZMod n) ∣ z := by
  have pd : 0 < d := Nat.pos_of_ne_zero (by intro u; rw [u,zero_mul] at h; exact NeZero.ne n h.symm)
  constructor
  · intro a
    have b : ((d*z.val : ℕ) : ZMod n) = 0 := by simpa using a
    rw [ZMod.natCast_eq_zero_iff] at b
    have c : d*e ∣ d*z.val := (show d*e ∣ n by rw [h]).trans b
    obtain ⟨k,hk⟩ := Nat.dvd_of_mul_dvd_mul_left pd c
    exact ⟨k, by rw [← Nat.cast_mul, ← hk,ZMod.natCast_zmod_val]⟩
  · rintro ⟨k,rfl⟩
    rw [← mul_assoc, ← Nat.cast_mul, h, ZMod.natCast_self,zero_mul]

def pair (x y : Label n) := x.1*y.2+x.2*y.1

omit [NeZero n] in
theorem isotropic (hd : d ∣ n) (h : x ∈ H n d) : x.1 * x.2 = 0 := by
  obtain ⟨⟨a,u⟩,⟨b,v⟩⟩ := mem_H.mp h
  rw [u,v,mul_mul_mul_comm,← Nat.cast_mul,Nat.mul_div_cancel' hd,ZMod.natCast_self,zero_mul]

theorem self_dual (hd : d ∣ n) : (∀ y ∈ H n d, pair y x = 0) ↔ x ∈ H n d := by
  constructor
  · intro h
    have a := h (d,0) ⟨dvd_refl _,dvd_zero _⟩
    have b := h (0,((n/d:ℕ):ZMod n)) ⟨dvd_zero _,dvd_refl _⟩
    exact ⟨(cancel (Nat.div_mul_cancel hd) _).mp (by simpa [pair] using b),
      (cancel (Nat.mul_div_cancel' hd) _).mp (by simpa [pair] using a)⟩
  · intro a y b
    have c := isotropic hd ((H n d).add_mem a b)
    simp only [Prod.fst_add,Prod.snd_add,add_mul,mul_add,isotropic hd a,isotropic hd b,
      add_zero,zero_add] at c
    simpa [pair,mul_comm,add_comm] using c


private theorem reduce_zero (h : p ∣ n) (z : ZMod n) :
    ZMod.castHom h (ZMod p) z = 0 ↔ (p : ZMod n) ∣ z := by
  constructor
  · intro a
    conv_lhs at a => rw [← ZMod.natCast_zmod_val z, map_natCast]
    obtain ⟨k,hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp a
    exact ⟨k,by rw [← Nat.cast_mul,← hk,ZMod.natCast_zmod_val]⟩
  · rintro ⟨k,rfl⟩
    rw [map_mul,map_natCast,ZMod.natCast_self,zero_mul]

/-- Divide a coordinate by d and reduce modulo p. This is well defined
even if d and p share a factor, provided d p divides n. -/
theorem divide_phase {G : Type} [AddCommGroup G]
    (f : G →+ ZMod n) (h : d*p ∣ n)
    (div : ∀ x, (d : ZMod n) ∣ f x)
    (full : ∀ a : ZMod n, ∃ x, f x = d*a) :
    ∃ w : G →+ ZMod p, Function.Surjective w ∧
      (∀ x, w x = 0 ↔ ((d*p : ℕ) : ZMod n) ∣ f x) ∧
      ∀ x a, f x = d*a → w x = ZMod.castHom ((dvd_mul_left p d).trans h) (ZMod p) a := by
  let j := ZMod.castHom ((dvd_mul_left p d).trans h) (ZMod p)
  obtain ⟨b,hb⟩ := show d*p ∣ n from h
  have eq : d*(p*b) = n := (mul_assoc d p b).symm.trans hb.symm
  have uniq (a b' : ZMod n) (r : d*a = d*b') : j a = j b' := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply (reduce_zero _ _).mpr
    have v := (cancel eq (a-b')).mp (by rw [mul_sub,r,sub_self])
    rw [Nat.cast_mul] at v
    exact (dvd_mul_right _ _).trans v
  choose s hs using div
  have read (x : G) (a : ZMod n) (r : f x = d*a) : j (s x) = j a :=
    uniq _ _ ((hs x).symm.trans r)
  let w : G →+ ZMod p := {
    toFun := fun x => j (s x)
    map_zero' := (read 0 0 (by simp)).trans (map_zero j)
    map_add' := fun x y => (read _ (s x + s y)
      (by rw [map_add,hs x,hs y,mul_add])).trans (map_add j _ _) }
  refine ⟨w,?_,?_,read⟩
  · intro y
    obtain ⟨a,rfl⟩ := ZMod.castHom_surjective ((dvd_mul_left p d).trans h) y
    obtain ⟨x,t⟩ := full a
    exact ⟨x,read _ _ t⟩
  · intro x
    constructor
    · intro z
      obtain ⟨k,r⟩ := (reduce_zero _ _).mp (show j (s x) = 0 from z)
      exact ⟨k,by rw [hs x,r,Nat.cast_mul,mul_assoc]⟩
    · rintro ⟨k,r⟩
      rw [Nat.cast_mul,mul_assoc] at r
      exact (read _ _ r).trans ((reduce_zero _ _).mpr (dvd_mul_right _ _))


/-- A character onto the prime quotient, recording its precise kernel
as a subset of the ambient table. -/
def Cut (A B : AddSubgroup (Label n)) (p : ℕ) : Prop :=
  ∃ w : A →+ ZMod p, Function.Surjective w ∧ ∀ x, w x = 0 ↔ x.val ∈ B

theorem cuts (hd : d ∣ n) (h : e*p = d) :
    Cut (H n d) (H n e) p ∧ Cut (H n e) (H n d) p := by
  have de : e ∣ d := ⟨p,h.symm⟩
  have he := de.trans hd
  have k : (n/d)*p = n/e := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos he (NeZero.pos n))
    rw [Nat.mul_div_cancel' he,mul_comm e _,mul_assoc,
      mul_comm p e,h,Nat.div_mul_cancel hd]
  have dv : (e : ZMod n) ∣ (d : ZMod n) := ⟨p,by rw [← Nat.cast_mul,h]⟩
  have dv' : ((n/d:ℕ):ZMod n) ∣ ((n/e:ℕ):ZMod n) := ⟨p,by rw [← Nat.cast_mul,k]⟩
  constructor
  · let f : H n d →+ ZMod n := ⟨⟨fun x => x.val.2,rfl⟩,fun _ _ => rfl⟩
    obtain ⟨w,s,z,_⟩ := divide_phase (p := p) (d := n/d) f
      (k.symm ▸ Nat.div_dvd_of_dvd he) (fun x => x.property.2)
      (fun a => ⟨⟨(0,((n/d:ℕ):ZMod n)*a),dvd_zero _,dvd_mul_right _ a⟩,rfl⟩)
    refine ⟨w,s,fun x => ?_⟩
    rw [z,k,mem_H]
    exact ⟨fun a => ⟨dv.trans x.property.1,a⟩,fun a => a.2⟩
  · let f : H n e →+ ZMod n := ⟨⟨fun x => x.val.1,rfl⟩,fun _ _ => rfl⟩
    obtain ⟨w,s,z,_⟩ := divide_phase (p := p) (d := e) f
      (h.symm ▸ hd) (fun x => x.property.1)
      (fun a => ⟨⟨((e:ZMod n)*a,0),dvd_mul_right _ a,dvd_zero _⟩,rfl⟩)
    refine ⟨w,s,fun x => ?_⟩
    rw [z,h,mem_H]
    exact ⟨fun a => ⟨a,dv'.trans x.property.2⟩,fun a => a.1⟩


/-- On the original untwisted row the common subextension is fixed by
the power n/p of the original generator. -/
theorem first_kernel (hp : p ∣ n) {j : ZMod n} :
    (0,j) ∈ H n (n/p) ↔ ((n/p:ℕ) : ZMod n)*j = 0 := by
  rw [mem_H,complement hp,cancel (Nat.div_mul_cancel hp)]
  exact and_iff_right (dvd_zero _)

/-- Before knowing type zero, even a single integral constituent off
the untwisted row forces type zero. This also applies at two. -/
theorem type_zero {i j t : ℕ} (hp : p.Prime) (hi : ¬p ∣ i) (ht : t < p)
    (integral : p^2 ∣ p*i*j+i^2*t) : t = 0 := by
  have a : p ∣ p*i*j+i^2*t := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans integral
  have b : p ∣ p*i*j := (dvd_mul_right p i).trans (dvd_mul_right _ j)
  have c := hp.dvd_mul.mp ((Nat.dvd_add_right b).mp a)
  exact Nat.eq_zero_of_dvd_of_lt (c.resolve_left (fun z => hi (hp.dvd_of_dvd_pow z))) ht

theorem other_axis {i j : ℕ} (hp : p.Prime) (hi : ¬p ∣ i) (hj : j < p)
    (integral : p ∣ i*j) : j = 0 :=
  Nat.eq_zero_of_dvd_of_lt ((hp.dvd_mul.mp integral).resolve_left hi) hj

#print axioms self_dual
#print axioms swap_mem
#print axioms cuts
#print axioms first_kernel
#print axioms type_zero
#print axioms other_axis
end MonsterRoute.Canonical.Subdivision
