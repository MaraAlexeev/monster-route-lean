import PrimeEvidence

/-! For an actual edge only a nonzero map from its destination
to the generator sample is needed. The same argument works inside
a larger cyclic action, including the auxiliary Leech turn. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Products Fractional Module
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

variable {X Y U : Obj} {g : Aut X.V} {m n i : ℕ}

theorem edge_map {e : ExtendsFixed g Y.V} (cy : Cyclic m e) :
    ∃ (s : Sample g m) (p : Y.A →ₗ[ℂ] s.carrier),
      (∀ u j y, p (Y.V.smul (e.f u) j y) = s.twist.YM u.val ((m:ℤ)*j) (p y)) ∧
      ∃ y, p y ≠ 0 := by
  let R := fun t : Aut X.V => ∃ (s : Sample t m) (p : Y.A →ₗ[ℂ] s.carrier),
      (∀ u j y, p (Y.V.smul (e.f u) j y) = s.twist.YM u.val ((m:ℤ)*j) (p y)) ∧
      ∃ y, p y ≠ 0
  change R g
  rw [← pow_one g]
  unfold R
  obtain ⟨z,_,_,_,_,sec⟩ := cy.2.2
  obtain ⟨M,ad,mo,T,p,ir,⟨k,_,live,all⟩,act,_,_,⟨y,_,ny⟩,_⟩ := sec 1 one_pos cy.1
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
  have low : Bottom T ((k:ℂ)/m) := by
    intro v hv
    obtain ⟨r,rfl⟩ := all v hv
    rw [Complex.add_re,show (r:ℂ)/m = ((r:ℝ)/m : ℝ) by push_cast; rfl,Complex.ofReal_re]
    exact le_add_of_nonneg_right (by positivity)
  let s : Sample (g^1) m :=
    { carrier := M,twist := T,simple := ir,w := _,low := low,x := x,mem := hx,ne := nx }
  exact ⟨s,p,act,y,ny⟩

variable [NeZero n] {I : FixedCopy U.V g} {L : Label n → LWModule U.V}

theorem SourceCover.power_seen (A : SourceCover I L) (hx : Good X) (ord : orderOf g = n)
    (hn : 1 < n) (b : BeforeExtension U L) (su : StronglyRational U.V)
    (hy : Good Y) {e : ExtendsFixed (g^i) Y.V} (cy : Cyclic m e) :
    ∃ x : Label n, x.1 = (i:ZMod n) ∧ Seen U (L x) := by
  obtain ⟨s,p,act,nz⟩ := edge_map cy
  have dv : m ∣ n := by rw [← cy.2.1,← ord];exact orderOf_pow_dvd _
  obtain ⟨k,hk⟩ := dv
  have eq : n = k*m := by rw [hk,mul_comm]
  have pm := cy.1.trans' one_pos
  have pk : 0 < k := Nat.pos_of_mul_pos_right (eq ▸ NeZero.pos n : 0 < k*m)
  have per : (g^i)^m = 1 := by rw [← cy.2.1,pow_orderOf_eq_one]
  let t : Sample (g^i) n :=
    { carrier := s.carrier
      twist := enlarge s.twist pm pk eq per
      simple := fun S h => s.simple S (fun u j x hx => by
        have a : padded s.twist k u ((k:ℤ)*j) x ∈ S := h u _ x hx
        rwa [padded_on _ pk] at a)
      w := s.w,low := s.low,x := s.x,mem := s.mem,ne := s.ne }
  let J := MonsterRoute.Reflection.original (g^i)
  have sub (u) : I.j.f u ∈ LinearMap.range J.j.f :=
    (J.range _).mp (aut_fixed_power (I.fx u) i)
  let r := J.j.factor I.j sub
  refine A.sees hx (by rw [← ord,pow_orderOf_eq_one]) hn b su t hy (e.comp r) p ?_ nz
  intro u l y
  rw [restricted_apply]
  change p (Y.V.smul (e.f (r.f u)) l y) = padded s.twist k (I.j.f u) ((n:ℤ)*l) (p y)
  rw [act,show (r.f u).val = I.j.f u from J.j.factor_apply I.j sub u,
    show (n:ℤ)*l = (k:ℤ)*((m:ℤ)*l) by rw [eq,Nat.cast_mul,mul_assoc],
    padded_on _ pk]

#print axioms SourceCover.power_seen
end MonsterRoute.Canonical.Subdivision
