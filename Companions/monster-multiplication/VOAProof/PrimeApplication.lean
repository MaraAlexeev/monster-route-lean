import PrimeFamily
import PrimeAxis
import MixedAdmissible
import MixedRoute

/-! Apply prime subdivision to the canonical graph and to the auxiliary
Leech turn. The only reflections used are those of the two axes and of
the two complementary cyclic supports at order twice an odd prime. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.Moonshine AutMonster Fractional Products
open scoped Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {X U Y : Obj} {n : ℕ} {t : Aut X.V}

theorem admissible (hx : Good X) {e : ExtendsFixed t Y.V} (cy : Cyclic n e) :
    AdmissibleTurn X t n := by
  have pn := lt_trans zero_lt_one cy.1
  have per : t^n = 1 := by rw [← cy.2.1,pow_orderOf_eq_one]
  obtain ⟨z,a,_,_,_,sec⟩ := cy.2.2
  have read (i : ℕ) (pi : 0 < i) (lt : i < n) (s : Sample (t^i) n) :
      ∃ k : ℕ, 0 < k ∧ s.w = (k:ℂ)/n := by
    have p : (t^i)^n = 1 := by rw [← pow_mul,mul_comm,pow_mul,per,one_pow]
    obtain ⟨M,ad,mo,T,f,ir,⟨k,pk,live,all⟩,_⟩ := sec i pi lt
    have low : Bottom T ((k:ℂ)/n) := by
      intro v hv
      obtain ⟨r,rfl⟩ := all v hv
      rw [Complex.add_re,show (r:ℂ)/n = ((r:ℝ)/n : ℝ) by push_cast; rfl,Complex.ofReal_re]
      exact le_add_of_nonneg_right (by positivity)
    obtain ⟨x,m,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
    let u : Sample (t^i) n :=
      {carrier := M,twist := T,simple := ir,w := _,low := low,x := x,mem := m,ne := nx}
    obtain ⟨f,hf⟩ := one_twist hx pn p s u
    have a : f s.x ∈ u.twist.weight s.w := by
      rw [weight_iff,← hf,s.twist.L0_weight _ _ s.mem,map_smul]
    have ne : f s.x ≠ 0 := fun h => s.ne (f.injective (h.trans (map_zero f).symm))
    obtain ⟨r,h⟩ := all s.w (fun h => ne (h.le a))
    exact ⟨k+r,by omega,by rw [h,Nat.cast_add,add_div]⟩
  refine ⟨cy.1,cy.2.1,?_,?_⟩
  · intro i pi lt s
    obtain ⟨k,hk,h⟩ := read i pi lt s
    rw [h,show (k:ℂ)/n = ((k:ℝ)/n : ℝ) by push_cast; rfl,Complex.ofReal_re]
    positivity
  · have h := read 1 one_pos cy.1
    rw [pow_one] at h
    intro s
    obtain ⟨k,_,v⟩ := h s
    exact ⟨k,v⟩

/-- Additional data supplied for reflection (fusion and rank-one
extension data can be instantiated separately). -/
abbrev Data := ∀ (n : ℕ) [NeZero n] (U : Obj), (Label n → LWModule U.V) → Prop

def SplitTheory (D : Data) : Prop :=
  ∀ (X : Obj) (t : Aut X.V) (n : ℕ) [NeZero n], Good X → AdmissibleTurn X t n →
    ∃ L : Label n → LWModule (fixedTheory t),
      Nonempty (Family X (pack (fixedTheory t)) L t) ∧
      (∀ s : Sample t n, ∃ j, (L (1,j)).isMod.weight s.w ≠ ⊥) ∧
      (∀ i : ℕ, 0 < i → i < n → Nonempty (LiftRow X t n i (L (i,0)))) ∧ D n (pack (fixedTheory t)) L

def Reflection (D : Data) : Prop :=
  ∀ (n : ℕ) [NeZero n] (U : Obj) (L : Label n → LWModule U.V),
    1 < n → D n U L → U.quiet →
      (∃ j, (L (1,j)).isMod.weight (1-1/(n:ℂ)) ≠ ⊥) → Mirror U L

variable {D : Data}

theorem refines (pt : PrimeTheory) (st : SplitTheory D) : Refines24 := by
  rintro x y n _ ⟨X,Y,hx,hy,rfl,rfl,t,e,cy⟩
  let : NeZero n := ⟨by have := cy.1;omega⟩
  have adm := admissible hx cy
  obtain ⟨L,⟨A⟩,_,rows,_⟩ := st X t n hx adm
  exact A.chain pt hx hy ⟨_,axis_cyclic (A.atD 1 (one_dvd n)).copy adm rows⟩ cy

private theorem quiet_base {U X : Obj} (i : Inclusion U.V X.V) (q : X.quiet) : U.quiet := by
  apply bot_unique
  intro x hx
  have m := i.grade 1 hx
  rw [show X.V.grading 1 = ⊥ from q,Submodule.mem_bot,← map_zero i.f] at m
  exact i.inj m

theorem mirrored (st : SplitTheory D) (mirror : Reflection D) [NeZero n]
    (hx : Good X) (adm : AdmissibleTurn X t n) (q : (pack (fixedTheory t)).quiet)
    (wt : ∀ s : Sample t n, s.w = 1-1/(n:ℂ)) :
    ∃ (L : Label n → LWModule (fixedTheory t)) (A : Family X (pack (fixedTheory t)) L t),
      Mirror (pack (fixedTheory t)) L ∧
      Cyclic n (g := t) (A.atD 1 (one_dvd n)).copy.j := by
  obtain ⟨L,⟨A⟩,read,rows,data⟩ := st X t n hx adm
  have live : Nonempty (Sample t n) := by
    rw [← pow_one t]
    exact ⟨(rows 1 zero_lt_one adm.1).some.s⟩
  obtain ⟨s⟩ := live
  exact ⟨L,A,mirror n _ _ adm.1 data q (wt s ▸ read s),axis_cyclic _ adm rows⟩

/-- The first prime neighbor is the move for any prescribed generator
having the fixed algebra of the corresponding power. -/
theorem first_neighbor [NeZero n] {L : Label n → LWModule U.V}
    (A : Family X U L t) (pt : PrimeTheory) (hx : Good X) (hy : Good Y)
    {p d : ℕ} (hp : p.Prime) (hd : d*p = n)
    {g : Aut X.V} {e : ExtendsFixed g Y.V} (cy : Cyclic p e)
    (fx : ∀ x, g x = x ↔ (t^d) x = x) :
    ∀ h : d ∣ n, point (A.atD d h).X = point Y := by
  intro h
  let : NeZero p := ⟨hp.ne_zero⟩
  have k : p ∣ n := ⟨d,by rw [mul_comm,hd]⟩
  have eq : n/p = d := Nat.div_eq_of_eq_mul_left hp.pos hd.symm
  obtain ⟨C⟩ := A.first d p h hd hp
  have f (x) : g x = x ↔ Supported A.src (H n d) x := by
    rw [fx,A.powers]
    have test (i : H n n) : i.val ∈ H n d ↔ (d:ZMod n)*i.val.2 = 0 := by
      have z := source.mp i.property
      have v := first_kernel k (j := i.val.2)
      rw [eq] at v
      simpa only [mem_H,z] using v
    simp only [Supported,test,ne_eq]
  obtain ⟨Z,hz,eq,_,cz⟩ := C.prescribed pt A.dis hp hx (A.atD d h).good
    (cuts (dvd_refl n) hd).2 g cy.2.1 f
  exact eq.symm.trans (one_turn hx hz hy cz cy)

theorem leech_prime (pt : PrimeTheory) (st : SplitTheory D) (mirror : Reflection D) :
    LeechPrime := by
  intro p y hp ne edge q
  have odd := hp.odd_of_ne_two ne
  let : NeZero (2*p) := ⟨by have := hp.pos;omega⟩
  obtain ⟨Y,hy,rfl,g,e,cy⟩ := concrete_source (X := pack leechVOA) edge
  change Aut leechVOA at g
  obtain ⟨h,j,comm,oh,_,cj,_,_,⟨w,_,J,_⟩,wt⟩ :=
    Quartic.mixed_ready hy (quiet_iff.mp q) cy hp odd
  have pg : g^p = 1 := by rw [← cy.2.1,pow_orderOf_eq_one]
  have ph : h^2 = 1 := by rw [← oh,pow_orderOf_eq_one]
  have adm := Quartic.mixed_admissible cy (quiet_iff.mp q) odd comm oh
    (fun _ hx => order_two_negates j VnatVOA_grading_one (by rw [← pow_two,ph]) hx)
  obtain ⟨L,A,M,_⟩ := mirrored st mirror leech_good adm
    (quiet_base (U := pack (fixedTheory (g*h))) (X := pack VnatVOA) J.j VnatVOA_grading_one) wt
  have gfix (x) : g x = x ↔ ((g*h)^2) x = x := by
    rw [comm.mul_pow,ph,mul_one]
    refine ⟨fun h => aut_fixed_power h _,fun h => ?_⟩
    obtain ⟨k,hk⟩ := odd
    have u : (g^2)^(k+1) = g := by
      rw [← pow_mul,show 2*(k+1) = p+1 by omega,pow_succ,pg,one_mul]
    simpa only [u] using aut_fixed_power h (k+1)
  have inv : (g*h)^p = h := by
    obtain ⟨k,hk⟩ := odd
    rw [comm.mul_pow,pg,one_mul,hk,pow_succ,pow_mul,ph,one_pow,one_mul]
  have d := dvd_mul_right 2 p
  have left := first_neighbor A pt leech_good hy hp rfl cy gfix d
  have right := first_neighbor A pt leech_good moon_good Nat.prime_two (mul_comm p 2) cj
    (fun _ => by rw [inv]) (dvd_mul_left p 2)
  have mid := A.mirror_points 2 d adm.1 (mixed_sum odd) M
  exact left.symm.trans (mid.trans ((A.same_index _ _ (Nat.mul_div_cancel_left p (by decide : 0 < 2))).trans right))

#print axioms admissible
#print axioms refines
#print axioms first_neighbor
#print axioms leech_prime
end MonsterRoute.Canonical.Subdivision
