import MixedRoute
import FullPeriod

/-! Odd Leech turns. The full-period block, strict energy bound and
signed fifth shell moment restrict the period to nine candidates.
Every one has the smallest possible positive excess above weight one. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic.OddOrders
open VOA VOA.Moonshine AutMonster Products Lifts Fractional Reflection
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000

def orders : List ℕ := [3,5,7,9,13,15,21,25,33]

/-- Each entry d in a block list denotes one complete set of
primitive d-th roots. These are necessary possibilities only. -/
def candidates : List (ℕ × List ℕ) :=
  [(3,List.replicate 12 3), (5,List.replicate 6 5), (7,List.replicate 4 7),
   (9,[3,3,3,9,9,9]), (13,[13,13]), (15,[3,3,3,3,15,15]),
   (21,[7,7,21]), (25,[5,25]), (33,[3,3,33])]

def test (ds : List ℕ) : Bool :=
  let n := common ds
  let e := energy n (ds.flatMap (block n))
  let a := e / (4*n)
  !ds.contains n || e % (4*n) != 0 || decide (a ≤ n) ||
    (a == n+1 && (orders.contains n && candidates.contains (n,ds))) ||
    decide (PeriodSearch.oddScore ds 1 + PeriodSearch.oddScore ds 2 ≠ 0)

def walk : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, left, ds => left == 0 && test ds
  | fuel+1, lo, left, ds =>
    if left == 0 then test ds
    else ((choices lo left).filter (fun d => d%2 == 1)).all fun d => walk fuel d (left-width d) (ds ++ [d])

theorem sound (fuel lo : ℕ) (pre rest : List ℕ)
    (sorted : rest.Pairwise (· ≤ ·)) (large : ∀ d ∈ rest, lo ≤ d ∧ 1 < d)
    (odd : ∀ d ∈ rest, d%2 = 1) (small : size rest ≤ 24) (time : size rest ≤ fuel)
    (h : walk fuel lo (size rest) pre = true) :
    test (pre ++ rest) = true := by
  induction fuel generalizing lo pre rest with
  | zero =>
    cases rest with
    | nil => simpa [walk,size] using h
    | cons d ds =>
      have t := width_positive (large d List.mem_cons_self).2
      change width d + size ds ≤ 0 at time
      omega
  | succ fuel ih =>
    cases rest with
    | nil => simpa [walk,size] using h
    | cons d ds =>
      obtain ⟨bound,pos⟩ := large d List.mem_cons_self
      have eq : size (d::ds) = width d + size ds := rfl
      rw [eq] at small time h
      have t := width_positive pos
      have m : d ∈ pool := in_pool pos (by
        rw [← residues_size]
        change width d ≤ 24
        omega)
      have z : (width d + size ds == 0) = false := by simp; omega
      simp only [walk,z,Bool.false_eq_true,↓reduceIte] at h
      have v := List.all_eq_true.mp h d (by simp [choices,m,bound,odd d List.mem_cons_self])
      rw [Nat.add_sub_cancel_left] at v
      obtain ⟨a,b⟩ := List.pairwise_cons.mp sorted
      simpa using ih d (pre ++ [d]) ds b
        (fun x hx => ⟨a x hx,(large x (List.mem_cons_of_mem _ hx)).2⟩)
        (fun x hx => odd x (List.mem_cons_of_mem _ hx)) (by omega) (by omega) v

#print axioms sound

set_option maxHeartbeats 120000000 in
theorem checked : walk 24 2 24 [] = true := by decide +kernel

#print axioms checked

private theorem odd_divisor {n d : ℕ} (odd : Odd n) (dv : d ∣ n) : d%2 = 1 := by
  obtain ⟨k,hk⟩ := odd
  by_contra h
  have t : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
  have := t.trans dv
  omega

variable {Y : Obj} {g h : Aut leechVOA} {n : ℕ} {e : ExtendsFixed g Y.V}

theorem classify (cy : Cyclic n e) (quiet : Y.quiet) (odd : Odd n)
    (F : Frame leechVOA) (r : Axis → ℕ)
    (ph : ∀ i, 0 < r i ∧ r i < n ∧ (F.b i).val ∈ g.twistedEigenspace n (r i))
    {a : ℕ} (b : Balance n a r) :
    a = n+1 ∧ n ∈ orders ∧ ∃ ds, (n,ds) ∈ candidates ∧ angles r = pieces n ds := by
  have pn := lt_trans zero_lt_one cy.1
  have free := free_of_quiet e quiet
  obtain ⟨ds,eq,sorted,good,sz,per⟩ := whole_spectrum pn cy.2.1 free F r ph
  have div := fun d h => (good d h).2
  have od := fun d h => odd_divisor odd (div d h)
  have pass : test ds = true :=
    sound 24 2 [] ds sorted (fun d h => ⟨(good d h).1,(good d h).1⟩) od
      sz.le sz.le (by rw [sz]; exact checked)
  obtain ⟨lo,_,_,_,i,one⟩ := bounds cy quiet F r ph b
  have at_block (j) : periodAt n (r j) ∈ ds := by
    have m : r j ∈ angles r := Multiset.mem_map.mpr ⟨j,by simp,rfl⟩
    rw [eq] at m
    obtain ⟨d,hd,t⟩ := List.mem_flatMap.mp (show r j ∈ ds.flatMap (block n) from m)
    rwa [((mem_block pn (div d hd) _).mp t).2]
  have full : n ∈ ds := by
    have m := at_block i
    rw [one,periodAt,pow_one,← (Fractional.primitive pn).eq_orderOf] at m
    exact m
  have no4 (j) : periodAt n (r j) ≠ 4 := by
    have := od _ (at_block j)
    omega
  have z := signed_cancel_square pn free F r (fun j => (ph j).2.2) no4
  have zero : PeriodSearch.oddScore ds 1 + PeriodSearch.oddScore ds 2 = 0 := by
    have t : (PeriodSearch.oddScore ds 1 : ℂ) + (PeriodSearch.oddScore ds 2 : ℂ) = 0 := by
      rw [odd_eq pn div eq,odd_eq pn div eq,← mul_add,z,mul_zero]
    exact_mod_cast t
  have en := energy_eq (fun j => (ph j).2.1) b (xs := ds.flatMap (block n)) eq
  have pos : 0 < 4*n := by omega
  have result : a = n+1 ∧ n ∈ orders ∧ (n,ds) ∈ candidates := by
    simpa [test,per,en,Nat.mul_div_cancel_left _ pos,full,not_le_of_gt lo,zero] using pass
  exact ⟨result.1,result.2.1,ds,result.2.2,eq⟩

#print axioms classify

theorem odd_energy (cy : Cyclic n e) (quiet : Y.quiet) (odd : Odd n) :
    n ∈ orders ∧ ∀ s : Sample g n, s.w = 1 + 1/(n:ℂ) := by
  obtain ⟨F,r,a,ph,_,b,_⟩ := leech_spectrum cy quiet
  obtain ⟨rfl,mem,_⟩ := classify cy quiet odd F r ph b
  have pn := lt_trans zero_lt_one cy.1
  have per : g^n = 1 := by rw [← cy.2.1,pow_orderOf_eq_one]
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pn.ne'
  refine ⟨mem,fun s => ?_⟩
  have en := energy_formula s.twist F pn per leech_good.2.1 leech_good.2.2
    leechVOA_centralCharge r ph s.low (fun q => s.ne (q.le s.mem))
  have bal : 4*(n:ℂ)*((n+1:ℕ):ℂ) = ∑ i, (r i:ℂ)*(n-r i) := by
    unfold Balance at b
    exact_mod_cast b
  rw [en,← bal,Nat.cast_add,Nat.cast_one]
  field_simp

theorem odd_mixed_weight (quiet : Y.quiet) (cy : Cyclic n e) (odd : Odd n)
    (per : (g*h)^(2*n) = 1) (neg : ∀ x ∈ leechVOA.grading 1, h x = -x)
    (s : Sample (g*h) (2*n)) : s.w = 1 - 1/((2*n:ℕ):ℂ) := by
  obtain ⟨F,r,a,ph,_,b,_⟩ := leech_spectrum cy quiet
  have pn := lt_trans zero_lt_one cy.1
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pn.ne'
  rw [mixed_weight pn odd per neg F r ph b s,(classify cy quiet odd F r ph b).1]
  push_cast
  field_simp
  ring

theorem odd_ready (hy : Good Y) (quiet : Y.quiet) (cy : Cyclic n e)
    (odd : Odd n) :
    ∃ (h : Aut leechVOA) (j : ExtendsFixed h VnatVOA), Commute g h ∧ orderOf h = 2 ∧
      (∀ a, image h a = -a) ∧ Cyclic 2 j ∧ orderOf (g*h) = 2*n ∧
      (∃ z : Aut Y.V, orderOf z = 2*n ∧
        ∃ I : FixedCopy (fixedTheory (g*h)) z, overBase (X := pack leechVOA) e I) ∧
      (∃ w : Aut VnatVOA, orderOf w = 2*n ∧
        ∃ J : FixedCopy (fixedTheory (g*h)) w, overBase (X := pack leechVOA) (Y := pack VnatVOA) j J) ∧
      ∀ s : Sample (g*h) (2*n), s.w = 1 - 1/((2*n:ℕ):ℂ) := by
  obtain ⟨h,c,oh,inv⟩ := commuting_inversion (free_of_quiet e quiet)
  obtain ⟨j,cj⟩ := inversion_move oh inv
  have cop := odd.coprime_two_right
  have p : (orderOf g).Coprime (orderOf h) := by rwa [cy.2.1,oh]
  have ord : orderOf (g*h) = 2*n := by
    rw [c.orderOf_mul_eq_mul_orderOf_of_coprime p,cy.2.1,oh,mul_comm]
  refine ⟨h,j,c,oh,inv,cj,ord,?_,?_,?_⟩
  · rw [mul_comm 2 n]
    exact common_copy_over leech_good hy cy c oh (by decide) cop
  · rw [c.eq]
    exact common_copy_over leech_good moon_good cj c.symm cy.2.1 cy.1 cop.symm
  · have sq : h*h = 1 := by rw [← pow_two,← oh,pow_orderOf_eq_one]
    exact odd_mixed_weight quiet cy odd (by rw [← ord,pow_orderOf_eq_one])
      (fun _ hx => order_two_negates j VnatVOA_grading_one sq hx)


/-- One pair of placements suffices at every odd order. -/
theorem odd_at_two {z : Aut Y.V} {w : Aut VnatVOA}
    (hy : Good Y) (quiet : Y.quiet) (cy : Cyclic (orderOf g) e)
    (odd : Odd (orderOf g)) (s : Sample g (orderOf g))
    (oh : orderOf h = 2) (inv : ∀ a, image h a = -a) (ot : orderOf (g*h) = 2*orderOf g)
    (oz : orderOf z = 2*orderOf g) (ow : orderOf w = 2*orderOf g)
    {I : FixedCopy (fixedTheory (g*h)) z} {J : FixedCopy (fixedTheory (g*h)) w}
    (input : MixedInput I J (2*orderOf g)) : atTwo s :=
  mixed_at_two_of_one hy quiet cy odd s ((odd_energy cy quiet odd).2 s) oh inv ot oz ow input

#print axioms odd_at_two
#print axioms odd_energy
#print axioms odd_mixed_weight
#print axioms odd_ready
#check odd_ready
end MonsterRoute.Canonical.Quartic.OddOrders
end
