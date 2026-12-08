import CurrentReading
import ChangeGenerator

/-! The original symmetry and its powers detect returns of currents.
Nonprimitive sectors may retain only part of the integral space. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Fractional Products
open Involutions Quartic Heat
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Obj} {N : ℕ}
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A} {g : Aut V}

variable {B : Type} [AddCommGroup B] [Module ℂ B] {W : VertexOperatorAlgebra B}

theorem sector_reads (pos : 0 < N) (per : g^N = 1)
    (sr : StronglyRational V) (hol : Holomorphic V)
    {i : ℕ} {e : ExtendsFixed g W} {z : Aut W} {r : ℂ} (sec : Sector N i e z r)
    {y} (hy : y ∈ W.grading 1) (hz : z y = r • y) (ny : y ≠ 0) :
    reads_current (g^i) N := by
  obtain ⟨M,ad,mo,T,p,ir,⟨a,_,occ,all⟩,inter,_,inj,_⟩ := sec
  have low : Bottom T ((a:ℂ)/N) := by
    intro v hv
    obtain ⟨k,rfl⟩ := all v hv
    rw [Complex.add_re,show (k:ℂ)/N = ((k:ℝ)/N : ℝ) by push_cast; rfl,Complex.ofReal_re]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot occ
  let s : Sample (g^i) N :=
    {carrier := M, twist := T, simple := ir, w := _, low := low, x := x, mem := hx, ne := nz}
  apply current_complete s pos (by rw [← pow_mul,mul_comm,pow_mul,per,one_pow]) sr hol all
  have h : p y ∈ T.weight 1 := by
    rw [Fractional.weight_iff]
    have t := inter (fixedTheory g).conformalVector 1 y
    rw [e.conformal,mul_one] at t
    have v : W.smul W.conformalVector 1 y = (1:ℂ) • y := by
      have l := W.L_zero_grading _ hy
      rw [Int.cast_one] at l
      exact l
    rw [v,map_smul] at t
    exact t.symm
  intro bad
  change T.weight 1 = ⊥ at bad
  rw [bad,Submodule.mem_bot] at h
  exact ny (inj y hz h)

theorem cover_currents (h : Good X) (q : X.quiet) {a : Aut X.V}
    {e : ExtendsFixed a Y.V} (pos : 0 < N) (ord : orderOf a = N)
    {z : Aut Y.V} {b : ℂ} (pr : IsPrimitiveRoot b N) (oz : orderOf z = N)
    (fix : ∀ x, z x = x ↔ x ∈ LinearMap.range e.f)
    (sec : ∀ i : ℕ, 0 < i → i < N → Sector N i e z (b^i))
    (S : Submodule ℂ Y.A)
    (inc : ∀ i, 0 < i → i < N → reads_current (a^i) N → part z (b^i) ≤ S) :
    Y.V.grading 1 ≤ S := by
  have per : z^N = 1 := oz ▸ pow_orderOf_eq_one z
  have inside : ∀ u, (forgetFixed z).f u ∈ LinearMap.range e.f :=
    fun u => (fix _).mp (u.property _ (Subgroup.mem_zpowers _))
  let rev := (forgetFixed a).comp (e.factor (forgetFixed z) inside)
  intro y hy
  let f := piHom Y.V 1
  have top := phases pos pr per (S.comap f) (by
    intro j x hx
    let i := j % N
    have lt : i < N := Nat.mod_lt j pos
    have hz : z (f x) = b^i • f x := by
      rw [mem,pow_eq_pow_mod j pr.pow_eq_one] at hx
      unfold f
      rw [Aut.map_piHom,hx,map_smul]
    have w : f x ∈ Y.V.grading 1 := piHom_mem _ _ _
    change f x ∈ S
    by_cases ne : f x = 0
    · rw [ne]; exact S.zero_mem
    by_cases t : i = 0
    · rw [t,pow_zero,one_smul] at hz
      exact (fixed_survives rev w ne hz q).elim
    have go := sector_reads pos (show a^N = 1 from ord ▸ pow_orderOf_eq_one a) h.2.1 h.2.2
      (sec i (by omega) lt) w hz ne
    exact inc i (by omega) lt go (mem.mpr hz))
  have t : piHom Y.V 1 y ∈ S := (show y ∈ S.comap f by rw [top]; trivial)
  rwa [piHom_of_mem Y.V hy] at t

theorem power_necessary (h : Good X) (q : X.quiet) {a : Aut X.V}
    {e : ExtendsFixed a Y.V} (cy : Cyclic N e) (live : ¬ Y.quiet) :
    ∃ i, 0 < i ∧ i < N ∧ reads_current (a^i) N := by
  obtain ⟨pn,ord,z,b,pr,oz,fix,sec⟩ := cy
  have pos : 0 < N := by omega
  by_contra bad
  exact live (eq_bot_iff.mpr (cover_currents h q pos ord pr oz fix sec ⊥
    (fun i hi lt t => (bad ⟨i,hi,lt,t⟩).elim)))

theorem generator_sufficient (h : Good X) {a : Aut X.V} {e : ExtendsFixed a Y.V}
    (cy : Cyclic N e) {i : ℕ} (unit : i.Coprime N) (test : reads_current (a^i) N) :
    ¬ Y.quiet := by
  obtain ⟨_,c⟩ := change_generator unit cy
  exact current_survives h (Y := Y) c test

theorem prime_readings (h : Good X) (q : X.quiet) {a : Aut X.V} {e : ExtendsFixed a Y.V}
    (cy : Cyclic N e) (prime : N.Prime) :
    ¬ Y.quiet ↔ ∃ i, 0 < i ∧ i < N ∧ reads_current (a^i) N := by
  refine ⟨power_necessary h q cy,?_⟩
  rintro ⟨i,hi,lt,test⟩
  have unit := prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hi lt)
  exact generator_sufficient h cy unit.symm test

#print axioms power_necessary
#print axioms generator_sufficient
#print axioms prime_readings
#check prime_readings
end MonsterRoute.Canonical
