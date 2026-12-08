import PowerReadings

/-! A return to Leech must detect a full period on the currents.
This gives a condition even when some sectors are not primitive. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Fractional Products
open Involutions Quartic Heat
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Obj} {N : ℕ}
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A} {g : Aut V}

open VOA.LatGen VOA.AffineGeneral.LatticeLie HeisenbergN Lifts

theorem current_injective : Function.Injective (hSt leech) := by
  intro a b h
  by_contra bad
  let t := a-b
  have w := smul_hSt_zero_latStateGen leech leech_even leech_posDef a (vacuumN _) t
  rw [h,smul_hSt_zero_latStateGen leech leech_even leech_posDef] at w
  have eq : leech.form b t = leech.form a t :=
    Int.cast_injective (smul_left_injective ℂ (exp_ne t) w)
  have pos := leech_posDef t (sub_ne_zero.mpr bad)
  have zero : leech.form t t = 0 := by
    change leech.form (a-b) t = 0
    rw [map_sub leech.form,LinearMap.sub_apply,eq,sub_self]
  exact pos.ne' zero

theorem faithful_return {z : Aut Y.V} (j : Inclusion Y.V leechVOA) (bij : Function.Bijective j.f)
    (rev : ExtendsFixed z VnatVOA) (k : ℕ)
    (fix : ∀ x ∈ Y.V.grading 1, (z^k) x = x) : orderOf z ∣ k := by
  have free := free_of_quiet (rev.comp (j.backFixed bij z)) (quiet_iff.mp quiet_moon)
  rw [← j.push_order bij,orderOf_dvd_iff_pow_eq_one,period free,← map_pow]
  apply LinearEquiv.ext
  intro a
  apply current_injective
  change hSt leech (image ((j.push bij z)^k) a) = hSt leech a
  rw [← on_current]
  let y := (j.inverse bij).f (hSt leech a)
  have e : j.f y = hSt leech a := (LinearEquiv.ofBijective j.f bij).apply_symm_apply _
  have t := fix y ((j.inverse bij).grade 1 (hSt_mem_gradingLatGen leech a))
  have p : (j.push bij z)^k = j.push bij (z^k) := (map_pow (j.pushHom bij) z k).symm
  rw [p,← e,j.push_apply,t]

theorem reverse_copy {z : Aut Y.V} {e : ExtendsFixed g Y.V}
    (fix : ∀ x, z x = x ↔ x ∈ LinearMap.range e.f) : Nonempty (ExtendsFixed z V) := by
  have inside : ∀ u, (forgetFixed z).f u ∈ LinearMap.range e.f :=
    fun u => (fix _).mp (u.property _ (Subgroup.mem_zpowers _))
  exact ⟨(forgetFixed g).comp (e.factor (forgetFixed z) inside)⟩

theorem return_period {a : Aut VnatVOA} {e : ExtendsFixed a Y.V}
    (cy : Cyclic N e) (back : point Y = leechPoint)
    (k : ℕ) (test : ∀ i, 0 < i → i < N → reads_current (a^i) N → N ∣ i*k) : N ∣ k := by
  obtain ⟨j,bij⟩ := same.mp back
  obtain ⟨pn,ord,z,b,pr,oz,fix,sec⟩ := cy
  obtain ⟨rev⟩ := reverse_copy (Y := Y) (e := e) fix
  suffices orderOf z ∣ k by rwa [oz] at this
  apply faithful_return j bij rev
  let f := (z^k).toLinearEquiv.toLinearMap - LinearMap.id
  have inc : Y.V.grading 1 ≤ LinearMap.ker f := by
    apply cover_currents (Y := Y) moon_good (quiet_iff.mp quiet_moon) (by omega) ord pr oz fix sec
    intro i hi lt read x hx
    apply LinearMap.mem_ker.mpr
    change (z^k) x - x = 0
    obtain ⟨d,eq⟩ := test i hi lt read
    rw [Products.power hx,← pow_mul,eq,pow_mul,pr.pow_eq_one,one_pow,one_smul,sub_self]
  exact fun x hx => sub_eq_zero.mp (LinearMap.mem_ker.mp (inc hx))

theorem return_iff {a : Aut VnatVOA} {e : ExtendsFixed a Y.V} (hy : Good Y)
    (cy : Cyclic N e) : point Y = leechPoint ↔ ¬ Y.quiet := by
  refine ⟨fun eq q => not_quiet_leech (eq ▸ quiet_iff.mpr q),fun live => ?_⟩
  have step : Edge moonPoint N (point Y) := ⟨_,_,moon_good,hy,rfl,rfl,a,e,cy⟩
  have c := step.stays (second_edge.stays (first_edge.stays initial24))
  rcases classify_currents Y hy (c Y rfl hy.1) with ss|l|q
  · exact (quiet_blocks_ss step.order step.both.2 quiet_moon ss).elim
  · exact same.mpr l
  exact (live q).elim

#print axioms return_period
#check return_period
end MonsterRoute.Canonical
