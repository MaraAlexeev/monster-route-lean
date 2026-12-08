import OddOrbifold

/-! At odd prime order the standard cyclic construction supplies even
the frame witness without a pre-existing edge. Every nontrivial power
twist has weight 1+1/p. In particular, for order three both nontrivial
rows start at 4/3 and the mixed order-six generator starts at 5/6. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine AutMonster Products Fractional Lifts
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {g : Aut leechVOA} {p : ℕ}

theorem frame_free (pn : 0 < orderOf g) (h : FrameCondition g) : FreeCurrents g := by
  obtain ⟨_,F,r,_,_,ph,_⟩ := h
  let f := (avg g (orderOf g) 1).comp (leechVOA.grading 1).subtype
  have zero : f = 0 := by
    apply F.b.ext
    intro i
    obtain ⟨pi,lt,m⟩ := ph i
    rw [← phase_eq] at m
    have pr := Fractional.primitive pn
    exact avg_other (one_pow _) one_ne_zero
      (by rw [← pow_mul,mul_comm,pow_mul,pr.pow_eq_one,one_pow])
      (pr.pow_ne_one_of_pos_of_lt pi.ne' lt) m
  intro x hx held
  exact (avg_self pn one_ne_zero (fixed.mpr held)).symm.trans (LinearMap.congr_fun zero ⟨x,hx⟩)

/- Count the primitive eigenangles before assuming any integrality
of the ground weight. This is the sum used in PrimeEnergy. -/
private theorem sum_quadratic (p : ℤ) (n : ℕ) :
    6 * ∑ i ∈ Finset.range n, ((i:ℤ)+1)*(p-(i+1)) = (n:ℤ)*(n+1)*(3*p-2*n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih,Nat.cast_succ]
    ring


theorem prime_sample_weight (hp : p.Prime) (per : g^p = 1) (free : FreeCurrents g)
    (s : Sample g p) : s.w = ((p+1:ℕ):ℂ)/p := by
  obtain ⟨G⟩ := leech_frame
  obtain ⟨F,r,ph⟩ := eigenframe G hp.pos per free
  have h (i) := And.intro (ph i).1 (ph i).2.1
  obtain ⟨z,tr⟩ := phase_trace F r ph
  have m := equal_mult hp r h tr
  have count := collect r h (fun _ => (1:ℤ))
  simp only [mul_one,m,Finset.sum_const,Finset.card_univ,Axis,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_sub hp.one_lt.le,Nat.cast_one,mul_one] at count
  have cost : 4*(p:ℤ)*(p+1) = ∑ i, (r i:ℤ)*(p-r i) := by
    rw [collect r h (fun j => (j:ℤ)*((p:ℤ)-j))]
    simp_rw [m]
    rw [← Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun i => ((i+1:ℕ):ℤ)*((p:ℤ)-((i+1:ℕ):ℤ)))]
    simp only [Nat.cast_add,Nat.cast_one]
    have q := sum_quadratic p (p-1)
    rw [Nat.cast_sub hp.one_lt.le,Nat.cast_one] at q
    norm_num at count
    apply mul_left_cancel₀ (by norm_num : (6:ℤ) ≠ 0)
    linear_combination z*q + (p:ℤ)*(p+1)*count
  have eq : 4*(p:ℂ)*(p+1) = ∑ i, (r i:ℂ)*(p-r i) := by exact_mod_cast cost
  have nz : (p:ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  rw [energy_formula s.twist F hp.pos per leech_good.2.1 leech_good.2.2 leechVOA_centralCharge
    r ph s.low (fun e => s.ne (e.le s.mem)),← eq]
  push_cast
  field_simp

theorem prime_power_free (hp : p.Prime) (per : g^p = 1) (free : FreeCurrents g)
    (i : ℕ) (pi : 0 < i) (lt : i < p) : FreeCurrents (g^i) := by
  have cop : i.Coprime p := (hp.coprime_iff_not_dvd.mpr
    (fun d => (not_le_of_gt lt) (Nat.le_of_dvd pi d))).symm
  obtain ⟨k,hk⟩ := undo_unit hp.one_lt cop per
  exact fun x hx held => free _ hx (hk ▸ aut_fixed_power held k)

theorem prime_admissible (hp : p.Prime) (ord : orderOf g = p) (free : FreeCurrents g) :
    AdmissibleTurn (pack leechVOA) g p := by
  have per : g^p = 1 := by rw [← ord,pow_orderOf_eq_one]
  exact ⟨hp.one_lt,ord,fun i pi lt => free_positive hp.pos
    (by rw [← pow_mul,mul_comm,pow_mul,per,one_pow]) (prime_power_free hp per free i pi lt),
    fun s => ⟨p+1,prime_sample_weight hp per free s⟩⟩

theorem prime_quiet {Y : Obj} {e : ExtendsFixed g Y.V}
    (hp : p.Prime) (free : FreeCurrents g) (cy : Cyclic p e) : Y.quiet := by
  obtain ⟨_,ord,z,a,pr,oz,fix,sec⟩ := cy
  have per : g^p = 1 := by rw [← ord,pow_orderOf_eq_one]
  have pz : z^p = 1 := by rw [← oz,pow_orderOf_eq_one]
  apply bot_unique
  intro y hy
  rw [Submodule.mem_bot,← avg_total hp.pos pr z y]
  apply Finset.sum_eq_zero
  intro i hi
  let x := avg z p (a^i) y
  have grade : x ∈ Y.V.grading 1 := avg_grade hy _ _ _
  have m : x ∈ part z (a^i) := avg_mem pz (pow_ne_zero _ (pr.ne_zero hp.pos.ne'))
    (by rw [← pow_mul,mul_comm,pow_mul,pr.pow_eq_one,one_pow]) y
  by_cases zero : i = 0
  · have h : z x = x := fixed.mp (by simpa only [zero,pow_zero] using m)
    obtain ⟨u,hu⟩ := (fix _).mp h
    have g1 : u ∈ (fixedTheory g).grading 1 := by
      rw [VOA.Deform.grading_eq_L_zero_eigenspace,Module.End.mem_eigenspace_iff]
      apply e.inj
      rw [e.hom.map_L e.conformal,map_smul,hu,Y.V.L_zero_grading _ grade]
    have t := free u.val g1 (u.property _ (Subgroup.mem_zpowers _))
    exact hu.symm.trans ((congrArg e.f (show u = 0 from Subtype.ext t)).trans (map_zero e.f))
  have pi := Nat.pos_of_ne_zero zero
  have lt := Finset.mem_range.mp hi
  obtain ⟨M,ad,mo,T,f,ir,⟨k,_,live,all⟩,act,_,inj,_⟩ := sec i pi lt
  apply inj x (mem.mp m)
  have low : Bottom T ((k:ℂ)/p) := by
    intro v hv
    obtain ⟨r,rfl⟩ := all v hv
    rw [Complex.add_re,show (r:ℂ)/p = ((r:ℝ)/p : ℝ) by push_cast; rfl,Complex.ofReal_re]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨u,hu,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
  let s : Sample (g^i) p := {
    carrier := M, twist := T, simple := ir, w := _, low := low, x := u, mem := hu, ne := ne }
  have one : f x ∈ T.weight 1 := by
    rw [weight_iff]
    have t := act (fixedTheory g).conformalVector 1 x
    rw [e.conformal,mul_one] at t
    have h : Y.V.smul Y.V.conformalVector 1 x = x := by
      have v := Y.V.L_zero_grading x grade
      rw [Int.cast_one,one_smul] at v
      exact v
    rw [h] at t
    rw [one_smul]
    exact t.symm
  by_contra nz
  have h := s.low 1 (fun e => nz (e.le one))
  rw [prime_sample_weight hp (by rw [← pow_mul,mul_comm,pow_mul,per,one_pow])
    (prime_power_free hp per free i pi lt) s,
    show ((p+1:ℕ):ℂ)/p = (((p:ℝ)+1)/p : ℝ) by push_cast; rfl,Complex.ofReal_re,Complex.one_re] at h
  have pp : (0:ℝ) < p := by exact_mod_cast hp.pos
  linarith [(div_le_iff₀ pp).mp h]

theorem transport_first {X Y Z : Obj} {t : Aut X.V} {s : Sample t p}
    (use : usesFirst s.twist Y) (iso : Iso Y Z) : usesFirst s.twist Z := by
  obtain ⟨z,a,⟨D⟩⟩ := use
  obtain ⟨j,bij⟩ := iso
  let k := j.inverse bij
  have back (x) : k.f (j.f x) = x := (LinearEquiv.ofBijective j.f bij).symm_apply_apply _
  let w := j.push bij z
  let I : FixedCopy (fixedTheory t) w :=
    ⟨j.comp D.base.j,fun y => by
      obtain ⟨x,rfl⟩ := bij.2 y
      change j.push bij z (j.f x) = _ ↔ _
      rw [j.push_apply,j.inj.eq_iff,D.base.range]
      exact ⟨fun ⟨u,e⟩ => ⟨u,congrArg j.f e⟩,fun ⟨u,e⟩ => ⟨u,j.inj e⟩⟩⟩
  refine ⟨w,a,⟨⟨D.hn,?_,D.primitive,I,D.p.comp k.f,?_,?_,?_,?_,?_⟩⟩⟩
  · change (j.pushHom bij z)^p = 1
    rw [← map_pow,D.period,map_one]
  · rintro u i x
    obtain ⟨y,rfl⟩ := bij.2 x
    change D.p (k.f (Z.V.smul (j.f (D.base.j.f u)) i (j.f y))) = firstModes s.twist u i (D.p (k.f (j.f y)))
    rw [← j.hom.map_smul,back,back,D.intertwine]
  · intro x
    obtain ⟨y,rfl⟩ := bij.2 x
    change D.p (k.f (j.push bij z (j.f y))) = a • D.p (k.f (j.f y))
    rw [j.push_apply,back,back,D.eigen]
  · intro x hx h
    obtain ⟨y,rfl⟩ := bij.2 x
    have e := mem.mp hx
    change j.push bij z (j.f y) = _ at e
    rw [j.push_apply,← map_smul,j.inj.eq_iff] at e
    rw [LinearMap.comp_apply,back] at h
    rw [D.inj _ (mem.mpr e) h,map_zero]
  · obtain ⟨y,hy,h⟩ := D.live
    exact ⟨j.f y,mem.mpr (by change j.push bij z (j.f y) = _; rw [j.push_apply,mem.mp hy,map_smul]),
      by rwa [LinearMap.comp_apply,back]⟩
  · rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr (j.inverse_bijective bij).2,
      Submodule.map_top,D.range]

theorem prime_frame_witness (construct : CyclicConstructionAt (pack leechVOA) (orderOf g))
    (mixed : CyclicConstructionAt (pack leechVOA) (2*orderOf g)) (hp : (orderOf g).Prime)
    (odd : Odd (orderOf g)) (h : FrameCondition g) :
    ∃ h : Aut leechVOA, SameLatticeTurn (action g) (action h) ∧
      ∃ s : Sample h (orderOf h), usesFirst s.twist (pack VnatVOA) := by
  have free := frame_free hp.pos h
  obtain ⟨Z,hz,j,z,a,L,_⟩ := construct _
    (prime_admissible hp rfl free)
  have iso := same.mp (odd_recognized_at mixed odd Z hz (prime_quiet hp free L.cy) j L.cy)
  obtain ⟨s,use⟩ := first_sample (Y := Z) L.cy
  exact ⟨g,⟨1,by simp,1,fun _ _ => rfl,by simp⟩,s,transport_first (X := pack leechVOA) use iso⟩

theorem three_frame_witness (base : CyclicConstructionAt (pack leechVOA) 3)
    (mixed : CyclicConstructionAt (pack leechVOA) 6) (ord : orderOf g = 3)
    (h : FrameCondition g) :
    ∃ k : Aut leechVOA, SameLatticeTurn (action g) (action k) ∧
      ∃ s : Sample k (orderOf k), usesFirst s.twist (pack VnatVOA) :=
  prime_frame_witness (by rw [ord]; exact base) (by rw [ord]; exact mixed)
    (by rw [ord]; decide) (by rw [ord]; exact ⟨1,rfl⟩) h

#print axioms prime_sample_weight
#print axioms three_frame_witness
#print axioms prime_quiet
#print axioms prime_frame_witness
end MonsterRoute.Canonical.Quartic
