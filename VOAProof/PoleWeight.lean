import ReadSlope
import ReadCharacter

/-! A reciprocal expansion can have any positive step r. Its leading
exponential t reads the twisted weight, including the case t = 0. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

open Offset Periods

def expansion (a f : disk 1) (t r : ℝ) : Prop :=
  0 < r ∧ constantCoeff f.val ≠ 0 ∧
    ∀ x : ℝ, 0 < x → analyticValue a (nome 1 x) =
      nome 1 x * (Real.exp (t * dual x) : ℂ) * analyticValue f (nome 1 (r * dual x))

theorem at_origin_value (f : disk 1) : analyticValue f 0 = constantCoeff f.val := by
  rw [analyticValue,tsum_eq_single 0]
  · simp
  intro n ne
  simp [zero_pow ne]

theorem analytic_point (f : disk 1) {x : ℝ} (hx : 0 < x) :
    AnalyticAt ℂ (analyticValue f) (nome 1 x) :=
  analytic_disk f (half_pos hx) _ (by rw [Metric.mem_ball,dist_zero_right]; exact radius_lt (by linarith))

theorem slope_cold (f : disk 1) (nz : constantCoeff f.val ≠ 0) :
    Tendsto (logSlope f) atTop (𝓝 0) := by
  have a : AnalyticAt ℂ (analyticValue f) 0 :=
    analytic_disk f one_pos _ (by rw [Metric.mem_ball,dist_self]; exact norm_pos_iff.mpr (nome_ne _ _))
  have q : Tendsto (nome 1) atTop (𝓝 0) := by
    unfold nome
    simpa [Function.comp_def] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp Real.tendsto_exp_neg_atTop_nhds_zero)
  have t := (q.mul (a.deriv.continuousAt.tendsto.comp q)).div (a.continuousAt.tendsto.comp q)
    (by rwa [at_origin_value])
  rw [zero_mul,zero_div] at t
  exact t

def speed (x : ℝ) : ℝ := -(2*Real.pi)^2/x^2

theorem scale_speed {x : ℝ} (hx : 0 < x) : scale x ^ 2 * (speed x : ℂ) = 1 := by
  unfold scale speed
  push_cast
  have p : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have t : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  field_simp
  linear_combination -Complex.I_sq

theorem nome_deriv (x : ℝ) : HasDerivAt (nome 1) (-nome 1 x) x := by
  unfold nome
  simpa using ((hasDerivAt_id x).neg.exp.ofReal_comp)

theorem expand_deriv {a f : disk 1} {t r x : ℝ} (h : expansion a f t r) (hx : 0 < x) :
    -nome 1 x * deriv (analyticValue a) (nome 1 x) =
    ((-nome 1 x) * (Real.exp (t * dual x) : ℂ) +
      nome 1 x * ((Real.exp (t * dual x) : ℂ) * (t * (speed x:ℂ)))) *
        analyticValue f (nome 1 (r * dual x)) +
    nome 1 x * (Real.exp (t * dual x) : ℂ) *
      (-(nome 1 (r * dual x)) * (r * (speed x:ℂ)) *
        deriv (analyticValue f) (nome 1 (r * dual x))) := by
  have y := mul_pos h.1 (dual_pos hx)
  have d : HasDerivAt dual (speed x) x := by
    simpa [dual,speed] using! (hasDerivAt_const x ((2*Real.pi)^2)).div (hasDerivAt_id x) hx.ne'
  have q := nome_deriv x
  have w := (nome_deriv (r * dual x)).scomp x (d.const_mul r)
  have p := (analytic_point a hx).differentiableAt.hasDerivAt.scomp x q
  have b := (analytic_point f y).differentiableAt.hasDerivAt.scomp x w
  have u := (d.const_mul t).exp.ofReal_comp
  have e := (q.mul u).mul b
  have eq : (analyticValue a ∘ nome 1) =ᶠ[𝓝 x]
      (fun v => nome 1 v * (Real.exp (t * dual v) : ℂ) * analyticValue f (nome 1 (r * dual v))) :=
    (lt_mem_nhds hx).mono (fun v hv => h.2.2 v hv)
  have z := (p.congr_of_eventuallyEq eq.symm).unique e
  simp only [smul_eq_mul,Complex.real_smul,Complex.ofReal_mul,Function.comp_apply,Pi.mul_apply] at z
  linear_combination z

end MonsterRoute.Heat.Twining
end

/-! Differentiating a reciprocal expansion and passing to the cold
limit identifies the leading exponential without a Tauberian theorem. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

open Offset Periods

private theorem slope_algebra {q w a f e p d t r u v : ℂ} (na : a ≠ 0)
    (eq : a = q * e * f) (pd : p*d = 1)
    (h : -q*u = (-q*e+q*(e*(t*d)))*f + q*e*(-w*(r*d)*v)) :
    p*(q*u/a-1) = -t + r*(w*v/f) := by
  subst a
  obtain ⟨n,nf⟩ := mul_ne_zero_iff.mp na
  have t' : q*u - q*e*f = d*(q*e)*(r*w*v-t*f) := by linear_combination -h
  rw [div_sub_one (mul_ne_zero n nf),t',← mul_div_assoc,← mul_assoc,← mul_assoc,pd,one_mul,
    mul_div_mul_left _ _ n]
  field_simp
  ring

theorem slope_transform {a f : disk 1} {t r x : ℝ} (h : expansion a f t r) (hx : 0 < x)
    (ne : analyticValue a (nome 1 x) ≠ 0) :
    scale x^2 * (logSlope a x - 1) = -(t:ℂ) + r * logSlope f (r * dual x) :=
  slope_algebra ne (h.2.2 x hx) (scale_speed hx) (expand_deriv h hx)

theorem expansion_weight (s : Sample g N) (pos : 0 < N) (per : g^N = 1)
    (sr : StronglyRational V) (hol : Holomorphic V) (charge : V.centralCharge = 24)
    {f : disk 1} {t r : ℝ}
    (law : expansion (characterDisk sr g (isOfFinOrder_iff_pow_eq_one.mpr ⟨N,pos,per⟩)) f t r) :
    s.w = 1 - (t:ℂ) := by
  obtain ⟨x,hx,lim,ne,L⟩ := lowest_from_insertion s pos per sr hol charge
  have cold := (dual_cold hx lim).const_mul_atTop law.1
  have h := ((slope_cold f law.2.1).comp cold).const_mul (r:ℂ)
  have k := tendsto_nhds_unique (L.congr' (Eventually.of_forall fun i =>
    slope_transform law (hx i) (ne i))) (h.const_add (-(t:ℂ)))
  linear_combination k

#print axioms expansion_weight
end MonsterRoute.Heat.Twining
end

/-! Reindex the reciprocal expansion on the twist's own grid. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

open Offset Periods

def thin (b : ℕ) (c : ℕ → ℂ) : Series :=
  PowerSeries.mk fun n => if b ∣ n then c (n/b) else 0

theorem thin_mul {b : ℕ} (hb : 0 < b) (c : ℕ → ℂ) (n : ℕ) :
    coeff (b*n) (thin b c) = c n := by
  rw [thin,coeff_mk,ite_eq_left (dvd_mul_right b n),Nat.mul_div_cancel_left _ hb]

theorem thin_sum {b : ℕ} (hb : 0 < b) (_pn : 0 < N) {c : ℕ → ℂ} {x : ℝ} {z : ℂ}
    (h : HasSum (fun n => c n * nome 1 (((b:ℝ)/N)*x)^n) z) :
    reads (nome N x) (thin b c) z := by
  have inj : Function.Injective (fun n => b*n) := fun _ _ e => Nat.eq_of_mul_eq_mul_left hb e
  have q : nome N x ^ b = nome 1 (((b:ℝ)/N)*x) := by
    rw [nome,nome,← Complex.ofReal_pow,← Real.exp_nat_mul,Nat.cast_one,div_one]
    congr 2
    ring
  unfold reads
  apply (inj.hasSum_iff ?_).mp
  · refine h.congr_fun (fun n => ?_)
    simp only [Function.comp_apply,thin_mul hb,pow_mul,q]
  intro n hn
  have nd : ¬ b ∣ n := fun d => hn (by obtain ⟨k,rfl⟩ := d; exact ⟨k,rfl⟩)
  rw [thin,coeff_mk,ite_eq_right nd,zero_mul]

theorem stretched_at (pn : 0 < N) {b : ℕ} (hb : 0 < b) {a f : disk 1}
    {u : ℝ} (law : expansion a f u ((b:ℝ)/N)) :
    ∃ v z : disk N, v.val = thin b (fun i => coeff i f.val) ∧ constantCoeff v.val ≠ 0 ∧
      (∀ n, coeff n z.val = (1-(u:ℂ)+(n:ℂ)/N)*coeff n v.val) ∧
      (∀ n, coeff n v.val ≠ 0 → b ∣ n) ∧ represents a v z := by
  let t := (b:ℝ)/N
  let c := fun n => coeff n f.val
  let d := fun n => (1-(u:ℂ))*c n + (t:ℂ)*((n:ℂ)*c n)
  have v (x : ℝ) (hx : 0 < x) : reads (nome N x) (thin b c) (analyticValue f (nome 1 (t*x))) := by
    apply thin_sum hb pn
    rw [value_eq f (mul_pos law.1 hx)]
    exact at_reads (mul_pos law.1 hx) f
  have z (x : ℝ) (hx : 0 < x) : reads (nome N x) (thin b d)
      ((1-(u:ℂ))*analyticValue f (nome 1 (t*x)) +
        (t:ℂ)*(nome 1 (t*x)*deriv (analyticValue f) (nome 1 (t*x)))) := by
    apply thin_sum hb pn
    have p := mul_pos law.1 hx
    rw [value_eq f p]
    refine (((at_reads p f).mul_left (1-(u:ℂ))).add ((derivative_reads f p).mul_left (t:ℂ))).congr_fun ?_
    intro n
    unfold d c t
    ring
  let V' : disk N := ⟨thin b c,fun x hx => ⟨_,v x hx⟩⟩
  let Z' : disk N := ⟨thin b d,fun x hx => ⟨_,z x hx⟩⟩
  refine ⟨V',Z',rfl,?_,?_,?_,Eventually.of_forall (fun x hx ne => ?_)⟩
  · change constantCoeff (thin b c) ≠ 0
    rw [← coeff_zero_eq_constantCoeff_apply,thin,coeff_mk,ite_eq_left (dvd_zero b),Nat.zero_div]
    exact (show coeff 0 f.val ≠ 0 by rw [coeff_zero_eq_constantCoeff_apply]; exact law.2.1)
  · intro n
    change coeff n (thin b d) = _ * coeff n (thin b c)
    by_cases h : b ∣ n
    · obtain ⟨k,rfl⟩ := h
      rw [thin_mul hb,thin_mul hb]
      unfold d t
      push_cast
      ring
    simp [thin,h]
  · intro n hn
    by_contra h
    exact hn (by change coeff n (thin b c) = 0; simp [thin,h])
  · have p := dual_pos hx
    have vz : evaluate N p V' = _ := HasSum.unique (at_reads p V') (v _ p)
    have zz : evaluate N p Z' = _ := HasSum.unique (at_reads p Z') (z _ p)
    have nf : analyticValue f (nome 1 (t*dual x)) ≠ 0 :=
      (mul_ne_zero_iff.mp ((law.2.2 x hx) ▸ ne)).2
    rw [vz,zz,slope_transform law hx ne]
    change _ = (1+(-(u:ℂ)+t*logSlope f (t*dual x))) * _
    rw [logSlope]
    field_simp
    ring

theorem stretched (pn : 0 < N) {b : ℕ} (hb : 0 < b) {a f : disk 1}
    (law : expansion a f ((b:ℝ)/N) ((b:ℝ)/N)) :
    ∃ v z : disk N, constantCoeff v.val ≠ 0 ∧
      (∀ n, coeff n z.val = (1-(b:ℂ)/N+(n:ℂ)/N)*coeff n v.val) ∧
      (∀ n, coeff n v.val ≠ 0 → b ∣ n) ∧ represents a v z := by
  obtain ⟨v,z,_,nz,t,h,k⟩ := stretched_at pn hb law
  push_cast at t
  exact ⟨v,z,nz,t,h,k⟩

#print axioms stretched_at
#print axioms stretched
end MonsterRoute.Heat.Twining
end

/-! A pole with the same step as its order of growth forces the
Fricke weight. No list of Monster classes enters this argument. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

open Offset Periods

theorem grid_exponent (pn : 0 < N) {m : ℕ} {r : ℝ} (hr : 0 < r)
    (e : (m:ℂ)/N = 1 - (r:ℂ)) : ∃ b : ℕ, 0 < b ∧ r = (b:ℝ)/N := by
  have p : (0:ℝ) < N := by exact_mod_cast pn
  have t : (m:ℝ)/N = 1-r := by
    apply Complex.ofReal_injective
    push_cast
    exact e
  have h : (m:ℝ) < N := (div_lt_one p).mp (by linarith)
  have a : m < N := by exact_mod_cast h
  refine ⟨N-m,by omega,?_⟩
  rw [Nat.cast_sub a.le,sub_div,div_self p.ne']
  linarith

theorem pole_weight (s : Sample g N) (pos : 0 < N) (per : g^N = 1) (ord : orderOf g = N)
    (sr : StronglyRational V) (hol : Holomorphic V) (charge : V.centralCharge = 24)
    {m : ℕ} (hm : 0 < m) (grid : s.w = (m:ℂ)/N)
    {f : disk 1} {r : ℝ}
    (law : expansion (characterDisk sr g (isOfFinOrder_iff_pow_eq_one.mpr ⟨N,pos,per⟩)) f r r) :
    s.w = 1 - 1/(N:ℂ) := by
  have e := expansion_weight s pos per sr hol charge law
  obtain ⟨b,hb,rfl⟩ := grid_exponent pos law.1 (grid.symm.trans e)
  obtain ⟨v,z,h,lev,sp,rep⟩ := stretched pos hb law
  have nz : s.w ≠ 0 := by
    rw [grid]
    exact div_ne_zero (by exact_mod_cast hm.ne') (by exact_mod_cast pos.ne')
  exact (pole_spacing s pos per ord sr hol charge nz h lev sp rep).2

#print axioms pole_weight
end MonsterRoute.Heat.Twining
end
