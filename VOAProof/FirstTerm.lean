import OddFunction
import NoHalf

/-! Read the first correction to a function whose limit is one.
This is the coefficient which must vanish for the normalized Moonshine
function multiplied by q. -/
noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}

open VOA.Moonshine AutMonster

def Jet (f : ℍ → ℂ) (c : ℂ) : Prop :=
  Tendsto (fun z => (f z - 1) / qPar z) atImInfty (𝓝 c)

variable {f g : ℍ → ℂ} {c d : ℂ} {r s : ℝ}

theorem q_ne (z : ℍ) : qPar z ≠ 0 := Function.Periodic.qParam_ne_zero _
theorem q_zero : Tendsto qPar atImInfty (𝓝 0) := qParam_tendsto_atImInfty one_pos
theorem damp_one (z : ℍ) : damp 1 z = qPar z := by simp [damp,qPar,Function.Periodic.qParam]
theorem damp_neg (r : ℝ) (z : ℍ) : damp (-r) z = (damp r z)⁻¹ := by
  simp [damp,Complex.exp_neg]
theorem damp_ne (r : ℝ) (z : ℍ) : damp r z ≠ 0 := Complex.exp_ne_zero _

theorem Jet.limit (h : Jet f c) : Tendsto f atImInfty (𝓝 1) := by
  unfold Jet at h
  have t := (h.mul q_zero).add (tendsto_const_nhds (x := (1:ℂ)))
  rw [mul_zero,zero_add] at t
  exact t.congr' (Eventually.of_forall fun z => by rw [div_mul_cancel₀ _ (q_ne z),sub_add_cancel])

theorem Jet.mul (h : Jet f c) (k : Jet g d) : Jet (fun z => f z * g z) (c+d) := by
  have t := k.limit
  unfold Jet at h k
  have q := (h.mul t).add k
  rw [mul_one] at q
  exact q.congr' (Eventually.of_forall fun z => by simp only []; ring)

theorem Jet.div (h : Jet f c) (k : Jet g d) (ng : ∀ z, g z ≠ 0) :
    Jet (fun z => f z / g z) (c-d) := by
  have t := k.limit
  unfold Jet at h k
  have q := (h.sub k).div t one_ne_zero
  rw [div_one] at q
  exact q.congr' (Eventually.of_forall fun z => by
    have n := ng z
    have m := q_ne z
    simp only [Pi.div_apply]
    field_simp
    ring)

theorem Jet.power (h : Jet f c) (n : ℕ) : Jet (fun z => f z ^ n) (n*c) := by
  induction n with
  | zero => simp [Jet]
  | succ n ih => simpa only [pow_succ,Nat.cast_succ,add_mul,one_mul] using ih.mul h

theorem moon_jet (u : AutVnat) : Jet (fun z => qPar z * mckayThompsonFun u z) 0 := by
  obtain ⟨_,_,_,H⟩ := M8.conwayNortonConjecture_holds u
  exact H.normalized.congr' (Eventually.of_forall fun z => by
    have n := q_ne z
    simp only []
    field_simp)

theorem Leading.mul (h : Leading f r c) (k : Leading g s d) :
    Leading (fun z => f z * g z) (r+s) (c*d) := by
  unfold Leading at *
  apply (h.mul k).congr'
  exact Eventually.of_forall fun z => by simp only [damp_add]; ring

theorem Leading.div (h : Leading f r c) (k : Leading g s d) (ne : d ≠ 0) :
    Leading (fun z => f z / g z) (r-s) (c/d) := by
  unfold Leading at *
  apply (h.div k ne).congr'
  exact Eventually.of_forall fun z => by simp only [Pi.div_apply,sub_eq_add_neg,damp_add,damp_neg,div_eq_mul_inv,mul_inv]; ring

theorem Leading.limit_of_le (h : Leading f r c) (le : r ≤ 0) :
    ∃ b, Tendsto f atImInfty (𝓝 b) := by
  rcases le.eq_or_lt with e|p
  · subst r; exact ⟨c,by simpa [Leading,damp] using h⟩
  · exact ⟨0,by simpa [Leading,damp] using h.slower p⟩

/-- Compare a candidate modular unit with the K-th power of the
Moonshine function. Only upper bounds on the quotient are needed. -/
theorem first_obstruction (u : AutVnat) (pn : 0 < N)
    (lev : Gamma0 N ≤ fixes (mckayThompsonFun u)) (K : ℕ) (U : ℍ → ℂ)
    (inv : Gamma0 N ≤ fixes U) (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) U)
    (ne : ∀ z, U z ≠ 0)
    (bound : ∀ δ : SL(2,ℤ), ∃ a b : ℝ, ∃ c d : ℂ,
      Leading (fun z : ℍ => mckayThompsonFun u (δ • z)) a c ∧
      Leading (fun z : ℍ => U (δ • z)) b d ∧ d ≠ 0 ∧ (K:ℝ)*a ≤ b)
    (jet : Jet (fun z => qPar z ^ K * U z) c) : c = 0 := by
  let F := fun z => mckayThompsonFun u z ^ K / U z
  obtain ⟨_,_,_,H⟩ := M8.conwayNortonConjecture_holds u
  have level : Gamma0 N ≤ fixes F := by
    intro δ h z
    unfold F
    rw [lev h z,inv h z]
  have smooth : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F := (H.holomorphic.pow K).div hol ne
  have lim (δ : SL(2,ℤ)) : ∃ b, Tendsto (fun z : ℍ => F (δ • z)) atImInfty (𝓝 b) := by
    obtain ⟨_,_,_,_,a,b,d,t⟩ := bound δ
    exact ((a.power K).div b d).limit_of_le (sub_nonpos.mpr t)
  obtain ⟨x,hx⟩ := constant_at_level pn level smooth lim
  have q := (moon_jet u).power K
  rw [mul_zero] at q
  have e (z : ℍ) : (qPar z * mckayThompsonFun u z)^K = x * (qPar z^K * U z) := by
    have t := (div_eq_iff (ne z)).mp (hx z)
    rw [mul_pow,t]; ring
  have t := q.limit
  simp only [e] at t
  have one : x = 1 := by simpa using tendsto_nhds_unique (jet.limit.const_mul x) t
  simp only [e,one,one_mul] at q
  exact tendsto_nhds_unique jet q

#print axioms first_obstruction
end MonsterRoute.Modular
end

/-! Keep three pieces of information when multiplying forms that have
no zeros inside the upper half plane. They are the weight, the order
in each cusp coordinate before multiplying by its width, and the
first correction after removing the leading power at infinity. -/
noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}


def factor (δ : SL(2,ℤ)) (z : ℍ) : ℂ := (δ 1 0:ℂ)*z+δ 1 1

theorem factor_ne (δ : SL(2,ℤ)) (z : ℍ) : factor δ z ≠ 0 := by
  have t := denom_ne_zero (mapGL ℝ δ) z
  simpa [factor,denom] using t

def Realized (N : ℕ) (k : ℤ) (o : ℕ → ℝ) (c : ℂ) : Prop :=
  ∃ f : ℍ → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧ (∀ z, f z ≠ 0) ∧
    (∀ δ ∈ Gamma0 N, ∀ z, f (δ • z) = factor δ z ^ k * f z) ∧
    (∀ δ : SL(2,ℤ), ∃ b : ℂ, b ≠ 0 ∧ Leading
      (fun z : ℍ => f (δ • z) / factor δ z ^ k) (-o (δ 1 0).natAbs) b) ∧
    Jet (fun z => damp (-o 0) z * f z) c

variable {k l : ℤ} {o p : ℕ → ℝ} {c d : ℂ}

theorem Realized.change (h : Realized N k o c) (a : k = l) (b : ∀ i, o i = p i) (e : c = d) :
    Realized N l p d := by rwa [← a,← funext b,← e]

theorem Realized.zero (N : ℕ) : Realized N 0 (fun _ => 0) 0 := by
  refine ⟨fun _ => 1,mdifferentiable_const,fun _ => one_ne_zero,by simp,fun δ => ⟨1,one_ne_zero,?_⟩,?_⟩
  · simp [Leading,damp]
  · simp [Jet,damp]

theorem Realized.add (h : Realized N k o c) (t : Realized N l p d) :
    Realized N (k+l) (fun s => o s + p s) (c+d) := by
  obtain ⟨f,hf,nf,ef,af,bf⟩ := h
  obtain ⟨g,hg,ng,eg,ag,bg⟩ := t
  refine ⟨fun z => f z * g z,hf.mul hg,fun z => mul_ne_zero (nf z) (ng z),?_,?_,?_⟩
  · intro δ m z
    dsimp only
    rw [ef δ m,eg δ m,zpow_add₀ (factor_ne δ z)]
    ring
  · intro δ
    obtain ⟨a,n,l₁⟩ := af δ
    obtain ⟨b,m,l₂⟩ := ag δ
    refine ⟨a*b,mul_ne_zero n m,?_⟩
    simpa only [neg_add,neg_add_rev,add_comm (-p _),zpow_add₀ (factor_ne δ _),
      div_mul_div_comm] using l₁.mul l₂
  · have e (z : ℍ) : damp (-(o 0+p 0)) z * (f z*g z) =
        (damp (-o 0) z*f z)*(damp (-p 0) z*g z) := by
      rw [neg_add_rev,damp_add]; ring
    simpa only [e] using bf.mul bg

theorem Realized.sub (h : Realized N k o c) (t : Realized N l p d) :
    Realized N (k-l) (fun s => o s - p s) (c-d) := by
  obtain ⟨f,hf,nf,ef,af,bf⟩ := h
  obtain ⟨g,hg,ng,eg,ag,bg⟩ := t
  refine ⟨fun z => f z / g z,hf.div hg ng,fun z => div_ne_zero (nf z) (ng z),?_,?_,?_⟩
  · intro δ m z
    dsimp only
    rw [ef δ m,eg δ m,zpow_sub₀ (factor_ne δ z)]
    ring
  · intro δ
    obtain ⟨a,n,l₁⟩ := af δ
    obtain ⟨b,m,l₂⟩ := ag δ
    refine ⟨a/b,div_ne_zero n m,?_⟩
    have e (z : ℍ) : f (δ • z) / g (δ • z) / factor δ z ^ (k-l) =
        (f (δ • z)/factor δ z ^ k)/(g (δ • z)/factor δ z ^ l) := by
      rw [zpow_sub₀ (factor_ne δ z)]
      simp only [div_eq_mul_inv,mul_inv,inv_inv]; ring
    rw [show -(o (δ 1 0).natAbs - p (δ 1 0).natAbs) =
        -o (δ 1 0).natAbs - -p (δ 1 0).natAbs by ring]
    simpa only [e] using l₁.div l₂ m
  · have e (z : ℍ) : damp (-(o 0-p 0)) z * (f z/g z) =
        (damp (-o 0) z*f z)/(damp (-p 0) z*g z) := by
      rw [show -(o 0-p 0) = -o 0 + -(-p 0) by ring,damp_add,damp_neg (-p 0)]
      simp only [div_eq_mul_inv,mul_inv]; ring
    simpa only [e] using bf.div bg (fun z => mul_ne_zero (damp_ne _ _) (ng z))

theorem Realized.scale (h : Realized N k o c) (n : ℕ) :
    Realized N (n*k) (fun s => n*o s) (n*c) := by
  induction n with
  | zero => simpa using Realized.zero N
  | succ n ih => simpa only [Nat.cast_succ,add_mul,one_mul] using ih.add h

theorem Realized.sum {ι : Type} (S : Finset ι) (k : ι → ℤ) (o : ι → ℕ → ℝ) (c : ι → ℂ)
    (h : ∀ i ∈ S, Realized N (k i) (o i) (c i)) :
    Realized N (∑ i ∈ S, k i) (fun s => ∑ i ∈ S, o i s) (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Realized.zero N
  | @insert i S n ih =>
    simp only [sum_insert n]
    exact (h i (mem_insert_self _ _)).add (ih (fun j m => h j (mem_insert_of_mem m)))

#print axioms Realized.sum
end MonsterRoute.Modular
end

noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}

open VOA VOA.Moonshine ModularForm PowerSeries

local notation "Q" => Function.Periodic.qParam

theorem peel {c : ℕ → ℂ} {x q : ℂ} (n : q ≠ 0)
    (h : HasSum (fun i => c i * q^i) x) :
    HasSum (fun i => c (i+1)*q^i) ((x-c 0)/q) := by
  have a := (hasSum_nat_add_iff' 1).mpr h
  simp only [range_one,sum_singleton,pow_zero,mul_one] at a
  convert a.div_const q using 1
  funext i
  rw [pow_succ,← mul_assoc,mul_div_cancel_right₀ _ n]

theorem zero_leading {f : ℍ → ℂ} (lev : Gamma0 N ≤ fixes f)
    (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (δ : SL(2,ℤ))
    (w : ℕ) (pw : 0 < w) (d : (N:ℤ) ∣ (δ 1 0)^2*w)
    (lim : Tendsto (fun z : ℍ => f (δ • z)) atImInfty (𝓝 0)) :
    ∃ c, Leading (fun z : ℍ => f (δ • z)) (-(w:ℝ)⁻¹) c := by
  let F := fun z : ℍ => f (δ • z)
  have per : Function.Periodic (F ∘ ofComplex) (w:ℝ) := by
    apply periodic_comp_smul_ofComplex (f := f) (δ := mapGL ℝ δ)
    have e : glUpperUnipotent (w:ℝ) = mapGL ℝ (upperSL w) := by
      apply Units.ext
      simp [glUpperUnipotent,upperSL]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [e,← map_inv,← map_mul,← map_mul]
    exact lev (width_mem δ w d)
  have smooth : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F :=
    hol.comp (mdifferentiable_smul (show 0 < (mapGL ℝ δ).det.val by rw [det_val_mapGL]; exact one_pos))
  have p : 0 < (w:ℝ) := by positivity
  let c := fun i => coeff i (qExpansion (w:ℝ) F)
  have read (z : ℍ) : HasSum (fun i => c i * Q w z ^ i) (F z) :=
    hasSum_qExpansion p per smooth (lim.isBigO_one ℝ) z
  have zero : c 0 = 0 := tendsto_nhds_unique (tendsto_atImInfty_of_hasSum_qExpansion
    (f := F) (c := c) p read) lim
  have t := tendsto_atImInfty_of_hasSum_qExpansion
    (f := fun z => (F z - c 0)/Q w z) (c := fun i => c (i+1))
    p (fun z => peel (Function.Periodic.qParam_ne_zero _) (read z))
  refine ⟨_,t.congr' (Eventually.of_forall fun z => ?_)⟩
  have e : damp (w:ℝ)⁻¹ z = Q w z := by
    unfold damp Function.Periodic.qParam
    push_cast
    congr 1
    ring
  simp only [zero,sub_zero,damp_neg,e,F,div_eq_mul_inv,mul_comm]

set_option maxHeartbeats 3000000 in
theorem delta_jet : Jet (fun z => discriminant z / qPar z) (-24) := by
  have read (z : ℍ) : HasSum (fun i => coeff i deltaSeries * qPar z ^ i) (discriminant z) := by
    have bound : IsBoundedAtImInfty (discriminant : ℍ → ℂ) := by
      have h := ModularFormClass.bdd_at_infty CuspForm.discriminant
      rwa [CuspForm.coe_discriminant] at h
    have h := hasSum_qExpansion one_pos periodic_Δ mdiff_Δ bound z
    rw [qExpansion_discriminant] at h
    exact h
  have next (z : ℍ) : HasSum (fun i => coeff i deltaOverQ * qPar z ^ i) (discriminant z / qPar z) := by
    have t := peel (q_ne z) (read z)
    rw [deltaSeries_eq] at t
    simpa only [coeff_succ_X_mul,coeff_zero_X_mul,sub_zero] using t
  have t := tendsto_atImInfty_of_hasSum_qExpansion
    (f := fun z => (discriminant z / qPar z - coeff 0 deltaOverQ)/qPar z)
    (c := fun i => coeff (i+1) deltaOverQ) one_pos (fun z => peel (q_ne z) (next z))
  rw [show coeff 0 deltaOverQ = 1 by rw [coeff_zero_eq_constantCoeff_apply,constantCoeff_deltaOverQ],
    show coeff (0+1) deltaOverQ = -24 from coeff_deltaOverQ_one_two.1] at t
  exact t

#print axioms zero_leading
#print axioms delta_jet
end MonsterRoute.Modular
end
