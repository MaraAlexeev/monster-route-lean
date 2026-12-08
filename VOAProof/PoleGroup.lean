import PrimeMarks
import CuspRates
import DeltaOrder
import NoHalf

noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}


theorem residual_dvd {w t : ℕ} (wn : w ∣ N) :
    w / w.gcd t ∣ N / N.gcd t := by
  let l := N / N.gcd t
  by_cases z : w.gcd t = 0
  · have h := Nat.gcd_dvd_left w t
    rw [z,zero_dvd_iff] at h
    subst w
    simp_all
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero z)
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),← Nat.gcd_mul_right]
  exact Nat.dvd_gcd (dvd_mul_right _ _) (wn.trans (by
    have h := mul_dvd_mul_right (Nat.gcd_dvd_right N t) l
    unfold l at h
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at h
    exact h))

/-- Applying the matrix of an exact pole toggles precisely the bits
of its width. Only the two first-column equations are needed. -/
theorem toggle {s w : ℕ} (ord : N = s*w) (cop : s.Coprime w)
    (δ τ ρ : SL(2,ℤ)) (a : δ 1 0 = s) (b : δ 1 1 = w)
    (exactDen : Nat.Coprime (N.gcd (τ 1 0).natAbs) (N / N.gcd (τ 1 0).natAbs))
    (x : (w:ℤ)*τ 0 0 = (w.gcd (τ 1 0).natAbs:ℤ)*ρ 0 0)
    (y : τ 1 0 = (w.gcd (τ 1 0).natAbs:ℤ)*ρ 1 0) :
    mark N ((δ*ρ) 1 0).natAbs = mark N w * mark N (τ 1 0).natAbs := by
  funext i
  let p := i.val
  let t := (τ 1 0).natAbs
  let g := w.gcd t
  have hp : p.Prime := (prime_data i.property).1
  have pi := Nat.prime_iff_prime_int.mp hp
  have pn : p ∣ N := (Nat.mem_primeFactors.mp i.property).2.1
  have wn : w ∣ N := (dvd_mul_left w s).trans (dvd_of_eq ord.symm)
  have eq : (δ*ρ) 1 0 = (s:ℤ)*ρ 0 0 + (w:ℤ)*ρ 1 0 := by
    change (δ.val*ρ.val) 1 0 = _
    rw [Matrix.mul_apply,Fin.sum_univ_two,a,b]
  have test : p ∣ ((δ*ρ) 1 0).natAbs ↔
      (if p ∣ w then ¬ p ∣ t else p ∣ t) := by
    rw [← Int.natCast_dvd,eq]
    by_cases pw : p ∣ w
    · rw [ite_eq_left pw]
      have ps : ¬ p ∣ s := fun d => hp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd d pw)
      rw [dvd_add_left (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr pw) (ρ 1 0)),
        pi.dvd_mul,or_iff_right (fun d => ps (Int.natCast_dvd_natCast.mp d))]
      by_cases pt : p ∣ t
      · have no : ¬ p ∣ N / N.gcd t := fun d => hp.not_dvd_one
          (exactDen.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_gcd pn pt) d)
        have nw : ¬ p ∣ w/g := fun d => no (d.trans (residual_dvd wn))
        have top : ¬ (p:ℤ) ∣ τ 0 0 := by
          rintro h
          obtain ⟨u,v,e⟩ := coprime_column τ
          have q : (p:ℤ) ∣ 1 := e ▸ dvd_add (dvd_mul_of_dvd_right h u)
            (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr pt) v)
          exact hp.not_dvd_one (by exact_mod_cast q)
        have wp : 0 < w := Nat.pos_of_ne_zero (fun z => by
          have n := (Nat.mem_primeFactors.mp i.property).2.2
          exact n (by rw [ord,z,mul_zero]))
        have gp : 0 < g := Nat.gcd_pos_of_pos_left t wp
        have q : (g:ℤ)*((w/g:ℕ):ℤ) = w := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left w t)
        have e : ρ 0 0 = ((w/g:ℕ):ℤ)*τ 0 0 := by
          apply mul_left_cancel₀ (show (g:ℤ) ≠ 0 by positivity)
          rw [← mul_assoc,q]
          exact x.symm
        simp only [e,pi.dvd_mul,Int.natCast_dvd_natCast,nw,top,pt,not_true_eq_false,or_self]
      have ng : ¬ (p:ℤ) ∣ (g:ℤ) := fun d => pt
        ((Int.natCast_dvd_natCast.mp d).trans (Nat.gcd_dvd_right w t))
      have q : (p:ℤ) ∣ (g:ℤ)*ρ 0 0 := x ▸ dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr pw) _
      exact iff_of_true ((pi.dvd_mul.mp q).resolve_left ng) pt
    have ps := (hp.dvd_mul.mp (show p ∣ s*w from pn.trans (dvd_of_eq ord))).resolve_right pw
    have ng : ¬ (p:ℤ) ∣ (g:ℤ) := fun d => pw
      ((Int.natCast_dvd_natCast.mp d).trans (Nat.gcd_dvd_left w t))
    rw [ite_eq_right pw,dvd_add_right (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr ps) (ρ 0 0)),
      pi.dvd_mul,or_iff_right (fun d => pw (Int.natCast_dvd_natCast.mp d))]
    change _ ↔ p ∣ (τ 1 0).natAbs
    rw [← Int.natCast_dvd]
    have u : (p:ℤ) ∣ τ 1 0 ↔ (p:ℤ) ∣ ρ 1 0 := by
      conv_lhs => rw [y,pi.dvd_mul]
      exact or_iff_right ng
    exact u.symm
  change (if p ∣ ((δ*ρ) 1 0).natAbs then (-1:ℤˣ) else 1) =
    (if p ∣ w then -1 else 1) * (if p ∣ t then -1 else 1)
  simp only [test]
  by_cases h : p ∣ w <;> by_cases k : p ∣ t <;> simp [h,k]

#print axioms toggle
end MonsterRoute.Modular
end

noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}

open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Canonical

def den (δ : SL(2,ℤ)) := (δ 1 0).natAbs

def isPole (g : AutVnat) (δ : SL(2,ℤ)) : Prop :=
  ∃ r, 0 < r ∧ Rate (fun z : ℍ => mckayThompsonFun g (δ • z)) r

def occursMark (g : AutVnat) (x : Marks (orderOf g)) : Prop :=
  ∃ δ, isPole g δ ∧ x = allPrimes (orderOf g) * mark (orderOf g) (den δ)

variable {g : Aut VnatVOA}

theorem absolute_pole (move : has_move g) (bad : ¬ nonvanishing_cusp g)
    (δ : SL(2,ℤ)) {r : ℝ} (p : 0 < r)
    (t : Rate (fun z : ℍ => mckayThompsonFun g (δ • z)) r) :
    let d := (orderOf g).gcd (den δ)
    Nat.Coprime d (orderOf g/d) ∧ ((orderOf g/d:ℕ):ℝ)*r = 1 := by
  by_cases h : 0 ≤ δ 1 0
  · exact simple_poles g move bad δ (den δ) (Int.natAbs_of_nonneg h).symm t p
  have a : (-δ) 1 0 = (den δ:ℤ) := by
    change -(δ 1 0) = ((δ 1 0).natAbs:ℤ)
    omega
  exact simple_poles g move bad (-δ) (den δ) a (by simpa only [ModularGroup.SL_neg_smul] using t) p

theorem reduce_abs (pn : 0 < N) (δ : SL(2,ℤ)) :
    ∃ γ ∈ Gamma0 N, (γ*δ) 1 0 = (N.gcd (den δ):ℤ) := by
  by_cases h : 0 ≤ δ 1 0
  · exact reduce_denominator pn δ (den δ) (Int.natAbs_of_nonneg h).symm
  have a : (-δ) 1 0 = (den δ:ℤ) := by
    change -(δ 1 0) = ((δ 1 0).natAbs:ℤ)
    omega
  obtain ⟨γ,m,e⟩ := reduce_denominator pn (-δ) (den δ) a
  refine ⟨-γ,?_,?_⟩
  · rw [Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact dvd_neg.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp m))
  · change ((-γ.val)*δ.val) 1 0 = _
    change (γ.val*(-δ.val)) 1 0 = _ at e
    simpa only [neg_mul,mul_neg] using e

theorem standard_witness (move : has_move g) (bad : ¬ nonvanishing_cusp g)
    {x : Marks (orderOf g)} (hx : occursMark g x) :
    ∃ (s w : ℕ) (δ : SL(2,ℤ)) (_ps : 0 < s) (pw : 0 < w), orderOf g = s*w ∧ Nat.Coprime s w ∧
      δ 1 0 = s ∧ δ 1 1 = w ∧ x = mark (orderOf g) w ∧
      ∀ z : ℍ, mckayThompsonFun g (δ • z) = mckayThompsonFun g (affine (w:ℝ)⁻¹ 0 (by positivity) z) := by
  obtain ⟨τ,⟨r,p,h⟩,e⟩ := hx
  have pn := (M8.autVnat_isOfFinOrder g).orderOf_pos
  let s := (orderOf g).gcd (den τ)
  let w := orderOf g / s
  have ps : 0 < s := Nat.gcd_pos_of_pos_left _ pn
  have pw : 0 < w := Nat.div_pos (Nat.le_of_dvd pn (Nat.gcd_dvd_left _ _)) ps
  have ord : orderOf g = s*w := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have cop : Nat.Coprime s w := (absolute_pole move bad τ p h).1
  have sw : IsCoprime (s:ℤ) (w:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact cop
  obtain ⟨u,v,q⟩ := sw
  let δ := slOfDetOne v (-u) s w (by linear_combination q)
  obtain ⟨γ,m,b⟩ := reduce_abs pn τ
  have lev := zero_level g pn move bad
  have t : Rate (fun z : ℍ => mckayThompsonFun g ((γ*τ) • z)) r := by
    have act (z : ℍ) : mckayThompsonFun g (γ • z) = mckayThompsonFun g z := lev m z
    simpa only [mul_smul,act] using h
  have k := match_rate (f := mckayThompsonFun g) (by rw [← ord]; exact lev)
    cop (γ*τ) δ b rfl t
  refine ⟨s,w,δ,ps,pw,ord,cop,rfl,rfl,?_,unshifted g move bad δ ps pw ord rfl rfl p k⟩
  rw [e,← mark_gcd,mark_complement ord cop,← mul_assoc,square_mark,one_mul]

theorem marks_mul (move : has_move g) (bad : ¬ nonvanishing_cusp g)
    {x y : Marks (orderOf g)} (hx : occursMark g x) (hy : occursMark g y) :
    occursMark g (x*y) := by
  obtain ⟨s,w,δ,_,pw,ord,cop,a,b,rfl,act⟩ := standard_witness move bad hx
  obtain ⟨τ,⟨r,p,h⟩,rfl⟩ := hy
  obtain ⟨ρ,A,e,d,tri,_,_,u,v⟩ := triangle_scale pw τ
  have eq (z : ℍ) : mckayThompsonFun g ((δ*ρ) • A • z) = mckayThompsonFun g (τ • z) := by
    rw [mul_smul,act]
    have q : ρ • A • z = scaleGL w pw • τ • z := by
      change mapGL ℝ ρ • A • z = scaleGL w pw • mapGL ℝ τ • z
      rw [← mul_smul,← e,mul_smul]
    rw [q]
    congr 1
    apply UpperHalfPlane.ext
    change (((w:ℝ)⁻¹:ℝ):ℂ)*((scaleGL w pw • τ • z : ℍ):ℂ)+((0:ℝ):ℂ) = _
    rw [scale_coe]
    have nw : (w:ℂ) ≠ 0 := by exact_mod_cast pw.ne'
    simp [nw]
  obtain ⟨t,k⟩ := moon_rate g (δ*ρ)
  have l := k.tri A (by rw [d]; exact_mod_cast pw) tri
  simp only [eq] at l
  have tp : 0 < t := pos_of_mul_pos_right (h.unique l ▸ p) (by rw [d]; positivity)
  refine ⟨δ*ρ,⟨t,tp,k⟩,?_⟩
  unfold den
  rw [toggle ord cop δ τ ρ a b (absolute_pole move bad τ p h).1 u v]
  rw [mul_left_comm]

def poleGroup (g : Aut VnatVOA) (move : has_move g) (bad : ¬ nonvanishing_cusp g) :
    Subgroup (Marks (orderOf g)) where
  carrier := {x | occursMark g x}
  one_mem' := by
    obtain ⟨_,_,_,H⟩ := M8.conwayNortonConjecture_holds g
    refine ⟨1,⟨1,one_pos,by simpa only [one_smul] using infinity_rate H⟩,?_⟩
    rw [show den 1 = 0 by simp [den],mark_one,square_mark]
  mul_mem' := marks_mul move bad
  inv_mem' := by
    intro x h
    rw [show x⁻¹ = x from inv_eq_of_mul_eq_one_right (square_mark x)]
    exact h

#print axioms marks_mul
end MonsterRoute.Modular
end

noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}

open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Canonical

variable {g : Aut VnatVOA}

theorem transfer_zero {f : ℍ → ℂ} (lev : Gamma0 N ≤ fixes f) (pn : 0 < N)
    (δ τ : SL(2,ℤ)) (eq : N.gcd (den δ) = N.gcd (den τ))
    (cop : Nat.Coprime (N.gcd (den τ)) (N / N.gcd (den τ)))
    (lim : Tendsto (fun z : ℍ => f (δ • z)) atImInfty (𝓝 0)) :
    Tendsto (fun z : ℍ => f (τ • z)) atImInfty (𝓝 0) := by
  obtain ⟨γ,h,a⟩ := reduce_abs pn δ
  obtain ⟨η,m,b⟩ := reduce_abs pn τ
  rw [eq] at a
  obtain ⟨j,e⟩ := exact_match cop (γ*δ) (η*τ) a b
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at e
  have t : Tendsto (fun z : ℍ => upperSL j • z) atImInfty atImInfty :=
    tendsto_smul_atImInfty (g := mapGL ℝ (upperSL j)) (by simp [upperSL])
  apply (lim.comp t).congr'
  refine Eventually.of_forall fun z => ?_
  have q := lev e ((η*τ) • z)
  rw [mul_smul,inv_smul_smul,mul_smul,mul_smul,lev h,mul_smul,lev m] at q
  exact q

theorem marked_zero (move : has_move g) (bad : ¬ nonvanishing_cusp g)
    (τ : SL(2,ℤ)) (reg : regular (orderOf g) (den τ))
    (mem : mark (orderOf g) (den τ) ∈ poleGroup g move bad) :
    Tendsto (fun z : ℍ => mckayThompsonFun g (τ • z)) atImInfty (𝓝 0) := by
  have pn := (M8.autVnat_isOfFinOrder g).orderOf_pos
  obtain ⟨s,w,δ,ps,pw,ord,cop,_,b,e,act⟩ := standard_witness move bad mem
  have denw : den (δ*ModularGroup.S) = w := by
    change ((δ.val * ModularGroup.S.val) 1 0).natAbs = _
    simp [ModularGroup.S,Matrix.mul_apply,Fin.sum_univ_two,b]
  have div : w ∣ orderOf g := (dvd_mul_left w s).trans (dvd_of_eq ord.symm)
  have cw : Nat.Coprime ((orderOf g).gcd w) (orderOf g / (orderOf g).gcd w) := by
    rw [Nat.gcd_eq_right div,ord,Nat.mul_div_cancel _ pw]
    exact cop.symm
  have eq := same_denominator pn reg (regular_of_exact cw) e
  apply transfer_zero (zero_level g pn move bad) pn (δ*ModularGroup.S) τ
    (by rw [denw,eq]) (by rw [eq]; exact cw)
  have lim : Tendsto (fun z : ℍ => mckayThompsonFun g (ModularGroup.S • z)) atImInfty (𝓝 0) :=
    not_not.mp bad
  apply (lim.comp (affine_tendsto (w:ℝ) 0 (by positivity))).congr'
  refine Eventually.of_forall fun z => ?_
  simp only [Function.comp_apply,mul_smul,act]
  congr 1
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  change _ = (((w:ℝ)⁻¹:ℝ):ℂ)*((ModularGroup.S • z : ℍ):ℂ)+((0:ℝ):ℂ)
  rw [coe_specialLinearGroup_apply]
  simp [ModularGroup.S,affine]
  ring

theorem outside (move : has_move g) (bad : ¬ nonvanishing_cusp g) :
    allPrimes (orderOf g) ∉ poleGroup g move bad := by
  intro mem
  have d : den 1 = 0 := by simp [den]
  have t := marked_zero move bad 1 (by rw [d]; exact fun _ _ _ => dvd_zero _)
    (by rw [d,mark_one]; exact mem)
  simp only [one_smul] at t
  obtain ⟨_,_,_,H⟩ := M8.conwayNortonConjecture_holds g
  exact one_ne_zero ((infinity_rate H).unique (Rate.finite t))

#print axioms marked_zero
#print axioms outside
end MonsterRoute.Modular
end
