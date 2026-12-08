import CuspRates
import VOA.Moonshine.MoonshineLRConwayNortonFinal
import PoleRates

/-! The two blocks of the prime replication identity at a cusp
whose denominator is divisible by the prime. -/
noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}

open VOA.Moonshine AutMonster
variable {p s : ℕ} {δ : SL(2,ℤ)}

theorem moon_rate (g : AutVnat) (δ : SL(2,ℤ)) :
    ∃ r, Rate (fun z : ℍ => mckayThompsonFun g (δ • z)) r := by
  obtain ⟨_,_,G,H⟩ := M8.conwayNortonConjecture_holds g
  exact cusp_rate G H δ

theorem shift_rate (g : AutVnat) (hp : p.Prime) (pd : p ∣ s) (den : δ 1 0 = s) (j : ℕ) :
    ∃ (σ : SL(2,ℤ)) (r : ℝ), σ 1 0 = ((p*s:ℕ):ℤ) ∧
      Rate (fun z : ℍ => mckayThompsonFun g (σ • z)) r ∧
      Rate (fun z : ℍ => mckayThompsonFun g (heckePoint 1 p j one_pos hp.pos (δ • z))) (1/p*r) := by
  have c := (coprime_column δ).add_mul_right_left (j:ℤ)
  have d : (p:ℤ) ∣ δ 1 0 := den.symm ▸ Int.natCast_dvd_natCast.mpr pd
  obtain ⟨σ,a,b⟩ := primitive_column ((c.of_isCoprime_of_dvd_right d).mul_right c)
  obtain ⟨r,h⟩ := moon_rate g σ
  refine ⟨σ,r,by rw [b,den,Nat.cast_mul],h,?_⟩
  let B := heckeShiftGL p j hp.pos * mapGL ℝ δ
  have e : B.det.val = p := by
    unfold B
    rw [map_mul,Units.val_mul,det_val_mapGL,mul_one,Matrix.GeneralLinearGroup.val_det_apply,
      Matrix.det_fin_two,heckeShiftGL_val]
    simp
  have col (i) : B i 0 = 1 * (mapGL ℝ σ) i 0 := by
    change ((heckeShiftGL p j hp.pos).val * (mapGL ℝ δ).val) i 0 = _
    rw [Matrix.mul_apply,Fin.sum_univ_two,heckeShiftGL_val,one_mul]
    change _ = ((σ i 0 : ℤ):ℝ)
    fin_cases i
    · simp [a]
    · simp [b]
  have t := column_rate σ h B (by rw [e]; exact_mod_cast hp.pos) 1 col
  rw [e,one_pow] at t
  simp only [heckePoint_shift_eq_smul]
  unfold B at t
  simp only [mul_smul] at t
  exact t

theorem scale_rate (g : AutVnat) (hp : p.Prime) (pd : p ∣ s) (den : δ 1 0 = s) :
    ∃ (σ : SL(2,ℤ)) (r : ℝ), σ 1 0 = ((s/p:ℕ):ℤ) ∧
      Rate (fun z : ℍ => mckayThompsonFun g (σ • z)) r ∧
      Rate (fun z : ℍ => mckayThompsonFun g (heckePoint p 1 0 hp.pos one_pos (δ • z))) (p*r) := by
  have d : (p:ℤ) * ((s/p:ℕ):ℤ) = δ 1 0 := by rw [← Nat.cast_mul,Nat.mul_div_cancel' pd,den]
  obtain ⟨σ,a,b⟩ := primitive_column ((coprime_column δ).of_isCoprime_of_dvd_right
    (show ((s/p:ℕ):ℤ) ∣ δ 1 0 from ⟨p,by rw [mul_comm,d]⟩))
  obtain ⟨r,h⟩ := moon_rate g σ
  refine ⟨σ,r,b,h,?_⟩
  let B := heckeScaleGL p hp.pos * mapGL ℝ δ
  have e : B.det.val = p := by
    unfold B
    rw [map_mul,Units.val_mul,det_val_mapGL,mul_one,Matrix.GeneralLinearGroup.val_det_apply,
      Matrix.det_fin_two,heckeScaleGL_val]
    simp
  have col (i) : B i 0 = (p:ℝ) * (mapGL ℝ σ) i 0 := by
    change ((heckeScaleGL p hp.pos).val * (mapGL ℝ δ).val) i 0 = _
    rw [Matrix.mul_apply,Fin.sum_univ_two,heckeScaleGL_val]
    change _ = (p:ℝ)*((σ i 0 : ℤ):ℝ)
    fin_cases i
    · simp [a]
    · simp [b]
      exact_mod_cast d.symm
  have pos : (0:ℝ) < p := by exact_mod_cast hp.pos
  have t := column_rate σ h B (e.symm ▸ pos) p col
  rw [e,sq, mul_div_cancel_right₀ _ pos.ne'] at t
  simp only [heckePoint_scale_eq_smul]
  unfold B at t
  simp only [mul_smul] at t
  exact t

#print axioms shift_rate
#print axioms scale_rate
end MonsterRoute.Modular
end

/-! Replication forces any excessive pole to propagate. The
denominator-one estimate is the only local input. -/
noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}

open VOA.Moonshine AutMonster

def occurs (g : AutVnat) (n s : ℕ) (r : ℝ) : Prop :=
  ∃ (k : ℕ) (δ : SL(2,ℤ)), orderOf (g^k) = n ∧ δ 1 0 = s ∧
    Rate (fun z : ℍ => mckayThompsonFun (g^k) (δ • z)) r

theorem bounded_rates (g : AutVnat) : ∃ B : ℝ, ∀ n s r, occurs g n s r → r ≤ B := by
  have h (u : AutVnat) : ∃ B : ℝ, ∀ (δ : SL(2,ℤ)) (r : ℝ),
      Rate (fun z : ℍ => mckayThompsonFun u (δ • z)) r → r ≤ B := by
    obtain ⟨_,_,G,H⟩ := M8.conwayNortonConjecture_holds u
    exact bounded_cusps G H
  choose b hb using fun i : Fin (orderOf g) => h (g^i.val)
  obtain ⟨B,hB⟩ := (Set.finite_range b).bddAbove
  refine ⟨B,?_⟩
  rintro _ _ r ⟨k,δ,_,_,t⟩
  let i : Fin (orderOf g) := ⟨k % orderOf g, Nat.mod_lt _ (M8.autVnat_isOfFinOrder g).orderOf_pos⟩
  apply (hb i δ r _).trans (hB ⟨i,rfl⟩)
  simpa only [i,pow_mod_orderOf] using t

theorem moon_propagates (g : AutVnat) : propagates (occurs g) := by
  rintro _ s r ⟨k,δ,rfl,den,w⟩ pos p hp pd
  let u := g^k
  have pp : (0:ℝ) < p := by exact_mod_cast hp.pos
  obtain ⟨σ,t,e,v,h⟩ := scale_rate (u^p) hp pd den
  by_cases big : r ≤ t
  · right
    refine ⟨orderOf (u^p),t,⟨k*p,σ,by rw [pow_mul],e,by rw [pow_mul]; exact v⟩,big,?_⟩
    exact orderOf_le_of_pow_eq_one (mul_pos hp.pos (M8.autVnat_isOfFinOrder (u^p)).orderOf_pos)
      (by rw [pow_mul]; exact pow_orderOf_eq_one _)
  left
  by_contra no
  obtain ⟨c,l,n⟩ := w.term
  obtain ⟨P,m,d,id⟩ := completelyReplicable_holds u p hp.pos
  apply dominant pos l (n pos) P m d
    (fun z => mckayThompsonFun (u^p) (heckePoint p 1 0 hp.pos one_pos (δ • z)))
    (fun j z => mckayThompsonFun u (heckePoint 1 p j one_pos hp.pos (δ • z)))
  · intro z
    rw [add_comm]
    simpa only [pow_one,u] using (id (δ • z)).trans
      (heckeSum_prime (fun a => mckayThompsonFun (u^a)) hp (δ • z))
  · exact h.slower (mul_lt_mul_of_pos_left (lt_of_not_ge big) pp)
  intro j _
  obtain ⟨τ,x,b,w,y⟩ := shift_rate u hp pd den j
  have lt : x < (p:ℝ)^2*r := lt_of_not_ge fun ge => no ⟨x,⟨k,τ,rfl,b,w⟩,ge⟩
  apply y.slower
  rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ pp]
  convert lt using 1
  ring

theorem global_rate (g : AutVnat)
    (first : ∀ k (δ : SL(2,ℤ)), δ 1 0 = 1 → ∀ r : ℝ,
      Rate (fun z : ℍ => mckayThompsonFun (g^(k:ℕ)) (δ • z)) r → (orderOf (g^k):ℝ)*r ≤ 1)
    (k : ℕ) (δ : SL(2,ℤ)) {s : ℕ} (pos : 0 < s) (den : δ 1 0 = s)
    {r : ℝ} (h : Rate (fun z : ℍ => mckayThompsonFun (g^k) (δ • z)) r) :
    (orderOf (g^k):ℝ)*r ≤ s := by
  apply rate_bound (bounded_rates g) _ (moon_propagates g) ⟨k,δ,rfl,den,h⟩ pos
  rintro _ r ⟨j,σ,rfl,d,t⟩
  exact first j σ (by simpa using d) r t

#print axioms global_rate
end MonsterRoute.Modular
end
