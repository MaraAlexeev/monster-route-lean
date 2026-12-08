import ShiftFormula

/-! Vacuum, truncation, and the sign of the fractional mode index.
The eigenvalue convention in LeanVOA is exp(−2πir/30), so the
allowed index is −r modulo 30. -/
noncomputable section
namespace MonsterRoute.Neighbour.Li
open VOA VOA.LatGen VOA.CartanLattices Module Canonical
local notation "V" => start 3

private theorem by_block (P : FockSpace → Prop) (basic : ∀ p, ∀ x ∈ bigradα triple p, P x)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b)) (a : FockSpace) : P a := by
  have h : a ∈ ⨆ p, bigradα triple p := by rw [bigradα_iSup_eq_top]; trivial
  induction h using Submodule.iSup_induction' with
  | mem p x hx => exact basic p x hx
  | zero => exact zero
  | add _ _ _ _ h k => exact add _ _ h k

theorem vacuum (j : ℕ) (k : ℤ) :
    fields j (V).vacuum k = if k = -30 then 1 else 0 := by
  have hv : (V).vacuum ∈ bigradα triple (0,0) := by
    rw [bigradα_zero_zero]
    exact Submodule.mem_span_singleton_self _
  by_cases d : 30 ∣ k
  · obtain ⟨n,rfl⟩ := d
    have off : offset j (0,0) = 0 := by simp [offset]
    have t := at_mode j hv n
    rw [off,sub_zero] at t
    rw [t]
    simp only [Int.toNat_zero,zero_add,Finset.range_one,Finset.sum_singleton,coeff,
      End.one_apply,Nat.cast_zero,sub_zero]
    apply LinearMap.ext
    intro x
    change (V).smul (V).vacuum n x = _
    rw [PreVertexAlgebra.smul_vacuum_left]
    split_ifs <;> simp_all; omega
  · rw [on_block j hv,ite_eq_right (by omega : k ≠ -30)]
    simp [block,offset,d]

theorem truncation (j : ℕ) (u x : FockSpace) :
    ∃ K : ℤ, ∀ k ≥ K, fields j u k x = 0 := by
  refine by_block (fun a => ∃ K : ℤ, ∀ k ≥ K, fields j a k x = 0) ?_
    ⟨0,by simp⟩ ?_ u
  · intro p a ha
    choose n hn using fun l => (V).toPreVertexAlgebra.smul_eventually_zero (coeff j l a) x
    let s := Finset.range (p.1.toNat+1)
    obtain ⟨b,hb⟩ := (s.finite_toSet.image (fun l => n l + (l:ℤ))).bddAbove
    refine ⟨30*(b+1)-offset j p,fun k big => ?_⟩
    rw [on_block j ha]
    simp only [block,LinearMap.coe_mk,AddHom.coe_mk]
    split
    · rw [LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun l hl => ?_
      have le : n l + (l:ℤ) ≤ b := hb ⟨l,hl,rfl⟩
      exact hn l _ (by omega)
    · rfl
  · rintro a b ⟨r,hr⟩ ⟨s,hs⟩
    exact ⟨max r s,fun k hk => by
      rw [map_add,Pi.add_apply,LinearMap.add_apply,hr k (by omega),hs k (by omega),add_zero]⟩

private theorem phase_power (i : ℕ) {p : Index} {a} (ha : a ∈ bigradα triple p) :
    (principalShift ^ i) a = (zeta : ℂ) ^ ((i:ℤ)*F diagonal p.2) • a := by
  obtain ⟨q,_,rfl⟩ := ha
  rw [mkEα_apply,principalShift,← map_pow]
  change charLat triple (phase (zeta ^ i)) (latStateGen triple q p.2) = _
  rw [charLat_latStateGen triple _ (copies_pos e8_posDef 3)]
  change (((zeta ^ i) ^ F diagonal p.2 : ℂˣ) : ℂ) • _ = _
  rw [← zpow_natCast,← zpow_mul,Units.val_zpow_eq_zpow_val]
  rfl

private theorem period (k : ℤ) : (zeta : ℂ)^k = 1 ↔ (30:ℤ) ∣ k := by
  have e : orderOf zeta = 30 := (orderOf_injective torus torus_injective zeta).symm.trans shift_period
  rw [← Units.val_zpow_eq_zpow_val,← Units.val_one (α := ℂ),Units.val_inj,
    ← orderOf_dvd_iff_zpow_eq_one,e]
  norm_num

private theorem phase_mode {i : ℕ} (le : i ≤ 30) (a : FockSpace) (k : ℤ) :
    fields (30-i) ((principalShift ^ i) a) k = (zeta : ℂ)^k • fields (30-i) a k := by
  refine by_block (fun x => fields (30-i) ((principalShift ^ i) x) k =
    (zeta : ℂ)^k • fields (30-i) x k) ?_ (by simp) ?_ a
  · intro p x hx
    rw [phase_power i hx,map_smul,Pi.smul_apply]
    by_cases h : 30 ∣ k + offset (30-i) p
    · have d : 30 ∣ k - (i:ℤ)*F diagonal p.2 := by
        unfold offset at h
        rw [Nat.cast_sub le,Nat.cast_ofNat,sub_mul] at h
        omega
      have eq : (zeta : ℂ) ^ (k - (i:ℤ)*F diagonal p.2) = 1 := by
        rw [period]
        exact d
      rw [zpow_sub₀ (zeta_primitive.ne_zero (by decide)),div_eq_one_iff_eq
        (zpow_ne_zero _ (zeta_primitive.ne_zero (by decide)))] at eq
      rw [eq]
    · rw [on_block _ hx]
      simp [block,h]
  · intro a b ha hb
    rw [map_add,map_add,Pi.add_apply,ha,hb,map_add,Pi.add_apply,smul_add]

theorem support {i : ℕ} (le : i ≤ 30) (r : ℕ) (u : FockSpace)
    (hu : u ∈ (principalShift ^ i).twistedEigenspace 30 r)
    (k : ℤ) (bad : (k+r)%30 ≠ 0) : fields (30-i) u k = 0 := by
  have e : (principalShift ^ i) u = (zeta : ℂ)^(-(r:ℤ)) • u := by
    have m := End.mem_eigenspace_iff.mp hu
    change (principalShift ^ i) u = _ at m
    rw [m]
    congr 1
    change Complex.exp _ = Complex.exp _ ^ (-(r:ℤ))
    rw [← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  have t := phase_mode le u k
  rw [e,map_smul,Pi.smul_apply] at t
  by_contra ne
  have eq : (zeta : ℂ)^(-(r:ℤ)) = (zeta : ℂ)^k :=
    by
      by_contra h
      apply ne
      apply LinearMap.ext
      intro x
      have m := LinearMap.congr_fun t x
      rw [LinearMap.smul_apply,LinearMap.smul_apply] at m
      change fields (30-i) u k x = 0
      by_contra nz
      exact h (smul_left_injective ℂ nz m)
  have z : (zeta : ℂ)^(k+r) = 1 := by
    rw [zpow_add₀ (zeta_primitive.ne_zero (by decide)),← eq,zpow_neg,
      inv_mul_cancel₀ (zpow_ne_zero _ (zeta_primitive.ne_zero (by decide)))]
  rw [period] at z
  exact bad (Int.emod_eq_zero_of_dvd z)

#print axioms vacuum
#print axioms truncation
#print axioms support
end MonsterRoute.Neighbour.Li
