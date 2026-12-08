import InverseRows
import VOA.Huang.FusionTop


/-! A nonzero vector at the bottom of a row has a partner at the
same weight in the inverse row. -/
noncomputable section
namespace MonsterRoute.Opposite
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
open PowerSectors PowerSectors.Desc VOA.LogTensor
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {V : VertexOperatorAlgebra A} {g : Aut V} {n i j : ℕ} [NeZero n]
    (s : Sample (g^i) n) (t : Sample (g^j) n)
local notation "pos" => (NeZero.pos n)
local notation "U" => (orbifoldVOA (Subgroup.zpowers g))
local notation "X" => (fixedRow s pos)
local notation "Y" => (fixedRow t pos)


open VOA.LogSkew VOA.Huang.LiRegular

theorem Identification.partner (D : Identification s t) (per : g^n = 1)
    {w x} (hx : x ∈ s.twist.weight w) (ne : x ≠ 0) :
    ∃ y ∈ t.twist.weight w, pair X (D.iso y) x = 1 := by
  obtain ⟨f,hf,one⟩ := detects X (w := w) (x := x) hx ne
  obtain ⟨y,rfl⟩ := D.iso.surjective f
  refine ⟨y,(weight_iff _ _ _).mpr (D.iso.injective ?_),one⟩
  rw [D.intertwine,map_smul]
  exact Opposite.energy X s.twist (by rw [pow_right_comm,per,one_pow]) rfl _ _ hf

theorem ground_short (per : g^n = 1) : L1m X s.x = 0 := by
  change mode (restrictedY s (U).conformalVector) 2 s.x = 0
  rw [restricted_mode]
  have h := shifts s.twist pos (by rw [pow_right_comm,per,one_pow])
    V.conformal_mem s.mem (2*n)
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [show s.w+((2:ℤ):ℂ)-((2*(n:ℤ):ℤ):ℂ)/n-1 = s.w-1 by push_cast;field_simp;ring] at h
  have bot : s.twist.weight (s.w-1) = ⊥ := by
    by_contra ne
    have t := s.low _ ne
    rw [Complex.sub_re,Complex.one_re] at t
    linarith
  rw [bot,Submodule.mem_bot] at h
  exact h

theorem skew_vacuum (per : g^n = 1) (x : s.carrier) :
    (omegaEquiv _ _ _ 0 (horizontalIO s pos per)).val (-1) 0 x V.vacuum =
      omegaPhase 0 (-1) • x := by
  let L := horizontalIO s pos per
  have read (a : ℕ) :
      L.val (-1+a) 0 V.vacuum x = if a = 0 then x else 0 := by
    change horizontal s _ V.vacuum x = _
    have nn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
    rw [show (-1:ℂ)+a = (((-1+(a:ℤ))*n:ℤ):ℂ)/n by push_cast;field_simp,
      on_grid pos,s.twist.vacuum_YM]
    have nz : (n:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
    have eq : (-1+(a:ℤ))*n = -(n:ℤ) ↔ a = 0 := by
      rw [show -(n:ℤ) = -1*n by ring,mul_left_inj' nz]
      omega
    by_cases h : a = 0
    · rw [ite_eq_left (eq.mpr h),ite_eq_left h];rfl
    rw [ite_eq_right (mt eq.mp h),ite_eq_right h];rfl
  rw [skew_plain L 0 (fun _ _ => rfl),L.property.skewK_eq_sum _ _ _ _ _ 1
    (fun a ha => (read a).trans (ite_eq_right (by omega))),sum_range_one,read]
  simp [sc]

#print axioms Identification.partner
#print axioms skew_vacuum
end MonsterRoute.Opposite
end


/-! A genuine intertwining operator between opposite twisted rows.
At the bottom its prescribed coefficient is a nonzero vacuum multiple. -/
noncomputable section
namespace MonsterRoute.Opposite
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
open PowerSectors PowerSectors.Desc VOA.LogTensor
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {V : VertexOperatorAlgebra A} {g : Aut V} {n i j : ℕ} [NeZero n]
    (s : Sample (g^i) n) (t : Sample (g^j) n)
local notation "pos" => (NeZero.pos n)
local notation "U" => (orbifoldVOA (Subgroup.zpowers g))
local notation "X" => (fixedRow s pos)
local notation "Y" => (fixedRow t pos)


open VOA.LogSkew VOA.Huang.ATransform VOA.Huang.LiRegular

def oppositeIO (D : Identification s t) (per : g^n = 1) (F : ModuleForm (fixedSource g)) :
    IntertwiningOperator X Y (fixedSource g) :=
  let B := omegaEquiv _ _ _ 0 (horizontalIO s pos per)
  let Z := atransMap X (fixedSource g) X (ordEquiv _ _ _ B)
  let L := (ordEquiv X (contragredientModule X) (contragredientModule (fixedSource g))).symm Z
  ordEquiv _ _ _ (postcompose (fromDual F)
    (precompose (ident (X).toWeakModule) (Identification.hom s t D per) L))

theorem pole_read (D : Identification s t) (per : g^n = 1) (F : ModuleForm (fixedSource g))
    (y : t.carrier) :
    F.β ((oppositeIO s t D per F).val (2*s.w-1) s.x y) V.vacuum =
      VOA.Huang.ATransform.phase s.w •
        (omegaPhase 0 (-1) • pair X (D.iso y) s.x) := by
  let B := omegaEquiv _ _ _ 0 (horizontalIO s pos per)
  let Z := ordEquiv X (fixedSource g) X B
  let a := atrans X (fixedSource g) X Z.val (2*s.w-1) s.x (D.iso y)
  change F.β (F.contraEquiv.toLinearEquiv.symm a) V.vacuum = _
  rw [← F.dualPairing_Φ]
  change dualPairing (fixedSource g) V.vacuum
    (F.contraEquiv.toLinearEquiv (F.contraEquiv.toLinearEquiv.symm a)) = _
  rw [LinearEquiv.apply_symm_apply]
  have stop (j : ℕ) (hj : j ≥ 1) : (L1m X ^ j) s.x = 0 := by
    cases j with
    | zero => omega
    | succ j => rw [pow_succ,End.mul_apply,ground_short s per,map_zero]
  have hx : s.x ∈ (X).weight s.w := s.mem
  unfold a
  rw [atrans_pairing Z.property _ hx,twI_apply_eq_sum _ _ _ _ stop,sum_range_one,pair_value]
  simp only [Nat.factorial_zero,Nat.cast_one,inv_one,one_smul,pow_zero,End.one_apply,
    Nat.cast_zero,sub_zero,show 2*s.w-(2*s.w-1)-2 = -1 by ring,map_smul]
  change _ • pair X (D.iso y) (B.val (-1) 0 s.x V.vacuum) = _
  rw [skew_vacuum s per,map_smul]

theorem pole (D : Identification s t) (per : g^n = 1) (F : ModuleForm (fixedSource g)) :
    ∃ y ∈ t.twist.weight s.w, y ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧
      (oppositeIO s t D per F).val (2*s.w-1) s.x y = c • V.vacuum := by
  obtain ⟨y,hy,one⟩ := Identification.partner s t D per s.mem s.ne
  have ny : y ≠ 0 := fun e => by simp [e] at one
  let J := oppositeIO s t D per F
  have live : J.val (2*s.w-1) s.x y ≠ 0 := by
    intro zero
    have a := pole_read s t D per F y
    rw [show (oppositeIO s t D per F).val _ _ _ = 0 from zero,
      map_zero,LinearMap.zero_apply,one] at a
    exact smul_ne_zero (VOA.Huang.ATransform.phase_ne_zero _)
      (smul_ne_zero (omegaPhase_ne_zero _ _) one_ne_zero) a.symm
  have m := VOA.Huang.FusionTop.mem_weight J.property
    (show s.x ∈ (X).weight s.w from s.mem) (show y ∈ (Y).weight s.w from hy) (2*s.w-1)
  change J.val _ _ _ ∈ adjWeight V _ at m
  rw [show s.w+s.w-(2*s.w-1)-1 = ((0:ℤ):ℂ) by push_cast;ring,
    adjWeight_cast,V.vacuum_grade,Submodule.mem_span_singleton] at m
  obtain ⟨c,hc⟩ := m
  exact ⟨y,hy,ny,c,fun e => live (by rw [← hc,e,zero_smul]),hc.symm⟩

#print axioms pole
end MonsterRoute.Opposite
end
