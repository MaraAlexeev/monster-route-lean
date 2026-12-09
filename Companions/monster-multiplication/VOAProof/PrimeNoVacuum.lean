import PrimePhaseSimple
import FaithfulVector

/-! A nonidentity twist cannot contain a nonzero vector killed by
translation. Truncation and the derivative identity would force every
moving field to annihilate it. This rules out a fixed vacuum directly. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra Products Fractional Module PowerSectors.Desc
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {X U : Obj} {g : Aut X.V} {n i : ℕ} [NeZero n]

private theorem derivative (s : Sample g n) (per : g^n = 1) (u k x)
    (z : s.twist.YM X.V.conformalVector 0 x = 0) :
    s.twist.YM X.V.conformalVector 0 (s.twist.YM u k x) =
      -((k:ℂ)/n) • s.twist.YM u (k-n) x := by
  have e : X.V.conformalVector ∈ g.twistedEigenspace n 0 := by
    rw [← phase_eq,pow_zero]
    exact fixed.mpr g.map_omega
  have t := s.twist.jacobi 0 _ e u x 0 0 k (by simp)
  rw [finsum_eq_single _ 0,finsum_eq_single _ 0] at t
  · have a : X.V.smul X.V.conformalVector 0 u = X.V.T u := by
      rw [X.V.T_eq_Lneg1]; rfl
    rw [← translate_all s.twist (NeZero.pos n) per]
    simpa [negOnePow,cbinom,z,a] using t
  · intro j ne
    have h : cbinom ((0:ℤ):ℂ) j = cbz 0 j := by
      rw [cbz_apply_nonneg _ (by positivity),Int.toNat_natCast];rfl
    rw [cbz_zero_left,ite_eq_right (by omega),Int.cast_zero] at h
    rw [Int.cast_zero,zero_div,h,zero_smul]
  · intro j ne
    rw [cbz_zero_left,ite_eq_right ne,mul_zero,zero_smul]

private theorem integral_modes (s : Sample g n) (per : g^n = 1)
    {x} (z : s.twist.YM X.V.conformalVector 0 x = 0)
    (u m) (live : s.twist.YM u m x ≠ 0) : (n:ℤ) ∣ m := by
  by_contra no
  have up (j : ℕ) : s.twist.YM u (m+j*n) x ≠ 0 := by
    induction j with
    | zero => simpa using live
    | succ j ih =>
      let k : ℤ := m+(j.succ:ℤ)*n
      have ne : k ≠ 0 := fun h => no ⟨-(j.succ:ℤ),by unfold k at h;linear_combination h⟩
      have e := derivative s per u k x z
      rw [show k-(n:ℤ) = m+j*n by unfold k;push_cast;ring] at e
      intro h
      rw [show s.twist.YM u k x = 0 from h,map_zero] at e
      have nz : -((k:ℂ)/n) ≠ 0 := neg_ne_zero.mpr
        (div_ne_zero (Int.cast_ne_zero.mpr ne) (Nat.cast_ne_zero.mpr (NeZero.ne n)))
      exact smul_ne_zero nz ih e.symm
  obtain ⟨b,hb⟩ := s.twist.truncation u x
  exact up (b-m).toNat (hb _ (by
    have h := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ n from by exact_mod_cast NeZero.pos n)
      (Int.natCast_nonneg (b-m).toNat)
    omega))

theorem translation_nonzero (s : Sample g n) (per : g^n = 1) (moving : g ≠ 1)
    (simple : X.V.IsSimple) {x} (nx : x ≠ 0) :
    s.twist.YM X.V.conformalVector 0 x ≠ 0 := by
  intro z
  apply moving
  have all : Products.part g 1 = ⊤ := by
    apply Fractional.split (NeZero.pos n) per
    intro j u hu
    by_cases nu : u = 0
    · rw [nu];exact zero_mem _
    obtain ⟨m,h⟩ := faithful_vector s.twist (NeZero.pos n) per simple nx nu
    have d := integral_modes s per z u m h
    have e : (n:ℤ) ∣ m+j := Int.dvd_iff_emod_eq_zero.mpr
      (Classical.byContradiction fun t => h (by rw [s.twist.support _ _ hu _ t,LinearMap.zero_apply]))
    have q : n ∣ j := Int.natCast_dvd_natCast.mp ((dvd_add_right d).mp e)
    rw [← phase_eq,((primitive (NeZero.pos n)).pow_eq_one_iff_dvd _).mpr q] at hu
    exact hu
  apply Aut.ext
  exact LinearEquiv.ext (fun u => fixed.mp (show u ∈ Products.part g 1 from all.ge trivial))

/-- Positivity descends from any positive fixed copy to every
nonidentity power twist. No ordinary list or sample existence is used. -/
theorem sample_positive (I : FixedCopy U.V g) (positive : Positive U)
    (hx : Good X) (per : g^n = 1) (moving : g^i ≠ 1) (s : Sample (g^i) n) :
    0 < s.w.re := by
  obtain ⟨P⟩ := ground_lift s hx per
  let S := (P.space I 1).carrier
  let M := (restricted I s).submodule (P.space I 1)
  have ir : M.IsIrreducible :=
    P.simple I per one_ne_zero ⟨P.v,P.nz,by rw [P.fix,one_smul]⟩
  obtain ⟨w,low,m⟩ := M.exists_isLowestWeight_of_irreducible ir
  let B : LWModule U.V := { carrier := S, isMod := M, h := w, isLow := low, realized := m }
  let v : S := ⟨P.v,End.mem_eigenspace_iff.mpr (by rw [P.fix,one_smul])⟩
  have live : M.weight s.w ≠ ⊥ := by
    have a : v ∈ M.weight s.w := P.mem
    exact fun z => P.nz (congrArg Subtype.val (show v = 0 from z.le a))
  obtain ⟨k,e⟩ := low _ live
  by_contra! bad
  have le : w.re ≤ 0 := by
    rw [e,Complex.add_re,Complex.natCast_re] at bad
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  obtain ⟨f,act⟩ := positive B ir le
  let x : S := f.symm U.V.vacuum
  have vac : U.V.vacuum ≠ 0 := fun z => hx.1 (by rw [← I.j.hom.map_vacuum,z,map_zero])
  have nx : x.val ≠ 0 := fun z => vac (by
    rw [← f.apply_symm_apply U.V.vacuum,show f.symm U.V.vacuum = 0 from Subtype.ext z,map_zero])
  have zero : mode (B.isMod.YM U.V.conformalVector) 0 x = 0 := by
    apply f.injective
    rw [act,show f x = _ from f.apply_symm_apply _,map_zero]
    change U.V.L (-1) U.V.vacuum = 0
    rw [← U.V.T_eq_Lneg1,PreVertexAlgebra.T_vacuum]
  have p : (g^i)^n = 1 := by rw [← pow_mul,mul_comm,pow_mul,per,one_pow]
  apply translation_nonzero s p moving hx.2.1.simple nx
  have a : mode ((restricted I s).YM U.V.conformalVector) 0 x.val = 0 :=
    congrArg S.subtype zero
  rwa [restricted_apply,I.j.conformal,mul_zero] at a

#print axioms sample_positive
#print axioms translation_nonzero
end MonsterRoute.Canonical.Subdivision
