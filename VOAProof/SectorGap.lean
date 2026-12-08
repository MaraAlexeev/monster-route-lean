import FiniteTargets

/-! The energy grading is forced by the fixed conformal vector. In particular a generator twist of a current-free extension has no weight-one states. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products
set_option maxHeartbeats 900000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N : ℕ} (T : TwistedModule g N M)

open Canonical VOA.Moonshine VOA.Moonshine.AutMonster
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {B : Type} [AddCommGroup B] [Module ℂ B] {W : VertexOperatorAlgebra B}
  {z : Aut W} {r : ℂ} {i : ℕ}

theorem lift_weight (pos : 0 < N) (per : z^N = 1) (nz : r ≠ 0) (rt : r^N = 1)
    (e : ExtendsFixed g W) (R : TwistedModule (g^i) N M) (p : B →ₗ[ℂ] M)
    (inter : ∀ u j x, p (W.smul (e.f u) j x) = R.YM u.val ((N:ℤ)*j) (p x))
    (phase : ∀ x, p (z x) = r • p x)
    (inj : ∀ x, z x = r • x → p x = 0 → x = 0)
    (d : ℤ) {x : M} (h : x ∈ LinearMap.range p) (w : x ∈ R.weight (d:ℂ)) :
    ∃ y ∈ W.grading d, y ∈ part z r ∧ p y = x := by
  obtain ⟨b,rfl⟩ := h
  let y := avg z N r b
  have hy : y ∈ part z r := avg_mem per nz rt b
  have nn : (N:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have eq (k : ℕ) : p ((z^k) b) = r^k • p b := by
    induction k with
    | zero => rw [pow_zero,pow_zero,one_smul]; rfl
    | succ k ih => rw [pow_succ',Aut.mul_apply,phase,ih,smul_smul,pow_succ']
  have py : p y = p b := by
    simp only [y,avg_val,map_smul,map_sum,eq,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ nz),
      one_smul,Finset.sum_const,Finset.card_range,← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ nn]
  refine ⟨y,?_,hy,py⟩
  rw [Deform.grading_eq_L_zero_eigenspace,End.mem_eigenspace_iff]
  change W.smul W.conformalVector 1 y = (d:ℂ) • y
  apply sub_eq_zero.mp
  apply inj
  · rw [map_sub,z.map_smul',z.map_omega,map_smul,mem.mp hy,smul_sub,smul_comm r (d:ℂ)]
    rw [PreVertexAlgebra.smul_smul_right]
  · rw [map_sub,← e.conformal,inter,mul_one,map_smul,py]
    exact sub_eq_zero.mpr (R.L0_weight _ _ w)

theorem no_massless (pos : 0 < N) (per : z^N = 1) (nz : r ≠ 0) (rt : r^N = 1)
    (e : ExtendsFixed g W) (R : TwistedModule (g^i) N M) (p : B →ₗ[ℂ] M)
    (inter : ∀ u j x, p (W.smul (e.f u) j x) = R.YM u.val ((N:ℤ)*j) (p x))
    (phase : ∀ x, p (z x) = r • p x)
    (inj : ∀ x, z x = r • x → p x = 0 → x = 0)
    (sel : Selected g R (LinearMap.range p)) (gen : i.Coprime N) (quiet : W.grading 1 = ⊥) :
    R.weight 1 = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  have w : x ∈ R.weight ((1:ℤ):ℂ) := by simpa using hx
  have h : x ∈ LinearMap.range p := by rw [sel.1 gen]; exact Submodule.mem_iSup_of_mem 1 w
  obtain ⟨y,hy,_,rfl⟩ := lift_weight pos per nz rt e R p inter phase inj 1 h w
  rw [quiet,Submodule.mem_bot] at hy
  simp [hy]

#print axioms lift_weight
#print axioms no_massless
end MonsterRoute.Fractional
