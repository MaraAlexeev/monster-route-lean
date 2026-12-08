import TraceSeparation
import FiniteZhu
import VOA.Modules.OrdSubmodule

/-! A test internal to a fixed algebra. Mod out by Zhu relations, linear
commutators of Zhu products, and the prescribed action of the conformal
vector on the lowest space. If the vacuum spans what is left, the lowest
trace determines every irreducible ordinary module at that weight. -/
noncomputable section
namespace MonsterRoute.Products
open VOA VOA.VertexOperatorAlgebra Module Fractional
set_option maxHeartbeats 1450000
set_option backward.isDefEq.respectTransparency false
variable {C M K : Type} [AddCommGroup C] [Module ℂ C] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup K] [Module ℂ K] {R : VertexOperatorAlgebra C} {d : ℂ}

def relations (R : VertexOperatorAlgebra C) (d : ℂ) : Submodule ℂ C :=
  Submodule.span ℂ ({R.vacuum} ∪ (O R : Set C) ∪
    {x | ∃ u v, x = zhuMul R u v - zhuMul R v u} ∪
    {x | ∃ u, x = zhuMul R R.conformalVector u - d • u})

theorem relations_zhu : O R ≤ relations R d := by
  intro x hx
  exact Submodule.subset_span (.inl (.inl (.inr hx)))

def lowTrace (P : OrdVModule R M) (d : ℂ) : C →ₗ[ℂ] ℂ :=
  letI := P.finrank d
  (finrank ℂ (P.weight d) : ℂ)⁻¹ • ((LinearMap.trace ℂ _).comp (rhoLW P d))

theorem lowTrace_unit (P : OrdVModule R M) (live : P.weight d ≠ ⊥) :
    lowTrace P d R.vacuum = 1 := by
  let := P.finrank d
  have : Nontrivial (P.weight d) := Submodule.nontrivial_iff_ne_bot.mpr live
  have nz : (finrank ℂ (P.weight d) : ℂ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℂ) (M := P.weight d)).ne'
  simp only [lowTrace,LinearMap.smul_apply,LinearMap.comp_apply,rhoLW_vacuum,
    LinearMap.trace_one,smul_eq_mul,inv_mul_cancel₀ nz]

theorem lowTrace_comm (P : OrdVModule R M) (low : IsLowestWeight P d) (u v) :
    lowTrace P d (zhuMul R u v - zhuMul R v u) = 0 := by
  let := P.finrank d
  have h : LinearMap.trace ℂ _ (rhoLW P d u * rhoLW P d v) =
      LinearMap.trace ℂ _ (rhoLW P d v * rhoLW P d u) := LinearMap.trace_comp_comm' _ _
  simp only [lowTrace,LinearMap.smul_apply,LinearMap.comp_apply,map_sub,rhoLW_zhuMul P low,h,
    sub_self]

theorem lowTrace_stress (P : OrdVModule R M) (low : IsLowestWeight P d) (u) :
    lowTrace P d (zhuMul R R.conformalVector u - d • u) = 0 := by
  have e : rhoLW P d R.conformalVector = d • (1 : End ℂ (P.weight d)) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [rhoLW_apply_coe,oMod_homogeneous P R.conformalVector_mem_grading_two]
    exact P.L0_weight d x x.property
  simp only [lowTrace,LinearMap.smul_apply,LinearMap.comp_apply,map_sub,map_smul,rhoLW_zhuMul P low,
    e,smul_mul_assoc,one_mul]
  rw [smul_comm,sub_self]

theorem lowTrace_agree (full : relations R d = ⊤)
    (P : OrdVModule R M) (Q : OrdVModule R K) (p : IsLowestWeight P d) (q : IsLowestWeight Q d)
    (lp : P.weight d ≠ ⊥) (lq : Q.weight d ≠ ⊥) :
    lowTrace P d = lowTrace Q d := by
  have h : relations R d ≤ LinearMap.ker (lowTrace P d - lowTrace Q d) := by
    apply Submodule.span_le.mpr
    intro x hx
    rw [SetLike.mem_coe,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    rcases hx with ((h|h)|⟨u,v,rfl⟩)|⟨u,rfl⟩
    · rw [Set.mem_singleton_iff.mp h,lowTrace_unit P lp,lowTrace_unit Q lq]
    · have a : rhoLW P d x = 0 := O_le_ker_rhoLW P p h
      have b : rhoLW Q d x = 0 := O_le_ker_rhoLW Q q h
      simp only [lowTrace,LinearMap.smul_apply,LinearMap.comp_apply,a,b,map_zero,smul_zero]
    · rw [lowTrace_comm P p,lowTrace_comm Q q]
    · rw [lowTrace_stress P p,lowTrace_stress Q q]
  exact LinearMap.ext fun x => sub_eq_zero.mp (show x ∈ LinearMap.ker (lowTrace P d - lowTrace Q d) from
    h (by rw [full]; trivial))

structure LowestModel (R : VertexOperatorAlgebra C) (M : Type) [AddCommGroup M] [Module ℂ M] (d : ℂ) where
  mod : OrdVModule R M
  low : IsLowestWeight mod d
  x : M
  mem : x ∈ mod.weight d
  ne : x ≠ 0
  simple : ∀ S : Submodule ℂ M, (∀ u k y, y ∈ S → mod.act u k y ∈ S) → S = ⊥ ∨ S = ⊤

namespace LowestModel
variable (P : LowestModel R M d)

def sample : Sample (1 : Aut R) 1 where
  carrier := M
  twist := P.mod.toTwisted
  simple := P.simple
  w := d
  low := by
    intro a h
    obtain ⟨k,rfl⟩ := P.low a h
    rw [Complex.add_re,Complex.natCast_re]
    exact le_add_of_nonneg_right (by positivity)
  x := P.x
  mem := P.mem
  ne := P.ne

theorem live : P.mod.weight d ≠ ⊥ := fun e => P.ne (e.le P.mem)

theorem trace_eq {i u} (hu : u ∈ R.grading i) :
    P.sample.groundTrace i u = lowTrace P.mod d u := by
  simp only [Sample.groundTrace,Nat.cast_one,mul_one,div_eq_inv_mul,lowTrace,
    LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul,rhoLW,LinearMap.coe_mk,AddHom.coe_mk,
    oMod_homogeneous P.mod hu]
  rfl

theorem unique (full : relations R d = ⊤) (Q : LowestModel R K d) : Same P.sample Q.sample :=
  same_of_ground_trace P.sample Q.sample (by decide) (by simp) (fun _ _ h => by
    rw [P.trace_eq h,Q.trace_eq h,lowTrace_agree full P.mod Q.mod P.low Q.low P.live Q.live])

end LowestModel
#print axioms LowestModel.unique
end MonsterRoute.Products
