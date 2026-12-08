import VOA.Huang.HuangODEContra
import VOA.Huang.BuhlSpanningMain
import VOA.Huang.HuangODEIterate

/-! The regular equations for both channels of ordinary
intertwiners need only C₂ cofiniteness for irreducible external
modules. The intermediate ordinary module is unrestricted. -/
noncomputable section
namespace MonsterRoute.Channels
open VOA VOA.Huang VOA.Huang.Convergence VOA.Huang.MatrixCoeff
open VOA.Huang.HuangODEProduct VOA.Huang.HuangODEIterate
open VOA.Huang.HuangODEC1 VOA.Huang.HuangODEDual VOA.Huang.HuangODEContra
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

def Regular (a : ℂ) (s : ℤ → ℂ) : Prop :=
  ∃ b : ℤ, (∀ n, n < b → s n = 0) ∧ ∃ G : PowerSeries ℂ,
    RatFuchsian a 0 G ∧ ∀ i : ℕ, PowerSeries.coeff i G = s (b+i)

variable {V : Type} [AddCommGroup V] [Module ℂ V] {W : VertexOperatorAlgebra V}

theorem module_data (c : C2Cofinite W) : ModuleC1Data W :=
  moduleC1Data_of_C2 (BuhlSpanning.moduleC2Cofinite_of_irreducibleLW c)
    (moduleDualC1Data_of_contragredientC2 (fun P h =>
      BuhlSpanning.moduleC2Cofinite_of_irreducibleLW c (contraLW P) (contraLW_isIrreducibleLW h)))

variable {P Q R S : LWModule W} {M : Type} [AddCommGroup M] [Module ℂ M] {T : OrdVModule W M}
    (c : C2Cofinite W) (p : P.IsIrreducibleLW) (q : Q.IsIrreducibleLW)
    (r : R.IsIrreducibleLW) (s : S.IsIrreducibleLW)
    {u : P.carrier} {v : Q.carrier} {x : R.carrier} {i j k : ℂ}
    (a : u ∈ P.isMod.weight i) (b : v ∈ Q.isMod.weight j) (d : x ∈ R.isMod.weight k)
    (f : S.carrier →ₗ[ℂ] ℂ) (σ ν : ℂ)
include c p q r s a b d

theorem product_regular {Y Z} (y : IsIntertwiningOperator P.isMod T S.isMod Y)
    (z : IsIntertwiningOperator Q.isMod R.isMod T Z) :
    Regular 1 (fun n => prodCoeff Y Z f u v x (σ-ν+n) (ν-n)) := by
  obtain ⟨m,h⟩ := z.truncation v x ν
  obtain ⟨⟨_,g⟩,_⟩ := module_data c P p
  obtain ⟨⟨_,h'⟩,_⟩ := module_data c Q q
  obtain ⟨⟨_,l⟩,_⟩ := module_data c R r
  obtain ⟨_,⟨_,w⟩⟩ := module_data c S s
  have base : IsBase Z v x (ν+m) := by
    intro n
    rw [show ν+m+((n:ℂ)+1) = ν+((m+n+1:ℤ):ℂ) by push_cast;ring]
    exact h _ (by omega)
  refine ⟨-m,?_,_,ratFuchsian_prodSeries_of_C1 (h₄':=i+j+k-σ-2) y z P.isLow Q.isLow
    R.isLow S.isLow g h' l w f a b d base 0,?_⟩
  · intro n hn
    unfold prodCoeff
    dsimp only
    rw [show ν-n = ν+((-n:ℤ):ℂ) by push_cast;ring,h _ (by omega),map_zero,map_zero]
  · intro n
    rw [coeff_prodSeries]
    push_cast
    ring_nf

theorem iterate_regular {Y Z} (y : IsIntertwiningOperator T R.isMod S.isMod Y)
    (z : IsIntertwiningOperator P.isMod Q.isMod T Z) :
    Regular (-1) (fun n => iterCoeff Y Z f u v x (ν-n) (σ-ν+n)) := by
  obtain ⟨m,h⟩ := z.truncation u v ν
  obtain ⟨⟨_,g⟩,_⟩ := module_data c P p
  obtain ⟨⟨_,h'⟩,_⟩ := module_data c Q q
  obtain ⟨⟨_,l⟩,_⟩ := module_data c R r
  obtain ⟨_,⟨_,w⟩⟩ := module_data c S s
  have base : IsBase Z u v (ν+m) := by
    intro n
    rw [show ν+m+((n:ℂ)+1) = ν+((m+n+1:ℤ):ℂ) by push_cast;ring]
    exact h _ (by omega)
  refine ⟨-m,?_,_,ratFuchsian_iterSeries_of_C1 (h₄':=i+j+k-σ-2) y z P.isLow Q.isLow
    R.isLow S.isLow g h' l w f a b d base 0,?_⟩
  · intro n hn
    unfold iterCoeff
    dsimp only
    rw [show ν-n = ν+((-n:ℤ):ℂ) by push_cast;ring,h _ (by omega)]
    simp
  · intro n
    rw [coeff_iterSeries]
    push_cast
    ring_nf

#print axioms product_regular
#print axioms iterate_regular
end MonsterRoute.Channels
