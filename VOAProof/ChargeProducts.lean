import ChargeNorm
import VOA.Classification.COne.LatticeReconstruction

/-! The leading nonzero coefficient of a product adds charges. The
no-zero-divisors theorem is from LeanVOA's rank-one reconstruction,
where that particular argument is valid in arbitrary rank. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra Module
variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

structure Highest (χ : Dual ℂ (V.grading 1)) (x : A) : Prop where
  kill : ∀ (u : V.grading 1) (m : ℤ), 0 < m → V.smul u m x = 0
  eig : ∀ u : V.grading 1, V.smul u 0 x = χ u • x

def spectrum : Set (Dual ℂ (V.grading 1)) :=
  {χ | ∃ (n : ℤ) (x : A), x ∈ V.grading n ∧ x ≠ 0 ∧ Highest V χ x}

theorem charge_mem {χ} (h : χ ∈ charges V) : χ ∈ spectrum V := by
  obtain ⟨_,x,k,nz,e⟩ := h
  exact ⟨2,x,x.property,fun z => nz (Subtype.ext z),k,e⟩

variable {V} {χ ψ : Dual ℂ (V.grading 1)} {x y : A}

private theorem Highest.commute (h : Highest V χ x) (u : V.grading 1) (m k : ℤ) (y : A) :
    V.smul u m (V.smul x k y) - V.smul x k (V.smul u m y) =
      χ u • V.smul x (m+k) y := by
  have t := VHat.mode_commutator_vec V u x y m k
  rw [finsum_eq_single _ 0 (by
    intro i ne
    rcases lt_or_ge i 0 with neg | pos
    · rw [cbz_apply_neg _ neg,zero_smul]
    rw [h.kill u i (by omega),PreVertexAlgebra.smul_zero_left,smul_zero]),
    cbz_zero,one_smul,h.eig,sub_zero,PreVertexAlgebra.smul_smul_left] at t
  exact t

theorem leading_product (sr : StronglyRational V) (hx : Highest V χ x) (hy : Highest V ψ y)
    (xn : x ≠ 0) (yn : y ≠ 0) :
    ∃ k : ℤ, V.smul x k y ≠ 0 ∧ (∀ j, k < j → V.smul x j y = 0) ∧
      Highest V (χ+ψ) (V.smul x k y) := by
  obtain ⟨b,hb⟩ := V.regularity x y
  obtain ⟨k,nz,top⟩ := Int.exists_greatest_of_bdd (P := fun j => V.smul x j y ≠ 0)
    ⟨b,fun j ne => by by_contra! lt; exact ne (hb j (by omega))⟩ (by
      by_contra! z
      exact xn (Classification.COne.LatRec.eq_zero_of_smul_eq_zero sr.simple z yn))
  have vanish (j : ℤ) (lt : k < j) : V.smul x j y = 0 := by
    by_contra ne
    exact (not_le.mpr lt) (top j ne)
  refine ⟨k,nz,vanish,?_,?_⟩
  · intro u m pos
    have t := hx.commute u m k y
    rwa [hy.kill u m pos,PreVertexAlgebra.smul_zero_right,sub_zero,vanish (m+k) (by omega),smul_zero] at t
  · intro u
    have t := hx.commute u 0 k y
    rw [hy.eig,PreVertexAlgebra.smul_smul_right,zero_add] at t
    rw [LinearMap.add_apply,add_smul,← t,sub_add_cancel]

theorem spectrum_add (sr : StronglyRational V) (a : χ ∈ spectrum V) (b : ψ ∈ spectrum V) :
    χ + ψ ∈ spectrum V := by
  obtain ⟨n,x,m,nz,h⟩ := a
  obtain ⟨r,y,p,yn,g⟩ := b
  obtain ⟨k,t,_,q⟩ := leading_product sr h g nz yn
  exact ⟨_,_,V.smul_mem_grading m p k,t,q⟩

variable (F : Frame V)

theorem Frame.even_minimum (sr : StronglyRational V) (hol : Holomorphic V)
    (c : V.centralCharge = 24) (h : χ ∈ spectrum V) (ne : χ ≠ 0) :
    ∃ n : ℤ, 2 ≤ n ∧ F.normSq χ = 2*n := by
  obtain ⟨n,x,m,nz,g⟩ := h
  refine ⟨n,?_,F.norm_of_ground sr hol c m nz g.kill χ g.eig⟩
  by_contra! lt
  apply ne
  ext u
  apply smul_left_injective ℂ nz
  change χ u • x = (0 : Dual ℂ (V.grading 1)) u • x
  rw [← g.eig,LinearMap.zero_apply,zero_smul]
  rcases lt_trichotomy n 0 with neg | rfl | pos
  · rw [V.positivity _ neg,Submodule.mem_bot] at m
    exact (nz m).elim
  · obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp (V.vacuum_grade.le m)
    rw [PreVertexAlgebra.smul_smul_right,V.smul_vacuum_nonneg _ le_rfl,smul_zero]
  · have e : n = 1 := by omega
    subst n
    exact congrArg Subtype.val (F.comm u ⟨x,m⟩)

/-- Polarization in the normalization where roots would have square two. -/
def Frame.innerCharge (χ ψ : Dual ℂ (V.grading 1)) : ℂ :=
  (F.normSq (χ+ψ) - F.normSq χ - F.normSq ψ) / 2

theorem Frame.integral (sr : StronglyRational V) (hol : Holomorphic V)
    (c : V.centralCharge = 24) (a : χ ∈ spectrum V) (b : ψ ∈ spectrum V) :
    ∃ k : ℤ, F.innerCharge χ ψ = k := by
  obtain ⟨l,z,p,zn,g⟩ := spectrum_add sr a b
  obtain ⟨n,x,m,nz,h⟩ := a
  obtain ⟨r,y,q,yn,t⟩ := b
  refine ⟨l-n-r,?_⟩
  rw [Frame.innerCharge,F.norm_of_ground sr hol c p zn g.kill _ g.eig,
    F.norm_of_ground sr hol c m nz h.kill _ h.eig,F.norm_of_ground sr hol c q yn t.kill _ t.eig]
  push_cast
  ring

#print axioms leading_product
#print axioms Frame.even_minimum
#print axioms Frame.integral
end MonsterRoute.Canonical
