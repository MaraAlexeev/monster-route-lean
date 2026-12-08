import OddBound
import PairSequences
import Mathlib.RingTheory.TensorProduct.Finite

/-! Only finitely many product sequences are needed. The induction
decreases the sum of the input weights while retaining every output. -/
noncomputable section
namespace MonsterRoute.Parity
open VOA VOA.VertexOperatorAlgebra Module
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A} {g : Aut V}

open scoped TensorProduct

def bil (g : Aut V) (p q : ℤ) : A →ₗ[ℂ] A →ₗ[ℂ] Seq g where
  toFun x :=
    { toFun := row g p q x
      map_add' := by intro a b; ext n; simp only [row,PreVertexAlgebra.smul_add_right,map_add,Pi.add_apply]
      map_smul' := by intro c a; ext n; simp only [row,PreVertexAlgebra.smul_smul_right,map_smul,Pi.smul_apply,RingHom.id_apply] }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro a
    funext n
    simp only [LinearMap.add_apply,LinearMap.coe_mk,AddHom.coe_mk,row,PreVertexAlgebra.smul_add_left,map_add,Pi.add_apply]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro a
    funext n
    simp only [LinearMap.smul_apply,LinearMap.coe_mk,AddHom.coe_mk,row,PreVertexAlgebra.smul_smul_left,map_smul,Pi.smul_apply,RingHom.id_apply]

def block (g : Aut V) (p q : ℤ) : V.grading p ⊗[ℂ] V.grading q →ₗ[ℂ] Seq g :=
  TensorProduct.lift (bil g p q) ∘ₗ TensorProduct.map (V.grading p).subtype (V.grading q).subtype

private theorem odd_rel_induction (P : Control g) {n : ℤ} {v : A} (m : v ∈ rel g)
    (h : v ∈ V.grading n) (o : g v = -v) (S : Submodule ℂ A)
    (each : ∀ (p q i : ℤ) (a b : A), a ∈ V.grading p → b ∈ V.grading q →
      g a = a → g b = -b → i ≤ -2 → p+q-i-1 = n → V.smul a i b ∈ S) : v ∈ S := by
  have t : ∀ y ∈ rel g, piHom V n y - g (piHom V n y) ∈ S := by
    intro y hy
    induction hy using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ a b => rw [map_add,map_add,add_sub_add_comm]; exact S.add_mem a b
    | smul c _ _ a => rw [map_smul,map_smul,← smul_sub]; exact S.smul_mem c a
    | mem _ e =>
      obtain ⟨a,b,p,q,i,ha,hb,fix,lo,rfl⟩ := e
      have d := V.smul_mem_grading ha hb i
      by_cases eq : p+q-i-1 = n
      · subst n
        rw [piHom_of_mem V d,g.map_smul',fix]
        have u := each p q i a (b-g b) ha ((V.grading q).sub_mem hb (g.map_grading hb))
          fix (by rw [map_sub,P.sq,neg_sub]) lo rfl
        simpa only [PreVertexAlgebra.smul_def,map_sub] using u
      rw [piHom_of_mem_ne V eq d,map_zero,sub_self]
      exact S.zero_mem
  have a := t v m
  rw [piHom_of_mem V h,o,sub_neg_eq_add] at a
  exact half_mem a

theorem even_odd {a b : A} (fix : g a = a) (odd : g b = -b) (i : ℤ) :
    g (V.smul a i b) = -V.smul a i b := by
  rw [g.map_smul',fix,odd,PreVertexAlgebra.smul_def,map_neg]
  rfl

def rows (g : Aut V) : Submodule ℂ (Seq g) :=
  Submodule.span ℂ {s | ∃ p q x y, x ∈ V.grading p ∧ y ∈ V.grading q ∧
    g x = -x ∧ g y = -y ∧ s = row g p q x y}

private theorem reduce (P : Control g) (N : ℕ)
    (bound : ∀ n : ℤ, N ≤ n → ∀ v ∈ V.grading n, g v = -v → v ∈ rel g)
    (S : Submodule ℂ (Seq g))
    (base : ∀ p q : ℤ, 0 ≤ p → p < N → 0 ≤ q → q < N →
      ∀ x ∈ V.grading p, ∀ y ∈ V.grading q, row g p q x y ∈ S) :
    rows g ≤ S := by
  rw [rows,Submodule.span_le]
  rintro _ ⟨p,q,x,y,hx,hy,ox,oy,rfl⟩
  change row g p q x y ∈ S
  suffices ∀ d : ℕ, ∀ (p q : ℤ) (x y : A), p+q ≤ d →
      x ∈ V.grading p → y ∈ V.grading q → g x = -x → g y = -y → row g p q x y ∈ S from
    this (p+q).toNat p q x y (by omega) hx hy ox oy
  clear p q x y hx hy ox oy
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro p q x y le hx hy ox oy
    rcases lt_or_ge p 0 with neg|px
    · rw [V.positivity p neg,Submodule.mem_bot] at hx
      rw [hx]
      exact show bil g p q 0 y ∈ S by simp
    rcases lt_or_ge q 0 with neg|py
    · rw [V.positivity q neg,Submodule.mem_bot] at hy
      rw [hy]
      exact show bil g p q x 0 ∈ S by simp
    by_cases dx : x = 0
    · rw [dx]; exact show bil g p q 0 y ∈ S by simp
    by_cases dy : y = 0
    · rw [dy]; exact show bil g p q x 0 ∈ S by simp
    rcases lt_or_ge p N with low|big
    · rcases lt_or_ge q N with l|b
      · exact base p q px low py l x hx y hy
      refine odd_rel_induction P (bound q b y hy oy) hy oy (S.comap (bil g p q x)) ?_
      intro r t i a u ha hu fix odd lo eq
      subst q
      apply reduce_right_of_control P fix lo r p t x u S
      intro j hj
      have nn : 0 ≤ r+t-i-1 := by omega
      by_cases z : u = 0
      · rw [z]; exact show bil g _ _ _ 0 ∈ S by simp
      have nt : 0 ≤ t := le_of_not_gt fun e => z (by rwa [V.positivity _ e,Submodule.mem_bot] at hu)
      have nr : 0 ≤ r ∨ a = 0 := by
        rcases le_or_gt 0 r with e|e
        · exact .inl e
        · exact .inr (by rwa [V.positivity _ e,Submodule.mem_bot] at ha)
      rcases nr with nr|rfl
      · exact ih (d-1) (by omega) _ _ _ _ (by omega) (V.smul_mem_grading ha hx j) hu (even_odd fix ox j) odd
      · rw [PreVertexAlgebra.smul_zero_left]; exact show bil g _ _ 0 u ∈ S by simp
    · refine odd_rel_induction P (bound p big x hx ox) hx ox (S.comap ((bil g p q).flip y)) ?_
      intro r t i a u ha hu fix odd lo eq
      subst p
      apply reduce_left_of_control P fix lo r t q u y S
      intro j hj
      by_cases z : u = 0
      · rw [z]; exact show bil g _ _ 0 _ ∈ S by simp
      by_cases w : a = 0
      · rw [w,PreVertexAlgebra.smul_zero_left]; exact show bil g _ _ u 0 ∈ S by simp
      have nt : 0 ≤ t := le_of_not_gt fun e => z (by rwa [V.positivity _ e,Submodule.mem_bot] at hu)
      have nr : 0 ≤ r := le_of_not_gt fun e => w (by rwa [V.positivity _ e,Submodule.mem_bot] at ha)
      exact ih (d-1) (by omega) _ _ _ _ (by omega) hu (V.smul_mem_grading ha hy j) odd (even_odd fix oy j)

theorem finite_rows_of_control (P : Control g) (finite : C2Cofinite V) : FiniteDimensional ℂ (rows g) := by
  obtain ⟨N,h⟩ := odd_bound_of_control P finite
  let S := ⨆ i : Fin N, ⨆ j : Fin N, LinearMap.range (block g i.val j.val)
  let _ : ∀ n, FiniteDimensional ℂ (V.grading n) := V.finrank
  have : FiniteDimensional ℂ S := by unfold S; infer_instance
  have sub : rows g ≤ S := by
    apply reduce P N h
    intro p q np lp nq lq x hx y hy
    obtain ⟨a,rfl⟩ : ∃ a : Fin N, p = (a.val : ℤ) := ⟨⟨p.toNat,by omega⟩,by simp [np]⟩
    obtain ⟨b,rfl⟩ : ∃ b : Fin N, q = (b.val : ℤ) := ⟨⟨q.toNat,by omega⟩,by simp [nq]⟩
    apply (le_iSup₂_of_le a b le_rfl : LinearMap.range (block g a.val b.val) ≤ S)
    exact ⟨(⟨x,hx⟩ : V.grading _) ⊗ₜ[ℂ] (⟨y,hy⟩ : V.grading _),by simp [block]; rfl⟩
  exact FiniteDimensional.of_injective (Submodule.inclusion sub) (Submodule.inclusion_injective sub)

theorem finite_rows (P : Pair g) (finite : C2Cofinite V) : FiniteDimensional ℂ (rows g) :=
  finite_rows_of_control P.controls finite

#print axioms finite_rows
end MonsterRoute.Parity
