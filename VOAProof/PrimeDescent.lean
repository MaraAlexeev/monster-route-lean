import MovingBound
import CyclicRows
import PartialExtension
import ChargedCopies

/-! C₂-cofiniteness descends under any prime-period automorphism.
No positivity of twisted modules or prior regularity of the fixed
algebra is used. -/
noncomputable section
namespace MonsterRoute.CyclicFinite
open VOA VOA.VertexOperatorAlgebra Module Products Parity
set_option maxHeartbeats 1700000
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {n : ℕ} {a : ℂ}

theorem pair_cut (simple : V.IsSimple) (finite : C2Cofinite V)
    (pos : 0 < n) (per : g^n = 1) (pr : IsPrimitiveRoot a n) :
    ∃ N : ℕ, ∀ d : ℤ, N ≤ d → ∀ p q x y, x ∈ V.grading p → y ∈ V.grading q →
      x ∈ part g a → y ∈ part g a⁻¹ → V.smul x (p+q-d-1) y ∈ rel g := by
  obtain ⟨m,h⟩ := moving simple finite pos per pr
  obtain ⟨k,t⟩ := moving simple finite pos per pr.inv
  have P : Erase g := by
    intro u e i l x
    simpa using old_mode pos per e x i l
  obtain ⟨N,z⟩ := row_bound P pos per pr pr.inv (max m k)
    (fun _ l => h _ (by omega)) (fun _ l => t _ (by omega))
  refine ⟨N.toNat+1,fun d l p q x y u v r s => ?_⟩
  have b := z d (by omega) (row g p q x y) (Submodule.subset_span ⟨p,q,x,y,u,v,r,s,rfl⟩)
  simpa only [row,Submodule.Quotient.mk_eq_zero,Submodule.mkQ_apply] using b

theorem projected_pair {u} (m : u ∈ part g a) (i x) :
    avg g n 1 (V.smul u i x) = V.smul u i (avg g n a⁻¹ x) := by
  rw [avg_val,avg_val,V.smul_smul_right]
  congr 1
  rw [PreVertexAlgebra.smul_def _ u i (∑ j ∈ Finset.range n, ((a⁻¹)^j)⁻¹ • (g^j) x),map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← PreVertexAlgebra.smul_def,Aut.map_smul,power m,V.smul_smul_left,
    V.smul_smul_right,one_pow,inv_one,one_smul,inv_pow,inv_inv]

theorem projected_bound (simple : V.IsSimple) (finite : C2Cofinite V)
    (prime : n.Prime) (per : g^n = 1) :
    ∃ N : ℕ, ∀ d : ℤ, N ≤ d → ∀ x ∈ V.grading d, avg g n 1 x ∈ rel g := by
  have pos := prime.pos
  let a := Fractional.root n
  have pr : IsPrimitiveRoot a n := Fractional.primitive pos
  have test (j : Fin n) : ∃ N : ℕ, ∀ d : ℤ, N ≤ d → ∀ p q x y, x ∈ V.grading p →
      y ∈ V.grading q → x ∈ part g (a^j.val) → p+q+1 = d → avg g n 1 (V.smul x (-2) y) ∈ rel g := by
    by_cases e : j.val = 0
    · rw [e,pow_zero]
      exact ⟨0,fun _ _ _ _ _ _ _ _ t _ => project (old_mode pos per (fixed.mp t) _ _ le_rfl) _ _⟩
    have cop : j.val.Coprime n := (prime.coprime_iff_not_dvd.mpr
      (fun d => (not_le_of_gt j.isLt) (Nat.le_of_dvd (by omega) d))).symm
    have r := pr.pow_of_coprime _ cop
    obtain ⟨N,h⟩ := pair_cut simple finite pos per r
    refine ⟨N,fun d l p q x y u v t eq => ?_⟩
    rw [projected_pair t,show (-2:ℤ) = p+q-d-1 by omega]
    exact h _ l p q _ _ u (avg_grade v _ _ _) t
      (avg_mem per (r.inv.ne_zero pos.ne') r.inv.pow_eq_one _)
  choose N h using test
  obtain ⟨k,cut⟩ := exists_grading_le_O₂ V finite
  refine ⟨k+Finset.univ.sup N,fun d l x m => ?_⟩
  have z := O₂_inf_grading_le_span_deg V d
    (show x ∈ O₂ V ⊓ V.grading d from ⟨cut d (by omega) m,m⟩)
  suffices x ∈ (rel g).comap (avg g n 1) from this
  refine Submodule.span_le.mpr ?_ z
  rintro _ ⟨p,q,u,v,mu,mv,e,rfl⟩
  rw [← avg_total pos pr g u,VOA.LatGen.smul_sum_left]
  refine Submodule.sum_mem _ fun j t => ?_
  let i : Fin n := ⟨j,Finset.mem_range.mp t⟩
  have b : N i ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ _)
  exact h i d (by omega) p q _ _ (avg_grade mu _ _ _) mv
    (avg_mem per (pow_ne_zero _ (pr.ne_zero pos.ne')) (by rw [← pow_mul,mul_comm,pow_mul,pr.pow_eq_one,one_pow]) _) (by omega)

theorem prime (I : FixedCopy W g) (simple : V.IsSimple) (finite : C2Cofinite V)
    (hp : n.Prime) (per : g^n = 1) : C2Cofinite W := by
  obtain ⟨N,h⟩ := projected_bound simple finite hp per
  have sub : rel g ≤ ((O₂ W).map I.j.f).comap (avg g n 1) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u,x,p,q,i,_,_,fix,l,rfl⟩
    obtain ⟨a,rfl⟩ := (I.range _).mp fix
    obtain ⟨b,e⟩ := (I.range _).mp (fixed.mp (avg_mem per one_ne_zero (one_pow n) x))
    exact ⟨_,smul_le_neg_two_mem_O₂ W a b l,by rw [I.j.hom.map_smul,e,avg_act _ _ _ fix]⟩
  apply finite_of_bound W N
  intro d l x m
  have t := h d l _ (I.j.grade d m)
  have eq := avg_self hp.pos one_ne_zero (fixed.mpr (I.fx x))
  rw [eq] at t
  obtain ⟨y,hy,e⟩ := sub t
  rw [eq] at e
  exact I.j.inj e ▸ hy

#print axioms prime
end MonsterRoute.CyclicFinite
