import StaticExact
import FiniteZhu
import ZhuFrames

/-! A bound from a smaller algebra. The cutoff can come from an even
subalgebra independent of the proposed multiplication. Only grades
of tested vectors are bounded. Circle witnesses may use higher grades. -/
noncomputable section
namespace MonsterRoute.Canonical.Static.Data
open VOA VOA.VertexOperatorAlgebra Products Fractional.Column Module
set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false
variable {A B C : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]
    {V : VertexOperatorAlgebra A} {D : Data A B} {g : Aut V}

def Below (D : Data A B) (b : ℕ) : Prop :=
  ∀ d : ℤ, 0 < d → d < b → ∀ x ∈ D.grade d, D.turn x = x → D.read d x (-1) D.vac ∈ D.circles

theorem cut_submodule {b : ℕ} (cut : ∀ d : ℤ, b ≤ d → V.grading d ≤ O₂ V)
    {K : Submodule ℂ A} (subset : O V ≤ K)
    (low : ∀ d : ℤ, 0 < d → d < b → V.grading d ≤ K) :
    ∀ d : ℤ, 0 < d → V.grading d ≤ K := by
  suffices ∀ t : ℕ, ∀ d : ℤ, 0 < d → d < t → V.grading d ≤ K by
    exact fun d p => this (d.toNat+1) d p (by omega)
  intro t
  induction t with
  | zero => intro d p l; omega
  | succ t ih =>
    intro d p l x m
    rcases lt_or_ge d b with small|big
    · exact low d p small m
    have z := cut d big m
    have g := O₂_inf_grading_le_span_deg V d
      (show x ∈ O₂ V ⊓ V.grading d from ⟨z,m⟩)
    refine Submodule.span_le.mpr ?_ g
    rintro _ ⟨a,q,u,v,hu,hv,e,rfl⟩
    rcases lt_or_ge a 0 with neg|na
    · rw [V.positivity _ neg,Submodule.mem_bot] at hu
      rw [hu,PreVertexAlgebra.smul_zero_left]
      exact K.zero_mem
    rcases lt_or_ge q 0 with neg|nq
    · rw [V.positivity _ neg,Submodule.mem_bot] at hv
      rw [hv,PreVertexAlgebra.smul_zero_right]
      exact K.zero_mem
    obtain ⟨r,rfl⟩ : ∃ r : ℕ, a = (r:ℤ) := ⟨a.toNat,by omega⟩
    have h := subset (residue_base_mem_O V hu v)
    rw [Finset.sum_range_succ'] at h
    simp only [Nat.cast_zero,cbz_zero,one_smul,zero_sub] at h
    have tail : (∑ j ∈ Finset.range r, cbz (r:ℤ) ((j+1:ℕ):ℤ) •
        V.smul u (((j+1:ℕ):ℤ)-2) v) ∈ K := by
      refine K.sum_mem fun j hj => K.smul_mem _ ?_
      have := Finset.mem_range.mp hj
      exact ih _ (by omega) (by omega) (V.smul_mem_grading hu hv (((j+1:ℕ):ℤ)-2))
    change V.smul u (-2) v ∈ K
    simpa only [add_sub_cancel_left] using K.sub_mem h tail

namespace Realized
variable {j : B → A} {Q : InvariantForm V}
    (H : D.Realized g j) (inv : Q.IsFullyInvariant) (fix : ∀ w, g (j w) = j w)
    {N : ℕ} [NeZero N] {a : ℂ} (L : Line V N) (pr : IsPrimitiveRoot a N)
    (proj : ∀ i d x, x ∈ V.grading d → L.p i x ∈ V.grading d)

include H inv fix proj in
theorem window (eq : g = L.turn pr) (unit : Q.form V.vacuum V.vacuum = 1)
    {W : VertexOperatorAlgebra C} (i : Inclusion W V)
    (covers : ∀ x, g x = x → x ∈ LinearMap.range i.f)
    {b : ℕ} (cut : ∀ d : ℤ, b ≤ d → W.grading d ≤ O₂ W) :
    D.Test ↔ D.Below b := by
  refine ⟨fun t d p _ => t d p,fun low => ?_⟩
  have read {d x} (m : x ∈ V.grading d) : D.read d x (-1) D.vac = trace Q j x := by
    funext w
    rw [H.vacuum unit,H.reads inv m,V.smul_vacuum_neg_one]
    rfl
  have per : g^N = 1 := eq.symm ▸ L.period pr
  let K := D.circles.comap ((trace Q j).comp i.f)
  have sub : O W ≤ K := fun _ hx => H.image inv fix L pr proj eq (ZhuTest.map_O i hx)
  have all := cut_submodule cut sub (by
    intro d p small x m
    have t := low d p small (avg g N 1 (i.f x))
      (by rw [H.grade]; exact avg_grade (i.grade d m) _ _ _)
      (by rw [H.turn]; exact fixed.mp (avg_mem per one_ne_zero (one_pow N) _))
    rw [read (avg_grade (i.grade d m) _ _ _)] at t
    have e : trace Q j (avg g N 1 (i.f x)) = trace Q j (i.f x) := by
      funext w
      change Q.form (avg g N 1 (i.f x)) (j w) = Q.form (i.f x) (j w)
      simpa only [inv_one] using avg_pair inv (NeZero.pos N) (fixed.mpr (fix w)) (i.f x)
    rw [e] at t
    exact t)
  intro d p x m e
  rw [H.grade] at m
  rw [H.turn] at e
  rw [read m]
  obtain ⟨y,rfl⟩ := covers x e
  have h : y ∈ W.grading d := by
    rw [Deform.grading_eq_L_zero_eigenspace,Module.End.mem_eigenspace_iff]
    exact i.inj (by rw [i.hom.map_L i.conformal,V.L_zero_grading _ m,map_smul])
  exact all d p h

#print axioms window
end Realized
end MonsterRoute.Canonical.Static.Data
