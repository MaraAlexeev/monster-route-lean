import ShiftPolynomial

/-! Polynomial dependence and uniform truncation. The same finite
window suffices for every value of the displacement parameter. -/
noncomputable section
namespace MonsterRoute.Neighbour.Li
open VOA VOA.LatGen VOA.CartanLattices Module Canonical
local notation "V" => start 3


def modeMap (n : ℤ) : FockSpace →ₗ[ℂ] End ℂ FockSpace where
  toFun u := mode ((V).Y u) n
  map_add' := by intro u v; rw [map_add,mode_add]
  map_smul' := by intro c u; rw [map_smul,mode_smul,RingHom.id_apply]

theorem cut_poly (N : ℕ) (u : FockSpace) (n : ℤ) {x : ℕ → FockSpace} (hx : Poly x) :
    Poly (fun j => cut j N u n (x j)) := by
  exact Poly.sum (Finset.range N)
    (fun d j => (V).smul (coeff j d u) (n-d) (x j))
    (fun d _ => ((((coeff_poly d).apply (Poly.const u)).map (modeMap (n-d))).apply hx))

theorem uniform {u : ℕ → FockSpace} (h : Poly u) (x : FockSpace) :
    ∃ b : ℤ, ∀ n ≥ b, ∀ j, (V).smul (u j) n x = 0 := by
  induction h with
  | const a =>
    obtain ⟨b,hb⟩ := (V).toPreVertexAlgebra.smul_eventually_zero a x
    exact ⟨b,fun n le _ => hb n le⟩
  | add _ _ ih ik =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨c,hc⟩ := ik
    exact ⟨max b c,fun n le j => by
      rw [PreVertexAlgebra.smul_add_left,hb n (by omega),hc n (by omega),add_zero]⟩
  | times _ ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨b,fun n le j => by rw [PreVertexAlgebra.smul_smul_left,hb n le,smul_zero]⟩

theorem cut_bound (N : ℕ) (u x : FockSpace) :
    ∃ b : ℤ, ∀ n ≥ b, ∀ j, cut j N u n x = 0 := by
  induction N with
  | zero => exact ⟨0,fun _ _ _ => by simp [cut]⟩
  | succ N ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨c,hc⟩ := uniform ((coeff_poly N).apply (Poly.const u)) x
    refine ⟨max b (c+N),fun n le j => ?_⟩
    unfold cut
    rw [Finset.sum_range_succ,hc (n-N) (by omega),add_zero]
    exact hb n (by omega) j

theorem cut_zero (j N : ℕ) (u : FockSpace) (n : ℤ) : cut j N u n 0 = 0 := by
  simp [cut,PreVertexAlgebra.smul_zero_right]

theorem zero_cut (j N : ℕ) (n : ℤ) (x) : cut j N 0 n x = 0 := by
  simp [cut,PreVertexAlgebra.smul_zero_left]

theorem poly_finsum {I : Type} (f : I → ℕ → FockSpace) (h : ∀ k, Poly (f k))
    (s : Finset I) (fin : ∀ j, Function.support (fun k => f k j) ⊆ (s : Set I)) :
    Poly (fun j => ∑ᶠ k, f k j) := by
  have e (j) := finsum_eq_sum_of_support_subset _ (fin j)
  simp_rw [e]
  exact Poly.sum s f (fun k _ => h k)

#print axioms cut_poly
#print axioms cut_bound
end MonsterRoute.Neighbour.Li
