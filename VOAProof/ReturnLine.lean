import PhasePairs

/-! The first return of the generating phase is a scalar multiple of
the fixed graph. This follows by looking at the partner of the vacuum. -/
noncomputable section
namespace MonsterRoute.Products
open VOA VOA.VertexOperatorAlgebra
set_option maxHeartbeats 850000
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (V : VertexOperatorAlgebra A) (W : VertexOperatorAlgebra B)
local notation "P" => A × B
local notation "Space" => Submodule ℂ (A × B)

local notation "m" => act V W
local infixl:70 " ⊙ " => join V W
variable {V W} {g : Aut V} {z : Aut W} {n : ℕ} {a b : ℂ}
  {U X Y : Submodule ℂ (A × B)}

theorem vac_ne (h : V.IsSimple) : V.vacuum ≠ 0 := by
  intro e
  apply h.1
  rw [eq_bot_iff]
  intro x _
  have t := V.smul_vacuum_neg_one x
  rw [e,V.smul_zero_right] at t
  rw [Submodule.mem_bot]; exact t.symm

theorem scalar_return (c : Cycle g z n) (u : Covers g z 1 U) (p : Covers g z 1 X)
    (f : Faithful X) (omega : (V.conformalVector,W.conformalVector) ∈ U) (stable : U ⊙ X = X) :
    ∃ d : ℂ, d ≠ 0 ∧ X = U.map (scale d) := by
  obtain ⟨y,hy⟩ := p.fst _ (fixed.mpr g.map_vacuum)
  have low : y ∈ W.grading 0 := by
    rw [Deform.grading_eq_L_zero_eigenspace,Module.End.mem_eigenspace_iff,Int.cast_zero,zero_smul]
    have t := basic V W omega hy 1
    rw [stable] at t
    change (V.L 0 V.vacuum,W.L 0 y) ∈ X at t
    rw [V.L_zero_grading _ V.vacuum_mem,Int.cast_zero,zero_smul] at t
    exact f.1 _ t
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp (W.vacuum_grade.le low)
  have ne : d ≠ 0 := by
    intro e
    rw [e,zero_smul] at hy
    exact vac_ne c.simple (f.2 _ hy)
  have inc (x y) (h : (x,y) ∈ U) : (x,d • y) ∈ X := by
    have t := basic V W h hy (-1)
    rw [stable] at t
    change (V.smul x _ V.vacuum,W.smul y _ (d • W.vacuum)) ∈ X at t
    rwa [V.smul_vacuum_neg_one,W.smul_smul_right,W.smul_vacuum_neg_one] at t
  refine ⟨d,ne,le_antisymm ?_ ?_⟩
  · rintro ⟨x,y⟩ h
    obtain ⟨v,hv⟩ := u.fst _ (p.phase _ h).1
    exact ⟨_,hv,Prod.ext rfl (f.unique (inc _ _ hv) h)⟩
  · rintro _ ⟨⟨x,y⟩,h,rfl⟩
    exact inc x y h

def wheel (V : VertexOperatorAlgebra A) (W : VertexOperatorAlgebra B)
    (U X : Space) (t : ℂ) (i : ℕ) := (series V W U X i).map (scale (t^i))

theorem wheel_zero (t : ℂ) : wheel V W U X t 0 = U := by
  have p : scale (A := A) (B := B) 1 = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact Prod.ext rfl (one_smul ℂ x.2)
  rw [wheel,pow_zero,series,p,Submodule.map_id]

theorem wheel_mul (h : Based V W U X) (t : ℂ) (i j) :
    (wheel V W U X t i ⊙ wheel V W U X t j) = wheel V W U X t (i+j) := by
  rw [wheel,wheel,wheel,rescale,h.add,pow_add]

theorem closes (hn : 0 < n) {d : ℂ} (ne : d ≠ 0)
    (ret : series V W U X n = U.map (scale d)) :
    ∃ t : ℂ, t ≠ 0 ∧ wheel V W U X t n = U := by
  obtain ⟨t,e⟩ := IsAlgClosed.exists_pow_nat_eq d⁻¹ hn
  have nz : t ≠ 0 := by
    intro p
    rw [p,zero_pow hn.ne'] at e
    exact inv_ne_zero ne e.symm
  have id : (scale (A := A) (B := B) d⁻¹).comp (scale d) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact Prod.ext rfl (inv_smul_smul₀ ne x.2)
  exact ⟨t,nz,by rw [wheel,ret,e,← Submodule.map_comp,id,Submodule.map_id]⟩

theorem round_trip (h : Based V W U X) {t} (ret : wheel V W U X t n = U) (i : ℕ) (d : n ∣ i) :
    wheel V W U X t i = U := by
  obtain ⟨k,rfl⟩ := d
  induction k with
  | zero => rw [mul_zero,wheel_zero]
  | succ k ih => rw [mul_add,mul_one,← wheel_mul h,ih,ret,h.unit]

#print axioms scalar_return
#print axioms closes
end MonsterRoute.Products
