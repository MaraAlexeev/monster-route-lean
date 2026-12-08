import ReadAll
import ReadDegree
import VOA.Huang.FusionTop

/-! Homogeneous tests determine a return to the original algebra.
This includes vanishing away from its nonnegative integral weights. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}


theorem same_grade (rd : F.leftRadical = ⊥) {d : ℤ} {x y : A}
    (dx : x ∈ V.grading d) (dy : y ∈ V.grading d)
    (tests : ∀ v ∈ V.grading d, F.form x v = F.form y v) : x = y := by
  have rad : x-y ∈ F.leftRadical := by
    rw [InvariantForm.mem_leftRadical]
    apply LinearMap.ext
    intro w
    change F.form (x-y) w = 0
    refine DoubleCover.by_grade V (fun v => F.form (x-y) v = 0) ?_ ?_ w
    · intro j v dv
      rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
      by_cases eq : d = j
      · subst j
        exact tests v dv
      · rw [F.orthogonal_of_ne eq dx dv,F.orthogonal_of_ne eq dy dv]
    · intro v u hv hu
      rw [map_add,hv,hu,add_zero]
  rwa [rd,Submodule.mem_bot,sub_eq_zero] at rad

theorem return_weight {e : ExtendsFixed g W} {pos : 0 < n}
    (Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g))
    {m h y x} (my : y ∈ W.grading m) (wx : x ∈ s.twist.weight h) (q : ℂ) :
    Z.val q y x ∈ adjWeight V ((m:ℂ)+h-q-1) := by
  have ym : y ∈ adjWeight W (m:ℂ) := by rwa [adjWeight_cast]
  exact VOA.Huang.FusionTop.mem_weight Z.property (α := m) (β := h) ym wx q

theorem return_at {e : ExtendsFixed g W} {pos : 0 < n}
    (Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g))
    {m h y x} (my : y ∈ W.grading m) (wx : x ∈ s.twist.weight h) (d : ℕ) :
    Z.val ((m:ℂ)+h-d-1) y x ∈ V.grading d := by
  have a := return_weight Z my wx ((m:ℂ)+h-d-1)
  rwa [show (m:ℂ)+h-((m:ℂ)+h-d-1)-1 = ((d:ℤ):ℂ) by push_cast; ring,adjWeight_cast] at a

theorem return_read {e : ExtendsFixed g W} {pos : 0 < n}
    (Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g))
    {m h y x} (my : y ∈ W.grading m) (wx : x ∈ s.twist.weight h) (f : ℕ → A)
    (test : ∀ d : ℕ, Z.val ((m:ℂ)+h-d-1) y x = f d) (q : ℂ) :
    Z.val q y x = readAt f ((m:ℂ)+h-q-1) := by
  by_cases nat : ∃ d : ℕ, (m:ℂ)+h-q-1 = d
  · obtain ⟨d,hd⟩ := nat
    rw [hd,read_nat,← test d,← hd]
    rw [show (m:ℂ)+h-((m:ℂ)+h-q-1)-1 = q by ring]
  rw [readAt,dite_eq_right nat]
  have a := return_weight Z my wx q
  by_cases int : ∃ j : ℤ, (j:ℂ) = (m:ℂ)+h-q-1
  · obtain ⟨j,hj⟩ := int
    have neg : j < 0 := by
      by_contra! ge
      exact nat ⟨j.toNat,by rw [← hj,← Int.cast_natCast,Int.toNat_of_nonneg ge]⟩
    rwa [← hj,adjWeight_cast,V.positivity j neg,Submodule.mem_bot] at a
  · rwa [adjWeight_eq_bot V (not_exists.mp int),Submodule.mem_bot] at a

#print axioms same_grade
#print axioms return_read
end MonsterRoute.PowerSectors.Desc
end
