import HeadProduct
import TwistDescent
import VOA.Modularity.CuspLimit

/-! A bounded presentation of the one-dimensional Zhu quotient.
A sufficiently large ordinary weight window is spanned by the
vacuum and circles whose input weights fit inside that very window. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open VOA VOA.VertexOperatorAlgebra Module
variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

def generators (D : ℕ) : Set A := {x | x = V.vacuum ∨
  ∃ (p : ℕ) (q : ℤ) (u v : A), 0 < p ∧ 0 ≤ q ∧ (p:ℤ)+q+1 ≤ D ∧
    u ∈ V.grading p ∧ v ∈ V.grading q ∧ x = Pres V p u v 0}

def circles (D : ℕ) := Submodule.span ℂ (generators V D)

theorem monotone_circles : Monotone (circles V) := by
  intro d e le
  apply Submodule.span_mono
  rintro x (vac | ⟨p,q,u,v,hp,hq,b,hu,hv,rfl⟩)
  · exact Or.inl vac
  · exact Or.inr ⟨p,q,u,v,hp,hq,by omega,hu,hv,rfl⟩

theorem small_fg (n : ℕ) : (gradeLE V ((n:ℤ)-1)).FG := by
  induction n with
  | zero => rw [gradeLE_eq_bot V (by norm_num)]; exact Submodule.fg_bot
  | succ n ih =>
    rw [show ((n+1:ℕ):ℤ)-1 = n by omega,gradeLE_split]
    exact (Module.Finite.iff_fg.mp (V.finrank n)).sup ih

theorem windows_cover_O : O V ≤ ⨆ d, circles V d := by
  let S := ⨆ d, circles V d
  rw [O_eq_span,Submodule.span_le]
  rintro _ ⟨u,v,rfl⟩
  change zhuMul V (V.L (-1) u + V.L 0 u) v ∈ S
  refine reduce_homogeneous V (P := fun a => zhuMul V (V.L (-1) a + V.L 0 a) v ∈ S) ?_ ?_ ?_ u
  · intro p x hx
    rcases lt_trichotomy p 0 with neg|rfl|pos
    · rw [V.positivity p neg,Submodule.mem_bot] at hx
      rw [hx,map_zero,map_zero,add_zero,zhuMul_zero_left]
      exact S.zero_mem
    · have h := hx
      rw [V.vacuum_grade,Submodule.mem_span_singleton] at h
      obtain ⟨c,rfl⟩ := h
      rw [zhuMul_L_base V (M := 0) hx,Finset.sum_range_one,
        PreVertexAlgebra.smul_smul_left,PreVertexAlgebra.smul_vacuum_left,ite_eq_right (by decide),
        smul_zero,smul_zero]
      exact S.zero_mem
    have h : x ∈ V.grading (p.toNat:ℤ) := by rwa [Int.toNat_of_nonneg pos.le]
    refine reduce_homogeneous V (P := fun y => zhuMul V (V.L (-1) x + V.L 0 x) y ∈ S) ?_ ?_ ?_ v
    · intro q y hy
      by_cases neg : q < 0
      · rw [V.positivity q neg,Submodule.mem_bot] at hy
        rw [hy,zhuMul_zero_right]
        exact S.zero_mem
      rw [zhuMul_L_base V h,← pres_eq_sum_range V p.toNat]
      exact Submodule.mem_iSup_of_mem (p+q+1).toNat
        (show Pres V p.toNat x y 0 ∈ circles V (p+q+1).toNat from
          Submodule.subset_span (Or.inr ⟨p.toNat,q,x,y,by omega,by omega,by omega,h,hy,rfl⟩))
    · rw [zhuMul_zero_right]; exact S.zero_mem
    · intro a b ha hb
      rw [zhuMul_add_right]
      exact S.add_mem ha hb
  · rw [map_zero,map_zero,add_zero,zhuMul_zero_left]
    exact S.zero_mem
  · intro a b ha hb
    rw [map_add,map_add,add_add_add_comm,zhuMul_add_left]
    exact S.add_mem ha hb

theorem low_window (van : ∀ p : ℤ, 0 < p → V.grading p ≤ O V) (n : ℕ) :
    ∃ d, gradeLE V ((n:ℤ)-1) ≤ circles V d := by
  have le : gradeLE V ((n:ℤ)-1) ≤ ⨆ d, circles V d := by
    apply round_span
    intro p hp _
    rcases hp.eq_or_lt with e|pos
    · subst p
      rw [V.vacuum_grade,Submodule.span_singleton_le_iff_mem]
      exact Submodule.mem_iSup_of_mem 0
        (show V.vacuum ∈ circles V 0 from Submodule.subset_span (Or.inl rfl))
    · exact (van p pos).trans (windows_cover_O V)
  have h := (Submodule.fg_iff_compact _).mp (small_fg V n)
  rw [isCompactElement_iff_le_of_directed_sSup_le] at h
  obtain ⟨_,⟨d,rfl⟩,hd⟩ := h (Set.range (circles V)) (Set.range_nonempty _)
    (monotone_circles V).directed_le.directedOn_range le
  exact ⟨d,hd⟩

#print axioms low_window
end MonsterRoute.Heat
