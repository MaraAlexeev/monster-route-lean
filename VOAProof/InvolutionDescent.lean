import FixedCofinite
import PlusModules
import ChargedCopies

/-! For a simple algebra, the vacuum lies in the span of products of
two odd states whenever the odd part is nonzero. Projecting to degree
zero supplies a leading pair, with no restriction on its index.
Consequently the involution argument applies even without currents. -/
noncomputable section
namespace MonsterRoute.Parity
open VOA VOA.VertexOperatorAlgebra Module Products Canonical
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A C : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]
    {V : VertexOperatorAlgebra A} {R : VertexOperatorAlgebra C} {g : Aut V}

theorem controlled (simple : V.IsSimple) (vac : V.vacuum ≠ 0) (per : g^2 = 1) : Control g := by
  refine ⟨fun x => by rw [← Aut.mul_apply,← pow_two,per,Aut.one_apply],?_⟩
  intro f h v hv
  by_contra nv
  have neg : (-1:ℂ) ≠ 0 := by norm_num
  have root : (-1:ℂ)^2 = 1 := by norm_num
  have witness : ∃ (q : ℤ) (b : A), b ∈ V.grading q ∧ b ∈ part g (-1) ∧ f b ≠ 0 := by
    by_contra! no
    apply nv
    have ov : v ∈ part g (-1) := mem.mpr (by rw [hv,neg_one_smul])
    rw [← avg_self (by decide : 0 < 2) neg ov]
    apply DoubleCover.by_grade V (fun x => f (avg g 2 (-1) x) = 0) _
      (fun _ _ a b => by rw [map_add,map_add,a,b,add_zero]) v
    exact fun d y m => no d _ (avg_grade m _ _ _) (avg_mem per neg root y)
  obtain ⟨q,b,mb,ob,nb⟩ := witness
  have nz : b ≠ 0 := fun e => nb (by rw [e,map_zero])
  have oq : g b = -b := by simpa only [neg_one_smul] using mem.mp ob
  have pq : 0 < q := by
    rcases lt_trichotomy q 0 with bad|rfl|ok
    · rw [V.positivity _ bad,Submodule.mem_bot] at mb
      exact (nz mb).elim
    · obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp (V.vacuum_grade.le mb)
      rw [← e,map_smul,g.map_vacuum] at oq
      rw [e] at oq
      exact (nz (neg_fixed_zero _ oq.symm)).elim
    exact ok
  have all : part g ((-1:ℂ)*(-1)) ≤ LinearMap.ker (piHom V 0) := by
    apply phase_span simple (by decide) per neg neg root ob nz
    intro y hy i
    rw [← avg_self (by decide : 0 < 2) neg hy]
    apply DoubleCover.by_grade V (fun t => V.smul (avg g 2 (-1) t) i b ∈ LinearMap.ker (piHom V 0)) _
      (fun _ _ a c => by rw [map_add,V.smul_add_left];exact Submodule.add_mem _ a c) y
    intro p t mt
    let a := avg g 2 (-1) t
    have ma : a ∈ V.grading p := avg_grade mt _ _ _
    have oa : g a = -a := by
      simpa only [neg_one_smul] using mem.mp (avg_mem per neg root t)
    rw [LinearMap.mem_ker]
    change piHom V 0 (V.smul a i b) = 0
    by_cases z : p+q-i-1 = 0
    · by_cases lp : p < 0
      · rw [V.positivity _ lp,Submodule.mem_bot] at ma
        rw [ma,V.smul_zero_left,map_zero]
      have mi := V.smul_mem_grading ma mb i
      rw [z,V.vacuum_grade,Submodule.mem_span_singleton] at mi
      obtain ⟨c,eq⟩ := mi
      by_cases zero : c = 0
      · rw [zero,zero_smul] at eq
        rw [← eq,map_zero]
      exfalso
      apply nv
      exact h.jacobi_at i.toNat (c⁻¹ • a) v b (by rw [map_smul,oa,smul_neg]) hv oq
        (by rw [Int.toNat_of_nonneg (by omega),V.smul_smul_left,← eq,inv_smul_smul₀ zero])
        (fun r hr => by
          have m := V.smul_mem_grading ma mb r
          rw [V.positivity _ (by omega),Submodule.mem_bot] at m
          rw [V.smul_smul_left,m,smul_zero])
    exact piHom_of_mem_ne V (by omega) (V.smul_mem_grading ma mb i)
  have m : V.vacuum ∈ part g ((-1:ℂ)*(-1)) := by
    rw [neg_mul_neg,one_mul,fixed,g.map_vacuum]
  have e := LinearMap.mem_ker.mp (all m)
  rw [piHom_of_mem V V.vacuum_mem] at e
  exact vac e

theorem fixed_simple (simple : V.IsSimple) (vac : V.vacuum ≠ 0) (per : g^2 = 1)
    (finite : C2Cofinite V) : C2Cofinite (fixedTheory g) :=
  fixed_cofinite_of_control (controlled simple vac per) finite

theorem descend (I : FixedCopy R g) (simple : V.IsSimple) (vac : V.vacuum ≠ 0)
    (per : g^2 = 1) (finite : C2Cofinite V) : C2Cofinite R := by
  have P := controlled simple vac per
  obtain ⟨N,h⟩ := even_bound_of_control P finite
  have inc (x : A) (hx : x ∈ rel g) : x+g x ∈ (O₂ R).map I.j.f := by
    induction hx using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ a b => rw [map_add,add_add_add_comm];exact Submodule.add_mem _ a b
    | smul c _ _ a => rw [map_smul,← smul_add];exact Submodule.smul_mem _ c a
    | mem _ m =>
      obtain ⟨a,b,p,q,i,_,_,fix,lo,rfl⟩ := m
      obtain ⟨u,hu⟩ := (I.range a).mp fix
      obtain ⟨v,hv⟩ := (I.range (b+g b)).mp (by rw [map_add,P.sq,add_comm])
      exact ⟨R.smul u i v,smul_le_neg_two_mem_O₂ R u v lo,by
        rw [I.j.hom.map_smul,hu,hv,V.smul_add_right,g.map_smul',fix]⟩
  apply finite_of_bound R N
  intro n hn x hx
  have m := h n hn _ (I.j.grade _ hx)
  rw [I.fx] at m
  have l := inc _ (half_mem m)
  rw [I.fx] at l
  obtain ⟨y,hy,e⟩ := half_mem l
  rwa [← I.j.inj e]

#print axioms fixed_simple
#print axioms descend
end MonsterRoute.Parity
