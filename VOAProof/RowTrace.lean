import PinnedGrid
import SourceTrace

/-! One holomorphic restriction determines the full indicator row,
at arbitrary charge and before the simple labels have a group law. -/
noncomputable section
namespace MonsterRoute.Fusion
open VOA Three Canonical MonsterRoute.Torsion UpperHalfPlane Finset
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6144
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {U : VertexOperatorAlgebra A} {V : VertexOperatorAlgebra B}
    {J I : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {L : I → LWModule U} {a : ArrayData L} {D : ModularData U I}
    {e : Inclusion U V}

theorem source_natural {M : J → LWModule U} (s : SourceSum e M)
    (nz : V.vacuum ≠ 0) (j : J) : ∃ n : ℕ, (M j).h = n := by
  obtain ⟨x,m,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (M j).realized
  have live : (adjointModule V).weight (M j).h ≠ ⊥ := by
    intro h
    have b := s.up j _ x m
    rw [h,Submodule.mem_bot] at b
    exact ne ((s.same j x).symm.trans (by rw [b,map_zero]))
  simpa only [zero_add] using (hasConformalWeight_adjoint V nz).2 _ live

theorem Pinned.indicator (q : Pinned a D) (sr : StronglyRational U)
    (r : J ↪ I) (s : SourceSum e (fun j => L (r j)))
    (rat : StronglyRational V) (hol : Holomorphic V) (x : I) :
    ∑ j, D.rep ModularGroup.S (r j) x = if x ∈ Set.range r then 1 else 0 := by
  let F := columnAt (family a.simple) (fun y => (L y).h)
  have inv (v : Test U) (z : ℂ) (hz : z ∈ upper) (y : I) :
      F (-z⁻¹) v y = z^v.k * ∑ t, D.rep ModularGroup.S y t * F z v t := by
    let w : UpperHalfPlane := ⟨z,hz⟩
    have t := q.law ModularGroup.S v.k v.v v.mem y w
    rw [q.fam,q.low,autFactor_eq_denom,ModularGroup.denom_S w] at t
    simp only [← traceBlock_coe,modular_S_smul,inv_neg] at t
    exact t
  have realized (v : Test U) : Realized v.k (fun z => ∑ j, F z v (r j)) := by
    refine ⟨pack V,rat,hol,e.f v.v,include_square e v.mem,fun z => ?_⟩
    have nz := rat.toStronglyFinite.vacuum_ne_zero
    refine Eq.trans ?_ (s.read nz sr.c2Cofinite (source_natural s nz) v.v z)
    apply sum_congr rfl
    intro j _
    unfold F
    rw [columnAt,traceBlock_coe]
    rfl
  let c (y : I) := ∑ j, (D.rep ModularGroup.S (r j) y - if y = r j then 1 else 0)
  have hz : Complex.I ∈ upper := by simp [upper]
  have van : c = 0 := by
    apply point_separates _ _ sr.c2Cofinite (lowest a.simple)
      (distinguish sr a.simple a.faithful) Complex.I hz
    intro v
    have h := (realized v).invert _ hz
    simp only [fun j => inv v _ hz (r j),← mul_sum] at h
    have t := mul_left_cancel₀ (pow_ne_zero v.k (nz_upper hz)) h
    unfold c
    simp only [sum_mul,sub_mul]
    rw [sum_comm]
    simp only [sum_sub_distrib,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
    exact sub_eq_zero.mpr t
  have h := congrFun van x
  simp only [c,sum_sub_distrib,Pi.zero_apply,sub_eq_zero] at h
  rw [h]
  split
  · next m =>
      obtain ⟨j,rfl⟩ := m
      simp [r.injective.eq_iff]
  · next no =>
      have n (j) : x ≠ r j := fun eq => no ⟨j,eq.symm⟩
      simp [n]

#print axioms source_natural
#print axioms Pinned.indicator
end MonsterRoute.Fusion
