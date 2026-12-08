import CyclicInduction
import CyclicQuotient

/-! Every nonzero vector in a single summand generates the induced twist.
A simple quotient thus retains each summand. There is no hypothesis
that weights of distinct summands lie in distinct cosets. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Phases.Axis
open VOA Products Fractional Channels Fractional.CyclicQuotient
universe v u
set_option maxHeartbeats 3100000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D V : Type} [AddCommGroup D] [Module ℂ D] [AddCommGroup V] [Module ℂ V]
    {W : VertexOperatorAlgebra D} {H : VertexOperatorAlgebra V}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Balanced C]
    {G : Type} [AddCommGroup G] [Fintype G]
    {A : Phases C G} {a : A.Onto} {R : Realization W C}
    {B : Axis A a R H} {g : Aut H} {N : ℕ}
    (F : Orbit A a R) (pos : 0 < N) (period : ∀ i : G, N • i = 0)

include pos period in
omit [Fintype G] in
theorem coefficient (i j k : G) (p : i+j=k) :
    ∃ m : ℤ, ∃ u v, (F.op i j k p).val ((m:ℂ)/N) u v ≠ 0 := by
  by_contra! z
  apply F.op_ne i j k p
  apply Subtype.ext
  funext n
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  change (F.op i j k p).val n u v = 0
  by_cases e : phase n = F.char i
  · have h : phase ((N:ℂ)*n) = 1 := by
      rw [show phase ((N:ℂ)*n) = phase n ^ N by
        rw [phase,phase,← Complex.exp_nat_mul];congr 1;ring,
        e,← character_smul,period,F.first]
    obtain ⟨m,t⟩ := (phase_integral _).mp h
    have eq : (m:ℂ)/N = n := (div_eq_iff (by exact_mod_cast pos.ne' : (N:ℂ) ≠ 0)).mpr
      (t.symm.trans (mul_comm ..))
    rw [← eq]
    exact z m u v
  exact F.op_zero _ _ _ _ _ e u v

variable (c : C2Cofinite W) (match_phase : B.Aligned F g N)

theorem full_row (S : Submodule ℂ (RowSum.Space F.row))
    (st : CyclicQuotient.stable (B.twisted F c pos match_phase) S) (i : G)
    (x : (F.row i).carrier) (nx : x ≠ 0) (m : RowSum.put F.row i x ∈ S) :
    ∀ y, RowSum.put F.row i y ∈ S := by
  let U := S.comap (RowSum.put F.row i)
  have inv : ∀ u k y, y ∈ U → (F.row i).isMod.act u k y ∈ U := by
    intro u k y h
    change RowSum.put F.row i _ ∈ S
    rw [← B.integral_on F N pos]
    exact st _ _ _ h
  have t : U = ⊤ := ((R.simple _ (F.unitLike i)).2 ⟨U,fun u k _ => inv u k _⟩).resolve_left
    (fun e => nx (e.le m))
  exact fun y => t.ge trivial

include period in
theorem generates (j : G) (x : (F.row j).carrier) (nx : x ≠ 0) :
    Generates (B.twisted F c pos match_phase) (RowSum.put F.row j x) := by
  intro S st m
  apply top_unique
  intro y _
  rw [← RowSum.total F.row y]
  apply Submodule.sum_mem
  intro k _
  have p : k-j+j=k := sub_add_cancel ..
  obtain ⟨l,u,v,nz⟩ := coefficient F pos period _ _ _ p
  have r := st (B.split.put (k-j) u) l _
    (full_row F pos c match_phase S st j x nx m v)
  change B.modes F N _ _ (RowSum.put F.row j v) ∈ S at r
  rw [modes,B.split.single _ _ _ _ _ p] at r
  exact full_row F pos c match_phase S st k _ nz r _

#print axioms generates
end MonsterRoute.OppositeTensor.Phases.Axis
