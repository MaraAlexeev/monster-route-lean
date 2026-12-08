import ColumnField

/-! A lower bounded direct sum grading with finite dimensional pieces.
The compatible action problem now has explicit Jacobi equations. -/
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


open Fractional.Recovery
variable {e : ExtendsFixed g W} {j : Fin n}
namespace ReturnGrid
variable (T : ReturnGrid e n)

def put (j i : Fin n) : T.cell j i →ₗ[ℂ] T.space j :=
  LinearMap.single ℂ (fun k => T.cell j k) i

theorem sum_put (x : T.space j) : ∑ i, T.put j i (x i) = x :=
  LinearMap.sum_single_apply (fun k => ↥(T.cell j k)) x

theorem put_grade (i : Fin n) {h} (x : T.cell j i) (hx : x.val ∈ (T.rows i).X.twist.weight h) :
    T.put j i x ∈ T.grade j h := by
  intro k
  change (Pi.single (M := fun t => ↥(T.cell j t)) i x k).val ∈ _
  by_cases eq : k = i
  · subst k
    rwa [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne eq]
    exact Submodule.zero_mem _

theorem by_cell (i : Fin n) (P : T.cell j i → Prop)
    (hom : ∀ h (x : T.cell j i), x.val ∈ (T.rows i).X.twist.weight h → P x)
    (add : ∀ x y, P x → P y → P (x+y)) (x : T.cell j i) : P x := by
  have pr := Fractional.primitive T.pos
  have nz := pow_ne_zero j.val (pr.ne_zero T.pos.ne')
  have rt : (Fractional.root n ^ j.val)^n = 1 := by
    rw [pow_right_comm,pr.pow_eq_one,one_pow]
  refine by_column T.pos (T.rows i).law.row nz rt
    (fun y => ∃ hy : y ∈ T.cell j i, P ⟨y,hy⟩) ?_ ?_
    (End.mem_eigenspace_iff.mp x.property) |>.elim (fun _ h => h)
  · intro h y hy ay
    have mem : y ∈ T.cell j i := End.mem_eigenspace_iff.mpr ay
    exact ⟨mem,hom h ⟨y,mem⟩ hy⟩
  · rintro y z ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨Submodule.add_mem _ a b,add ⟨y,a⟩ ⟨z,b⟩ ha hb⟩

theorem spans (j : Fin n) : (⨆ h, T.grade j h) = ⊤ := by
  apply top_unique
  intro x _
  rw [← T.sum_put x]
  refine Submodule.sum_mem _ fun i _ =>
    T.by_cell i (fun y : T.cell j i => T.put j i y ∈ ⨆ h, T.grade j h) ?_ ?_ (x i)
  · exact fun h y hy => (le_iSup (T.grade j) h) (T.put_grade i y hy)
  · intro y z a b
    rw [map_add]
    exact Submodule.add_mem _ a b

theorem finite_grade (j : Fin n) (h : ℂ) : FiniteDimensional ℂ (T.grade j h) := by
  let _ : ∀ i, FiniteDimensional ℂ ((T.rows i).X.twist.weight h) :=
    fun i => (T.rows i).X.twist.finrank h
  let f : T.grade j h →ₗ[ℂ] ∀ i, (T.rows i).X.twist.weight h :=
    { toFun := fun x i => ⟨(x.val i).val,x.property i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective f
  intro x y eq
  exact Subtype.ext (funext fun i => Subtype.ext (congrArg (fun z : (T.rows i).X.twist.weight h => z.val) (congrFun eq i)))

theorem nonnegative (j : Fin n) (h : ℂ) (live : T.grade j h ≠ ⊥) : 0 ≤ h.re := by
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
  by_contra bad
  apply nx
  funext i
  apply Subtype.ext
  by_contra ne
  exact bad ((T.rows i).low.trans ((T.rows i).X.low h (fun eq => ne (eq.le (hx i)))))

namespace Column
variable {T} (C : T.Column j)

include C in
theorem internal : DirectSum.IsInternal (T.grade j) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ (T.spans j)
  exact (C.field W.conformalVector n).eigenspaces_iSupIndep.mono
    (fun h _ hx => End.mem_eigenspace_iff.mpr (C.energy h _ hx))

def JointJacobi : Prop :=
  ∀ (l : ℕ) (u : B), u ∈ (T.z^C.c).twistedEigenspace n l →
    ∀ (v : B) (x : T.space j) (p k m : ℤ), (k+l)%n = 0 →
      (∑ᶠ i : ℤ, (negOnePow i * cbz p i) •
        (C.field u (p*n+k-i*n) (C.field v (m+i*n) x) -
          negOnePow p • C.field v (p*n+m-i*n) (C.field u (k+i*n) x))) =
      ∑ᶠ i : ℕ, cbinom ((k:ℂ)/n) i • C.field (W.smul u (p+i) v) (k+m-i*n) x

def asTwist (jac : C.JointJacobi) : TwistedModule (T.z^C.c) n (T.space j) where
  YM := C.field
  vacuum_YM := C.vacuum
  truncation := C.truncation
  support := C.support
  jacobi := jac
  weight := T.grade j
  isInternal := C.internal
  L0_weight := C.energy
  finrank := T.finite_grade j
  boundedBelow := ⟨0,T.nonnegative j⟩

#print axioms asTwist
end Column
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
