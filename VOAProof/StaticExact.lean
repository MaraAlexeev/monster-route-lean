import StaticCircles
import LineTurn

/-! Exactness of the old-action test. Once a simple self-dual
line exists, its detected Zhu relations depend only on the neutral
action, the grading and the dual turn. -/
noncomputable section
namespace MonsterRoute.Canonical.Static.Data.Realized
open VOA VOA.VertexOperatorAlgebra Products Fractional.Column Module
set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {D : Data A B} {g : Aut V} {j : B → A} {Q : InvariantForm V}
    (H : D.Realized g j) (inv : Q.IsFullyInvariant) (fix : ∀ w, g (j w) = j w)

include H inv fix in
theorem pair_circle {a b : ℂ} {u v : A} {r : ℕ} {d : ℤ}
    (p : u ∈ part g a) (q : v ∈ part g b) (m : u ∈ V.grading r) (n : v ∈ V.grading d) :
    trace Q j (zhuMul V (V.L (-1) u + V.L 0 u) v) ∈ D.circles := by
  rw [zhuMul_L_base V m,map_sum]
  by_cases e : a*b = 1
  · have t : D.Supported a (Q.form v) := by
      refine ⟨⟨d,fun k ne x h => Q.orthogonal_of_ne ne n (H.grade ▸ h)⟩,fun x => ?_⟩
      have z := DoubleCover.invariant inv g v x
      rw [mem.mp q,map_smul,LinearMap.smul_apply,smul_eq_mul] at z
      rw [H.turn,← z,← mul_assoc,e,one_mul]
    refine Submodule.subset_span ⟨a,r,u,Q.form v,(H.turn u).trans (mem.mp p),H.grade.symm ▸ m,t,?_⟩
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
    exact congrArg _ (funext fun w => (H.reads inv m _ _ w).symm)
  apply Submodule.sum_mem
  intro k _
  rw [map_smul]
  apply Submodule.smul_mem
  have z : trace Q j (V.smul u ((k:ℤ)-2) v) = 0 := by
    funext w
    have t := DoubleCover.invariant inv g (V.smul u ((k:ℤ)-2) v) (j w)
    rw [mem.mp (multiply p q _),fix,map_smul,LinearMap.smul_apply,smul_eq_mul] at t
    exact (mul_eq_zero.mp ((sub_mul _ _ _).trans
      (sub_eq_zero.mpr (t.trans (one_mul _).symm)))).resolve_left (sub_ne_zero.mpr e)
  rw [z]
  exact Submodule.zero_mem _

variable {N : ℕ} [NeZero N] {a : ℂ} (L : Line V N) (pr : IsPrimitiveRoot a N)
    (proj : ∀ i d x, x ∈ V.grading d → L.p i x ∈ V.grading d)

include H inv fix proj in
theorem image (eq : g = L.turn pr) : O V ≤ D.circles.comap (trace Q j) := by
  subst g
  let F := fun x y => zhuMul V (V.L (-1) x + V.L 0 x) y
  let K := D.circles.comap (trace Q j)
  have add (x y z) : F (x+y) z = F x z + F y z := by
    unfold F
    rw [map_add,map_add,add_add_add_comm,zhuMul_add_left]
  have add' (x y z) : F x (y+z) = F x y + F x z := zhuMul_add_right _ _ _ _
  rw [O_eq_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨u,v,rfl⟩
  change F u v ∈ K
  refine DoubleCover.by_grade V (fun y => F y v ∈ K) ?_
    (fun _ _ h t => by rw [add];exact K.add_mem h t) u
  intro d x m
  rcases lt_or_ge d 0 with neg|pos
  · rw [V.positivity d neg,Submodule.mem_bot] at m
    unfold F
    rw [m,map_zero,map_zero,add_zero,zhuMul_zero_left]
    exact K.zero_mem
  obtain ⟨r,rfl⟩ : ∃ r : ℕ, d = (r:ℤ) := ⟨d.toNat,by omega⟩
  refine DoubleCover.by_grade V (fun y => F x y ∈ K) ?_
    (fun _ _ h t => by rw [add'];exact K.add_mem h t) v
  intro e y n
  refine L.toBlocks.total_of_add x (fun z => F z y ∈ K)
    (fun _ _ h t => by rw [add];exact K.add_mem h t) (fun i => ?_)
  refine L.toBlocks.total_of_add y (fun z => F (L.p i x) z ∈ K)
    (fun _ _ h t => by rw [add'];exact K.add_mem h t) (fun l => ?_)
  exact H.pair_circle inv fix (L.eigen pr (L.same i x)) (L.eigen pr (L.same l y))
    (proj i _ _ m) (proj l _ _ n)

include H inv fix proj in
theorem complete (eq : g = L.turn pr) (unit : Q.form V.vacuum V.vacuum = 1)
    (van : ∀ d : ℤ, 0 < d → ∀ x ∈ V.grading d, g x = x → x ∈ O V) : D.Test := by
  intro d p x m e
  rw [H.grade] at m
  rw [H.turn] at e
  have t : trace Q j x ∈ D.circles := H.image inv fix L pr proj eq (van d p x m e)
  have f : D.read d x (-1) D.vac = trace Q j x := by
    funext w
    rw [H.vacuum unit,H.reads inv m,V.smul_vacuum_neg_one]
    rfl
  rwa [f]

#print axioms image
#print axioms complete
end MonsterRoute.Canonical.Static.Data.Realized
