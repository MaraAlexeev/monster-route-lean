import CyclicGraph

/-! One matching pair in the opposite phase is enough. Enlarge that
pair by all left and right fixed actions. Associativity preserves the
matching of products with the generating phase. -/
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

theorem paired_over (c : Cycle g z n) (pr : IsPrimitiveRoot a n)
    (u : Covers g z 1 U) (x : Covers g z a X) (y : Covers g z a⁻¹ Y)
    (hx : Based V W U X) (hy : Based V W U Y)
    (lx : Live X) (ly : Live Y) (f : Faithful U)
    (vac : (V.vacuum,W.vacuum) ∈ U) (om : (V.conformalVector,W.conformalVector) ∈ U)
    (xy : X ⊙ Y ≤ U) : ∃ j : Inclusion V W, Function.Bijective j.f ∧
      (∀ x y, (x,y) ∈ U → j.f x = y) ∧ ∀ x, j.f (g x) = z (j.f x) := by
  have nz := pr.ne_zero c.pos.ne'
  have inv : X ⊙ Y = U := by
    have d := x.product y c pr.pow_eq_one nz (inv_ne_zero nz) ly
    rw [mul_inv_cancel₀ nz] at d
    apply le_antisymm xy
    rintro ⟨p,q⟩ h
    obtain ⟨v,hv⟩ := d.fst _ (u.phase _ h).1
    rwa [← f.unique (xy hv) h]
  have xp := u.powers x c pr.pow_eq_one nz lx
  have last := xp n
  rw [pr.pow_eq_one] at last
  have rev := u.powers y c (by rw [inv_pow,pr.pow_eq_one,inv_one]) (inv_ne_zero nz) ly n
  rw [inv_pow,pr.pow_eq_one,inv_one] at rev
  have faithful := return_faithful (hx.inverse hy inv n) rev f
  obtain ⟨d,nd,ret⟩ := scalar_return c u last faithful om (hx.left_unit n)
  obtain ⟨t,nt,wrap⟩ := closes c.pos nd ret
  exact close_graph_over c pr hx f vac om wrap (fun i => (xp i).scaled (pow_ne_zero _ nt))

theorem paired (c : Cycle g z n) (pr : IsPrimitiveRoot a n)
    (u : Covers g z 1 U) (x : Covers g z a X) (y : Covers g z a⁻¹ Y)
    (hx : Based V W U X) (hy : Based V W U Y)
    (lx : Live X) (ly : Live Y) (f : Faithful U)
    (vac : (V.vacuum,W.vacuum) ∈ U) (om : (V.conformalVector,W.conformalVector) ∈ U)
    (xy : X ⊙ Y ≤ U) : ∃ j : Inclusion V W, Function.Bijective j.f := by
  obtain ⟨j,b,_⟩ := paired_over c pr u x y hx hy lx ly f vac om xy
  exact ⟨j,b⟩

theorem seed_over (c : Cycle g z n) (pr : IsPrimitiveRoot a n)
    (u : Covers g z 1 U) (x : Covers g z a X) (hx : Based V W U X)
    (lx : Live X) (f : Faithful U)
    (vac : (V.vacuum,W.vacuum) ∈ U) (om : (V.conformalVector,W.conformalVector) ∈ U)
    (p : P) (hp : p.1 ∈ part g a⁻¹) (hq : p.2 ∈ part z a⁻¹) (np : p.1 ≠ 0) (nq : p.2 ≠ 0)
    (pair : ∀ v ∈ X, ∀ i, m v i p ∈ U) :
    ∃ j : Inclusion V W, Function.Bijective j.f ∧
      (∀ x y, (x,y) ∈ U → j.f x = y) ∧ ∀ x, j.f (g x) = z (j.f x) := by
  let D := Submodule.span ℂ ({p} : Set (A × B))
  let Y := (U ⊙ D) ⊙ U
  have pd : p ∈ D := Submodule.subset_span rfl
  have vd : ∀ v ∈ D, v ∈ Y := by
    intro v hv
    have t := basic V W (basic V W vac hv (-1)) vac (-1)
    simpa [act,PreVertexAlgebra.smul_vacuum_left,V.smul_vacuum_neg_one,W.smul_vacuum_neg_one] using t
  have lu : U ⊙ Y = Y := by
    unfold Y
    rw [← assoc,← assoc,hx.unit]
  have ru : Y ⊙ U = Y := by
    unfold Y
    rw [assoc V W (U ⊙ D),hx.unit]
  have phase : Y ≤ (part g a⁻¹).prod (part z a⁻¹) := by
    let T := (part g a⁻¹).prod (part z a⁻¹)
    have d : D ≤ T := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨hp,hq⟩)
    have l : U ⊙ D ≤ T := by
      apply bound
      intro v hv w hw i
      exact ⟨by simpa [act] using multiply (u.phase _ hv).1 (d hw).1 i,
        by simpa [act] using multiply (u.phase _ hv).2 (d hw).2 i⟩
    apply bound
    intro v hv w hw i
    exact ⟨by simpa [act] using multiply (l hv).1 (u.phase _ hw).1 i,
      by simpa [act] using multiply (l hv).2 (u.phase _ hw).2 i⟩
  have cover : Covers g z a⁻¹ Y := by
    have nz := inv_ne_zero (pr.ne_zero c.pos.ne')
    refine ⟨fun _ h => phase h,?_,?_⟩
    · have inc := phase_span c.simple c.pos c.per one_ne_zero nz (one_pow n) hp np
        (Y.map (LinearMap.fst ℂ A B)) (by
          intro v hv i
          obtain ⟨w,hw⟩ := u.fst _ hv
          exact ⟨_,lu ▸ basic V W hw (vd p pd) i,rfl⟩)
      rw [one_mul] at inc
      intro v hv
      obtain ⟨⟨s,t⟩,h,e⟩ := inc hv
      change s = v at e
      exact ⟨t,e ▸ h⟩
    · have inc := phase_span c.simple' c.pos c.per' one_ne_zero nz (one_pow n) hq nq
        (Y.map (LinearMap.snd ℂ A B)) (by
          intro v hv i
          obtain ⟨w,hw⟩ := u.snd _ hv
          exact ⟨_,lu ▸ basic V W hw (vd p pd) i,rfl⟩)
      rw [one_mul] at inc
      intro v hv
      obtain ⟨⟨s,t⟩,h,e⟩ := inc hv
      change t = v at e
      exact ⟨s,e ▸ h⟩
  apply paired_over c pr u x cover hx ⟨hx.unit,lu,ru⟩ lx ⟨⟨p,vd p pd,np⟩,⟨p,vd p pd,nq⟩⟩ f vac om
  have small : X ⊙ D ≤ U := by
    apply bound
    intro v hv w hw i
    have inc : D ≤ U.comap (left V W v i) :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (pair v hv i))
    exact inc hw
  unfold Y
  rw [← assoc,← assoc,hx.r]
  exact (mono V W small le_rfl).trans hx.unit.le

theorem seed (c : Cycle g z n) (pr : IsPrimitiveRoot a n)
    (u : Covers g z 1 U) (x : Covers g z a X) (hx : Based V W U X)
    (lx : Live X) (f : Faithful U)
    (vac : (V.vacuum,W.vacuum) ∈ U) (om : (V.conformalVector,W.conformalVector) ∈ U)
    (p : P) (hp : p.1 ∈ part g a⁻¹) (hq : p.2 ∈ part z a⁻¹) (np : p.1 ≠ 0) (nq : p.2 ≠ 0)
    (pair : ∀ v ∈ X, ∀ i, m v i p ∈ U) :
    ∃ j : Inclusion V W, Function.Bijective j.f := by
  obtain ⟨j,b,_⟩ := seed_over c pr u x hx lx f vac om p hp hq np nq pair
  exact ⟨j,b⟩

#print axioms paired
#print axioms seed
end MonsterRoute.Products
