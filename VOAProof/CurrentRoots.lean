import RootReturn

/-! Put the current action in coordinates adapted to its fixed currents. -/
noncomputable section
namespace MonsterRoute.Periodic
open VOA VOA.CartanLattices Alcove
set_option maxHeartbeats 1000000
open VOA.LatGen VOA.AffineGeneral.LatticeLie VOA.Moonshine
set_option synthInstance.maxSize 4096

abbrev rootVec : Roots3 → Curr := eV triple ev3 pd3
abbrev standard : LieSubalgebra ℂ Curr := latticeCartan triple ev3 pd3

theorem central_equiv {L : Type} [LieRing L] [LieAlgebra ℂ L]
    (g p : L ≃ₗ⁅ℂ⁆ L) (x : L) :
    p x ∈ fixedCentralizer g ↔ ∀ y, p.symm (g (p y)) = y → ⁅x,y⁆ = 0 := by
  constructor
  · intro h y hy
    apply p.injective
    change p ⁅x,y⁆ = p 0
    have t : g (p y) = p y := (p.apply_symm_apply _).symm.trans (congrArg p hy)
    rw [p.map_lie,h _ t,map_zero]
  · intro h y hy
    obtain ⟨z,rfl⟩ := p.surjective y
    change ⁅p x,p z⁆ = 0
    have t : p.symm (g (p z)) = z := (congrArg p.symm hy).trans (p.symm_apply_apply z)
    rw [← p.map_lie,h z t,map_zero]

theorem stable_iff {L : Type} [LieRing L] [LieAlgebra ℂ L]
    (g : L ≃ₗ⁅ℂ⁆ L) (x : L) : g x ∈ fixedCentralizer g ↔ x ∈ fixedCentralizer g := by
  refine ⟨fun h y hy => g.injective ?_,stable g⟩
  change g ⁅x,y⁆ = g 0
  rw [g.map_lie,hy,h _ hy,map_zero]

structure RootAction (g : Aut (start 3)) where
  p : Curr ≃ₗ⁅ℂ⁆ Curr
  σ : Equiv.Perm Roots3
  π : Equiv.Perm (Fin 3)
  sends : ∀ i, Sends σ i (π i)
  moves : ∀ (n : ℕ) a, ∃ z : ℂˣ,
    (act g ^ n) (p (rootVec a)) = (z:ℂ) • p (rootVec ((σ^n) a))
  returns : ∀ (n : ℕ) i, (π^n) i = i → ∀ x hx, (σ^n) (br i x hx) = br i x hx

theorem current_roots {g : Aut (start 3)} (pos : 0 < orderOf g)
    (e : ExtendsFixed g leechVOA) : Nonempty (RootAction g) := by
  classical
  let : standard.IsCartanSubalgebra := lattice_cartan triple ev3 pd3 triple_gen
  obtain ⟨p,hp,_⟩ := current_coordinates pos e standard
  let f := p.trans ((currentAction g).trans p.symm)
  have conj (x : Curr) : p (f x) = currentAction g (p x) := p.apply_symm_apply _
  have pres (x : Curr) : f x ∈ standard ↔ x ∈ standard := by
    rw [← hp,conj,stable_iff,hp]
  obtain ⟨σ,c,moves,cor,iso⟩ := root_isometry triple ev3 pd3 triple_gen f pres
  have cent (x : Curr) : x ∈ standard ↔ ∀ y, f y = y → ⁅x,y⁆ = 0 :=
    (hp x).symm.trans (central_equiv _ _ x)
  have comm (x y : Curr) (hx : f x = x) (hy : f y = y) : ⁅x,y⁆ = 0 := by
    apply p.injective
    change p ⁅x,y⁆ = p 0
    rw [p.map_lie,map_zero]
    exact fixed_comm e _ _ ((conj x).symm.trans (congrArg p hx))
      ((conj y).symm.trans (congrArg p hy))
  obtain ⟨v,reg,fix⟩ := regular_weight triple ev3 pd3 f cent comm σ cor iso
  obtain ⟨π,send⟩ := block_perm iso
  refine ⟨⟨p,σ,π,send,?_,fun n i back =>
    return_pow iso v reg fix n i (by simpa only [back] using sends_pow send n i)⟩⟩
  intro n a
  induction n with
  | zero => exact ⟨1,by simp⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z * c ((σ^n) a),?_⟩
    rw [pow_succ',Module.End.mul_apply,hz,map_smul,pow_succ',Equiv.Perm.mul_apply,
      Units.val_mul,mul_smul]
    change (z:ℂ) • currentAction g (p (rootVec _)) = _
    have m : f (rootVec ((σ^n) a)) = (c ((σ^n) a) : ℂ) • rootVec (σ ((σ^n) a)) := moves ((σ^n) a)
    rw [← conj,m,map_smul]

theorem RootAction.period {g} (A : RootAction g) (i) : (A.π ^ orderOf g) i = i := by
  let a := br i (simple 0) (data_simple 0).1
  obtain ⟨z,hz⟩ := A.moves (orderOf g) a
  have per (x : Curr) : (act g ^ orderOf g) x = x := by
    apply Subtype.ext
    rw [current_power,pow_orderOf_eq_one]
    rfl
  rw [per,← map_smul] at hz
  have eq : (A.σ ^ orderOf g) a = a := by
    apply line_unique triple ev3 pd3 triple_gen _ _ z 1
    rw [Units.val_one,one_smul]
    exact (A.p.injective hz).symm
  obtain ⟨y,hy,t⟩ := sends_pow A.sends (orderOf g) i (simple 0) (data_simple 0).1
  exact br_index (t.symm.trans eq)

#print axioms current_roots
end MonsterRoute.Periodic
