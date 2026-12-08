import ProbeCriterion

/-! Turn old-output maps into a separating scalar table. The only
separation input is a nonzero marked value for every nonzero vector.
The terminal projection is forced by the vacuum return. -/
noncomputable section
namespace MonsterRoute.Fractional.Column
open VOA VOA.VertexOperatorAlgebra Module Products
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup B] [Module ℂ B] {V : VertexOperatorAlgebra A} {g : Aut V}

structure Mark (g : Aut V) (B : Type) [AddCommGroup B] [Module ℂ B] where
  u : A
  j : ℕ
  k : ℤ
  phase : u ∈ g.twistedEigenspace 2 j
  parity : (k+j)%2 = 0
  f : Dual ℂ B

def unitMark (g : Aut V) (f : Dual ℂ B) : Mark g B where
  u := V.vacuum
  j := 0
  k := -2
  phase := by rw [← phase_eq,pow_zero,fixed,g.map_vacuum]
  parity := by decide
  f := f

structure OldReturns (g : Aut V) (M B : Type) [AddCommGroup M] [Module ℂ M]
    [AddCommGroup B] [Module ℂ B] where
  read : A → ℤ → M →ₗ[ℂ] B
  detect : ∀ x, x ≠ 0 → ∃ j u, u ∈ g.twistedEigenspace 2 j ∧
    ∃ k : ℤ, (k+j)%2 = 0 ∧ read u k x ≠ 0

namespace OldReturns
variable (D : OldReturns g M B)

def probes : Probes (Mark g B) M where
  p := fun t => t.f.comp (D.read t.u t.k)
  sep := by
    intro x h
    by_contra nx
    obtain ⟨j,u,hu,k,p,n⟩ := D.detect x nx
    obtain ⟨f,e⟩ := Module.Projective.exists_dual_eq_one ℂ n
    exact one_ne_zero (e.symm.trans (h ⟨u,j,k,hu,p,f⟩))

def table : Table g D.probes where
  B := fun t u k => t.f.comp (D.read u k)
  w := Mark.u
  j := Mark.j
  m := Mark.k
  phase := Mark.phase
  parity := Mark.parity
  marked := fun _ => rfl

theorem marks : D.table.marked_unit :=
  fun t => ⟨unitMark g t.f,rfl,rfl,rfl⟩

def realizes (T : TwistedModule g 2 M) : Prop :=
  ∀ u k x, D.read u k x = D.read V.vacuum (-2) (T.YM u k x)

theorem agrees_iff (T : TwistedModule g 2 M) : D.table.agrees T ↔ D.realizes T := by
  constructor
  · intro h u k x
    apply sub_eq_zero.mp
    by_contra nz
    obtain ⟨f,e⟩ := Module.Projective.exists_dual_eq_one ℂ nz
    obtain ⟨q,t⟩ := h (unitMark g f)
    change ∀ a r y, f (D.read a r y) = q (T.YM a r y) at t
    rw [map_sub,t,t,T.vacuum_YM] at e
    norm_num at e
  exact fun h i => ⟨i.f.comp (D.read V.vacuum (-2)),fun u k x => congrArg i.f (h u k x)⟩

theorem criterion (per : g^2 = 1) :
    (∃ T : TwistedModule g 2 M, halfGrid T ∧ D.realizes T) ↔
      ∃ R : Responses D.probes A, D.table.Evaluated R ∧ Nonempty (Test g R) := by
  simp_rw [← D.agrees_iff]
  exact D.table.criterion per D.marks

theorem unique {T U : TwistedModule g 2 M} (a : D.realizes T) (b : D.realizes U) :
    T.YM = U.YM := D.table.unique ((D.agrees_iff T).mpr a) ((D.agrees_iff U).mpr b)

#print axioms criterion
#print axioms unique
end OldReturns
end MonsterRoute.Fractional.Column
