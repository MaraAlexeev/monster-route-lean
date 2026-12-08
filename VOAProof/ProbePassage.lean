import HalfForecast
import ProbeJacobi
import HalfSeed

/-! The half-column can be recovered from scalar three-point returns.
All motion between nonzero blocks is evaluated by triangular reduction
and finite contraction. Existence still requires the scalar relation
and Jacobi tests. The terminal coefficients must already have been
put in the order and local coordinates of the vertical fields. -/
noncomputable section
namespace MonsterRoute.Fractional.Column
open VOA Module
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M I : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {P : Probes I M}

namespace Table
variable (B : Table g P) (R : Responses P A)

/-- Include the terminal tests themselves as probes, by marking the
vacuum mode at −1. For these probes the requested scalar is already
in the one-mode table. All other values follow by triangular reduction. -/
def Evaluated : Prop :=
  B.predicts R ∧ ∀ i, ∃ t, B.w t = V.vacuum ∧ B.m t = -2 ∧ B.B t = B.B i ∧
    ∀ u k x, R.value u k x t = B.B i u k x

theorem realizes (e : B.Evaluated R) (L : Laws g R) : B.agrees L.twist := by
  intro i
  obtain ⟨t,_,_,_,m⟩ := e.2 i
  exact ⟨P.p t,fun u k x => (m u k x).symm.trans (R.single u k x t).symm⟩

theorem only (e : B.Evaluated R) (L : Laws g R) (T : TwistedModule g 2 M)
    (h : B.agrees T) : T.YM = L.twist.YM := B.realizes_oracle h e.1

/-- The putative responses have no freedom as scalar values. -/
theorem forced_values {S : Responses P A} (e : B.predicts R) (h : B.predicts S) :
    R.value = S.value := by
  funext v q x i
  obtain ⟨a,b,f⟩ := e v q x i
  obtain ⟨c,d,t⟩ := h v q x i
  exact (f (max a c) (le_max_left _ _) (max b d) (le_max_left _ _)).symm.trans
    (t _ (le_max_right _ _) _ (le_max_right _ _))

#print axioms realizes
#print axioms only
end Table
end MonsterRoute.Fractional.Column

namespace MonsterRoute.Canonical
open VOA Products Fractional Fractional.Column
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {X Z : Obj} {g h : Aut X.V} {n : ℕ} {z : Aut Z.V}
    {j : ExtendsFixed (g*h) Z.V}

/-- All compatibility tests for this alternative are scalar.
In particular the old neutral map is tested by terminal probes. -/
structure ReturnTests (j : ExtendsFixed (g*h) Z.V) (v : Aut Z.V)
    (I M : Type) [AddCommGroup M] [Module ℂ M] where
  probes : Probes I M
  table : Table v probes
  responses : Responses probes Z.A
  evaluated : table.Evaluated responses
  laws : Laws v responses
  old : X.A →ₗ[ℂ] M
  live : ∃ x ∈ part (g*h) (-1), old x ≠ 0
  neutral : ∀ (u : (orbifold (Subgroup.zpowers (g*h))).carrier) i x t,
    probes.p t (old (X.V.smul u.val i x)) = responses.value (j.f u) (2*i) (old x) t

theorem ReturnTests.extract {I M : Type} [AddCommGroup M] [Module ℂ M]
    (B : ReturnTests (X := X) (Z := Z) (g := g) (h := h) j (z^n) I M)
    (simple : X.V.IsSimple) (pn : 0 < n) (odd : Odd n)
    (comm : Commute g h) (pg : g^n = 1) (ph : h^2 = 1) (oz : orderOf z = 2*n) :
    ReverseHalf (X := X) (Z := Z) g h j z n := by
  have inter : HalfSeed.Acts (X := X) (Z := Z) j B.laws.twist B.old := fun u i x =>
    B.probes.ext (fun t => (B.neutral u i x t).trans (B.responses.single _ _ _ _).symm)
  have pv : (z^n)^2 = 1 := by rw [← pow_mul,mul_comm,← oz,pow_orderOf_eq_one]
  have pt : (g*h)^(2*n) = 1 := by
    rw [comm.mul_pow,mul_comm 2 n,pow_mul,pg,one_pow,one_mul,mul_comm n 2,pow_mul,ph,one_pow]
  obtain ⟨s,q,eq,x,m,nx⟩ := HalfSeed.extract (T := B.laws.twist) simple (by omega : 0 < 2*n) pt
    (by rw [pow_mul,neg_one_sq,one_pow]) pv B.laws.grid inter B.live
  have hh : (g*h)^n = h := by
    obtain ⟨k,hk⟩ := odd
    rw [comm.mul_pow,pg,one_mul,hk,pow_succ,pow_mul,ph,one_pow,one_mul]
  have hg : (g*h)^(n+1) = g := by
    rw [pow_succ,hh,← mul_assoc,← comm.eq,mul_assoc,← pow_two,ph,mul_one]
  have hx := power m n
  have gx := power m (n+1)
  obtain ⟨k,hk⟩ := odd
  rw [hh,hk,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul] at hx
  rw [hg,pow_succ,hk,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul,← pow_two,neg_one_sq,one_smul] at gx
  exact ⟨s,q,HalfSeed.into eq,eq,-1,IsPrimitiveRoot.neg_one 0 (by decide),x,gx,hx,nx⟩

#print axioms ReturnTests.extract
end MonsterRoute.Canonical
