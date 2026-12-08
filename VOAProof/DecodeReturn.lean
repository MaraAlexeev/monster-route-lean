import NormalizedReturns
import ReadPair

/-! Recover every interior component of a possible vertical action
from the known returns. A single nonzero state of opposite charge
detects the whole target piece, in all weights at once. -/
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
variable {e : ExtendsFixed g W} {pos : 0 < n} {per : g^n = 1}
    {data : ThreePoints F Q s r P z b}
    {Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g)}

def observe (Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g))
    (r : End ℂ s.carrier) (j : Fin n) (u : B) : piece s r j →ₗ[ℂ] (ℤ → A) :=
  LinearMap.pi fun k => (Z.val ((k:ℂ)/n) u).comp (piece s r j).subtype

theorem RowProducts.detect (law : RowProducts e z b F Q s r P pos per data Z)
    (j : Fin n) {u} (bu : u ∈ part z b⁻¹) (nu : u ≠ 0) :
    Function.Injective (observe Z r j u) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  apply (Submodule.mem_bot ℂ).mpr
  apply Subtype.ext
  change x.val = 0
  by_contra nx
  obtain ⟨q,nq⟩ := law.live j u bu nu x.val x.property nx
  have pr := Fractional.primitive pos
  have na := pow_ne_zero j.val (pr.ne_zero pos.ne')
  have ra : (Fractional.root n ^ j.val)^n = 1 := by
    rw [pow_right_comm,pr.pow_eq_one,one_pow]
  obtain ⟨k,rfl⟩ := (law.support _ na ra _ bu _ (End.mem_eigenspace_iff.mp x.property) q nq).2
  exact nq (congrFun (LinearMap.mem_ker.mp hx) k)

/-- A decoder only has a prescribed value on genuine streams.
Off their image, any linear extension works for the necessity theorem. -/
structure Reader (z : Aut W) (b : ℂ) (Z : IntertwiningOperator (along e)
    (fixedRow s pos) (fixedSource g)) (r : End ℂ s.carrier) (j : Fin n) where
  u : B
  phase : u ∈ part z b⁻¹
  live : u ≠ 0
  degree : ℤ
  hom : u ∈ W.grading degree
  index : ℕ
  root : Fractional.root n ^ index = b⁻¹
  decode : (ℤ → A) →ₗ[ℂ] piece s r j
  left : ∀ x, decode (observe Z r j u x) = x

theorem RowProducts.reader (law : RowProducts e z b F Q s r P pos per data Z)
    (sw : W.IsSimple) (ord : orderOf z = n) (rb : b^n = 1) (j : Fin n) :
    Nonempty (Reader z b Z r j) := by
  let _ : NeZero n := ⟨pos.ne'⟩
  obtain ⟨l,_,eq⟩ := (Fractional.primitive pos).eq_pow_of_pow_eq_one
    (show (b⁻¹)^n = 1 by rw [inv_pow,rb,inv_one])
  obtain ⟨u,bu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Branches.every_phase sw pos ord (Fractional.primitive pos) l)
  rw [eq] at bu
  obtain ⟨d,v,dv,bv,nv,_⟩ := short_ordinary pos (by rw [← ord,pow_orderOf_eq_one])
    (show b⁻¹ ≠ 0 by rw [← eq]; exact pow_ne_zero _ ((Fractional.primitive pos).ne_zero pos.ne'))
    (by rw [inv_pow,rb,inv_one]) bu nu
  obtain ⟨L,hL⟩ := (observe Z r j v).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (law.detect j bv nv))
  exact ⟨⟨v,bv,nv,d,dv,l,eq,L,fun x => LinearMap.congr_fun hL x⟩⟩

namespace Reader
variable {j : Fin n} (D : Reader z b Z r j)

/-- R gives the single returns of the input. The two-mode calculation
uses only these returns and multiplication in W. -/
def predict (c : ℕ) (R : B → ℤ → A) (v : B) (q : ℤ) : piece s r j :=
  D.decode (fun m => readPair W n (D.index*c) R D.u v m q)

/-- If a vertical column is a twist of W by a power of z and has
these returns, the component landing in the specified row is forced.
The two return identities concern only arrows to row zero. -/
theorem component {M : Type} [AddCommGroup M] [Module ℂ M] (c : ℕ)
    (T : TwistedModule (z^c) n M) (out : M →ₗ[ℂ] A) (take : M →ₗ[ℂ] piece s r j)
    (probe : ∀ m y, out (T.YM D.u m y) = observe Z r j D.u (take y) m)
    (x : M) {R : B → ℤ → A} (ret : ∀ w k, R w k = out (T.YM w k x))
    (v : B) (q : ℤ) : D.predict c R v q = take (T.YM v q x) := by
  have hu : D.u ∈ (z^c).twistedEigenspace n (D.index*c) := by
    rw [← Fractional.phase_eq,mem,power D.phase,pow_mul,D.root]
  unfold predict
  conv_rhs => rw [← D.left (take (T.YM v q x))]
  apply congrArg D.decode
  funext m
  rw [read_pair pos T out x ret hu,probe]

end Reader
#print axioms RowProducts.reader
#print axioms Reader.component
end MonsterRoute.PowerSectors.Desc
end
