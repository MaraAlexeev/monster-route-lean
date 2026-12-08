import KnownPower
import PairedAxes

/-! Two old reads, at n+1 and n, determine the joined character.
Every nonidentity row has positive lowest weight by the known twist
bound. The first row inherits all integral weights in the mixed twist. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Phases.Axis
open VOA Products Fractional
universe v u
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D V : Type} [AddCommGroup D] [Module ℂ D] [AddCommGroup V] [Module ℂ V]
    {W : VertexOperatorAlgebra D} {H : VertexOperatorAlgebra V}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Balanced C] [Abelian C]
    {n : ℕ} [NeZero n] {A P : Phases C (ZMod (2*n))} {a : A.Onto} (p : P.Onto)
    {R : Realization W C} {B : Axis A a R H} {g : Aut H}
    {S : SimpleScalars C} (s : Scalars R) (same : s.value = S.value)
    (mark : B.Marked g) (c : C2Cofinite W) (one : Simple (𝟙_ C))
    (all : ∀ w, g w = w → ∃ u, B.split.put 0 (B.base u) = w)
local notation "e" => ((n+1:ℕ) : ZMod (2*n))
local notation "j" => (n : ZMod (2*n))
local notation "r" => Fractional.root (2*n)

private theorem sum_labels (n : ℕ) :
    ((n+1:ℕ) : ZMod (2*n)) + (n : ZMod (2*n)) = 1 := by
  rw [← Nat.cast_add,show n+1+n=2*n+1 by omega,Nat.cast_add,ZMod.natCast_self,Nat.cast_one,zero_add]

include s same mark c one all in
theorem calibrate (ord : orderOf g = 2*n) (sep : Separates g (2*n))
    (even : B.Known (P.row p R e) g (n+1)) (half : B.Known (P.row p R j) g n) :
    S.Pair (A.obj 1) (P.obj 1) (r⁻¹) := by
  have x := known_pair all s same mark c one ord sep (P.invertible p e) even
  have y := known_pair all s same mark c one ord sep (P.invertible p j) half
  have t := pair_add p (sum_labels n) x y
  rw [← mul_inv,← pow_add,show n+1+n=2*n+1 by omega,pow_succ,
    (Fractional.primitive (NeZero.pos (2*n))).pow_eq_one,one_mul] at t
  exact t

omit [Abelian C] in
theorem integral_pair (R : Realization W C)
    (even : Channels.phase (P.row p R e).h = 1) (half : Channels.phase (P.row p R j).h = 1)
    (i : ZMod (2*n)) : ∃ d : ℤ, (P.row p R i).h = d :=
  integral_all p R (by rw [integral_add p R _ _ _ (sum_labels n),even,half,mul_one]) i

include s same mark c in
theorem positive_of_pair (t : S.Pair (A.obj 1) (P.obj 1) (r⁻¹))
    (positive : ∀ i : ℕ, 0 < i → i < 2*n → ∀ u : Sample (g^i) (2*n), 0 < u.w.re)
    (i : ZMod (2*n)) (ne : i ≠ 0) : 0 < (P.row p R i).h.re := by
  have y := (t.symm.at_index p i).symm
  rw [inv_pow] at y
  obtain ⟨u,⟨q⟩⟩ := read_at mark s same c (P.invertible p i) y
  have nz : 0 < i.val := Nat.pos_of_ne_zero (fun z => ne (by
    rw [← ZMod.natCast_zmod_val i,z,Nat.cast_zero]))
  exact (positive i.val nz i.val_lt u).trans_le (u.low _ (q.live _ (P.row p R i).realized))

include s same mark c in
theorem first_of_pair (t : S.Pair (A.obj 1) (P.obj 1) (r⁻¹))
    (int : ∃ d : ℤ, (P.row p R 1).h = d)
    (live : ∀ u : Sample g (2*n), u.twist.weight 1 ≠ ⊥) :
    (P.row p R 1).isMod.weight 1 ≠ ⊥ := by
  obtain ⟨u,⟨q⟩⟩ := read_at (k:=1) mark s same c (P.invertible p 1) (by rw [pow_one];exact t)
  have m : ∀ v : Sample (g^1) (2*n), v.twist.weight 1 ≠ ⊥ := by rw [pow_one];exact live
  simpa only [Int.cast_one] using! q.back (by rw [pow_one];exact Fractional.primitive (NeZero.pos _))
    ((Channels.phase_integral _).mpr int) 1 (by simpa using m u)

#print axioms calibrate
#print axioms positive_of_pair
#print axioms first_of_pair
end MonsterRoute.OppositeTensor.Phases.Axis
