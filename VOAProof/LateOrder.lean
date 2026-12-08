import ResidueBounds
import JetDerivative
import NativeWeak

/-! An ordered test at all sufficiently large numerators in a chosen
residue class. It is additive in each of the three states. -/
noncomputable section
namespace MonsterRoute.Fractional.Residue
open VOA VOA.VertexOperatorAlgebra VOA.TwistedReduction Module Jet
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {A M N : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {V : VertexOperatorAlgebra A} {n : ℕ} [NeZero n]
    {Y : A →ₗ[ℂ] ℤ → End ℂ M} {f : M →ₗ[ℂ] N}

def Late (n : ℕ) (V : VertexOperatorAlgebra A) (Y : A →ₗ[ℂ] ℤ → End ℂ M)
    (f : M →ₗ[ℂ] N) (a : ℕ) (u v : A) (x : M) : Prop :=
  ∃ K : ℤ, ∀ k ≥ K, (k+a)%n = 0 → ∀ l m, P n Y f u v x l k m = I n V Y f u v x l k m

variable {a : ℕ} {u v w : A} {x y : M}

omit [NeZero n] in
theorem late_cast (u v : A) (x : M) (l k m : ℤ) :
    P n Y f u v x l k m = I n V Y f u v x l k m ↔
    Native.forward n Y (Native.post Y f) u v x l k m =
      Native.iterate n V (Native.post Y f) u v x l k m := by
  have e : P n Y f u v x l k m = Native.forward n Y (Native.post Y f) u v x l k m := by
    apply VOA.FieldCombinatorics.finsum_nat_to_int
    · intro i hi
      rw [Native.ordered,cbz_apply_neg _ hi,mul_zero,zero_smul]
    intro i
    rw [Native.ordered,negOnePow_natCast,cbz_natCast,mul_comm (cbinom _ _)]
    rfl
  rw [e]
  simp only [I,J,one_pow,mul_one]
  rfl

theorem Late.one (h : Late n V Y f a u v x) :
    ∃ K : ℤ, (K+a)%n = 0 ∧ ∀ l m,
      Native.forward n Y (Native.post Y f) u v x l K m =
      Native.iterate n V (Native.post Y f) u v x l K m := by
  obtain ⟨b,p⟩ := h
  let d := max 0 (b+a)
  have ge : d ≤ d*(n:ℤ) := le_mul_of_one_le_right (by unfold d;omega) (by have := NeZero.pos n;omega)
  have ok : (d*(n:ℤ)-a+a)%n = 0 := by rw [sub_add_cancel,Int.mul_emod_left]
  exact ⟨_,ok,fun l m => (late_cast ..).mp (p _ (by unfold d at *;omega) ok l m)⟩

theorem late_of_one (cut : Column.Trunc Y)
    (h : ∃ K : ℤ, (K+a)%n = 0 ∧ ∀ l m,
      Native.forward n Y (Native.post Y f) u v x l K m =
      Native.iterate n V (Native.post Y f) u v x l K m) : Late n V Y f a u v x := by
  obtain ⟨K,hk,e⟩ := h
  have all : ∀ d : ℕ, ∀ l m,
      Native.forward n Y (Native.post Y f) u v x l (K+n*d) m =
      Native.iterate n V (Native.post Y f) u v x l (K+n*d) m := by
    intro d
    induction d with
    | zero => simpa using e
    | succ d ih =>
      intro l m
      have t := ih (l+1) m
      rw [Native.forward_step Y _ cut,Native.iterate_step,ih] at t
      rw [show K+n*(d.succ:ℤ) = K+n*d+n by push_cast;ring]
      exact (sub_left_inj.mp t)
  refine ⟨K,fun k le good l m => (late_cast ..).mpr ?_⟩
  have dvd := dvd_sub (Int.dvd_of_emod_eq_zero good) (Int.dvd_of_emod_eq_zero hk)
  rw [add_sub_add_right_eq_sub] at dvd
  obtain ⟨d,hd⟩ := dvd
  have pos : (0:ℤ) < n := by exact_mod_cast NeZero.pos n
  have md : 0 ≤ (n:ℤ)*d := by rw [← hd];omega
  have nd : 0 ≤ d := nonneg_of_mul_nonneg_right md pos
  rw [show k = K+n*(d.toNat:ℤ) by rw [Int.toNat_of_nonneg nd];omega]
  exact all _ _ _

theorem Late.add (cut : Column.Trunc Y) {u' v' b c : A} {z : M}
    (p : Late n V Y f a u v x) (q : Late n V Y f a u' v' y)
    (pair : ∀ r t, Y b r (Y c t z) = Y u r (Y v t x) + Y u' r (Y v' t y))
    (it : ∀ r t, Y (V.smul b r c) t z = Y (V.smul u r v) t x + Y (V.smul u' r v') t y) :
    Late n V Y f a b c z := by
  obtain ⟨d,h⟩ := p
  obtain ⟨e,g⟩ := q
  refine ⟨max d e,fun k hk ok l m => ?_⟩
  have cp (u v : A) (x : M) : Short (fun i : ℕ => f (Y u (l*n+k-i*n) (Y v (m+i*n) x))) := by
    obtain ⟨r,hr⟩ := cut v x
    exact ⟨(r-m).toNat,fun i hi => by simp only [hr (m+i*n) (by have := grid (n := n) i;omega),map_zero]⟩
  have ci (u v : A) (x : M) : Short (fun i : ℕ => f (Y (V.smul u (l+i) v) (k+m-i*n) x)) := by
    obtain ⟨r,hr⟩ := V.toPreVertexAlgebra.smul_eventually_zero u v
    exact ⟨(r-l).toNat,fun i hi => by simp only [hr (l+i) (by omega),map_zero,Pi.zero_apply,LinearMap.zero_apply]⟩
  have r := congrArg₂ (· + ·) (h k (by omega) ok l m) (g k (by omega) ok l m)
  unfold P I at *
  rw [← plus _ _ (cp u v x) (cp u' v' y),← plus _ _ (ci u v x) (ci u' v' y)] at r
  simp only [pair,it,map_add]
  exact r

#print axioms Late.one
#print axioms late_of_one
#print axioms Late.add
end MonsterRoute.Fractional.Residue
end
