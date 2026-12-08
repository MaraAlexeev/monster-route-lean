import FinishJets
import ObserveJacobi

/-! Read a pair from the low end of the outer modes. If a functional
kills sufficiently negative modes uniformly, one order of the projected
Jacobi identity is zero. The remaining order moves the insertion
across the observer and takes a single residue in the original algebra. -/
noncomputable section
namespace MonsterRoute.Fractional.Residue
open VOA VOA.VertexOperatorAlgebra VOA.TwistedReduction Module Jet
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M N : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {V : VertexOperatorAlgebra A} {g : Aut V} {n : ℕ} [NeZero n]
    {Y : A →ₗ[ℂ] ℤ → End ℂ M} {f : M →ₗ[ℂ] N}


def P (n : ℕ) (Y : A →ₗ[ℂ] ℤ → End ℂ M) (f : M →ₗ[ℂ] N)
    (u v : A) (x : M) (l k m : ℤ) :=
  J l (-1) (fun i => f (Y u (l*n+k-i*n) (Y v (m+i*n) x)))

def I (n : ℕ) (V : VertexOperatorAlgebra A) (Y : A →ₗ[ℂ] ℤ → End ℂ M)
    (f : M →ₗ[ℂ] N) (u v : A) (x : M) (l k m : ℤ) :=
  J ((k:ℂ)/n) 1 (fun i => f (Y (V.smul u (l+i) v) (k+m-i*n) x))

def Allowed (g : Aut V) (n : ℕ) (u : A) (k : ℤ) :=
  ∃ a : ℕ, u ∈ g.twistedEigenspace n a ∧ (k+a)%n = 0

structure Reads (n : ℕ) (g : Aut V) (Y : A →ₗ[ℂ] ℤ → End ℂ M) (f : M →ₗ[ℂ] N) : Prop where
  cut : Column.Trunc Y
  low : ∀ u, ∃ b : ℤ, ∀ k < b, ∀ x, f (Y u k x) = 0
  jac : ∀ u v x l k m, Allowed g n u k →
    P n Y f u v x l k m - negOnePow l • P n Y f v u x l m k = I n V Y f u v x l k m

theorem translated (cut : Column.Trunc Y) (u v : A) (x : M) (l k m : ℤ) :
    Native.identity n V Y (Native.post Y f) u v x l k m ↔
    P n Y f u v x l k m - negOnePow l • P n Y f v u x l m k = I n V Y f u v x l k m := by
  have e (a b : A) (s t : ℤ) : P n Y f a b x l s t =
      Native.forward n Y (Native.post Y f) a b x l s t := by
    apply VOA.FieldCombinatorics.finsum_nat_to_int
    · intro i hi
      rw [Native.ordered,cbz_apply_neg _ hi,mul_zero,zero_smul]
    intro i
    rw [Native.ordered,negOnePow_natCast,cbz_natCast,mul_comm (cbinom _ _)]
    rfl
  rw [Native.identity,Native.left_eq Y _ cut,e,e]
  simp only [I,J,one_pow,mul_one]
  rfl

omit [NeZero n] in
theorem Allowed.shift {u k} (h : Allowed g n u k) (r : ℤ) : Allowed g n u (k+r*n) := by
  obtain ⟨a,ha,p⟩ := h
  exact ⟨a,ha,by rw [add_right_comm,Int.add_mul_emod_self_right,p]⟩

omit [NeZero n] in
theorem Allowed.product {u v k m} (h : Allowed g n u k) (t : Allowed g n v m) (l : ℤ) :
    Allowed g n (V.smul u l v) (k+m) := by
  obtain ⟨a,ha,p⟩ := h
  obtain ⟨b,hb,q⟩ := t
  refine ⟨a+b,?_,?_⟩
  · rw [← phase_eq,pow_add]
    rw [← phase_eq] at ha hb
    exact Products.multiply ha hb l
  · rw [Nat.cast_add,show k+m+((a:ℤ)+b) = k+a+(m+b) by ring,Int.add_emod,p,q]
    simp

omit [NeZero n] in
theorem slide (H : Reads n g Y f) {u k} (ok : Allowed g n u k)
    (w : A) (x : M) (a h : ℤ)
    (low : ∀ q ≤ a*n+k, ∀ y, f (Y u q y) = 0) :
    J a (-1) (fun i => f (Y w (h-i*n) (Y u (k+i*n) x))) =
      (-negOnePow a) • J ((k:ℂ)/n) 1
        (fun r => f (Y (V.smul u (a+r) w) (k+h-a*n-r*n) x)) := by
  have e := H.jac u w x a k (h-a*n) ok
  have z : P n Y f u w x a k (h-a*n) = 0 := by
    unfold P
    rw [show (fun i : ℕ => f (Y u (a*n+k-i*n) (Y w (h-a*n+i*n) x))) = fun _ => 0 from
      funext (fun i => low _ (sub_le_self _ (by positivity)) _),Jet.zero]
  rw [z,zero_sub,P,I,show a*(n:ℤ)+(h-a*n) = h by ring,← neg_smul,
    show k+(h-a*n) = k+h-a*n by ring] at e
  rw [← e,smul_smul,neg_mul_neg,show negOnePow a * negOnePow a = 1 from sgn_mul_self a,one_smul]

#print axioms translated
#print axioms slide
end MonsterRoute.Fractional.Residue
end
