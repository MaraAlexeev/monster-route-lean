import MarkedAxis
import EnlargeTwist

/-! Reading an ordinary module in a known twist fixes its pairing
with the old generator. The known twist can have a smaller displayed
denominator. Separation is supplied by BranchDetection in main. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Phases.Axis
open VOA Products Fractional
universe v u
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D V : Type} [AddCommGroup D] [Module ℂ D] [AddCommGroup V] [Module ℂ V]
    {W : VertexOperatorAlgebra D} {H : VertexOperatorAlgebra V}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Balanced C] [Abelian C]
    {N : ℕ} [NeZero N] {A : Phases C (ZMod N)} {a : A.Onto} {R : Realization W C}
    {B : Axis A a R H} {g : Aut H} {X : C} {k : ℕ}

def Separates (g : Aut H) (N : ℕ) : Prop :=
  ∀ i j (t : Sample (g^i) N) (M : Type) (_a : AddCommGroup M)
    (_m : @Module ℂ M _ _a.toAddCommMonoid) (U : TwistedModule (g^j) N M)
    (L : t.carrier →ₗ[ℂ] M) (x : t.carrier), L x ≠ 0 →
    (∀ w, g w = w → ∀ l : ℤ, L (t.twist.YM w (l*N) x) = U.YM w (l*N) (L x)) →
    g^i=g^j

structure Known (B : Axis A a R H) (P : LWModule W) (g : Aut H) (k : ℕ) where
  n : ℕ
  pos : 0 < n
  divides : n ∣ N
  per : (g^k)^n=1
  sample : Sample (g^k) n
  put : P.carrier →ₗ[ℂ] sample.carrier
  live : ∃ x, put x ≠ 0
  act : ∀ u l x, put (P.isMod.act u l x) =
    sample.twist.YM (B.split.put 0 (B.base u)) (l*n) (put x)

variable (all : ∀ w, g w = w → ∃ u, B.split.put 0 (B.base u) = w)

include all in
omit [Abelian C] in
theorem identify {P : LWModule W} (sep : Separates g N) (r : B.Known P g k)
    {i : ℕ} {t : Sample (g^i) N} (q : B.Read P t) : g^i = g^k := by
  obtain ⟨d,e⟩ := r.divides
  have eq := e.trans (mul_comm ..)
  have pd : 0 < d := Nat.pos_of_ne_zero (fun z => (NeZero.ne N) (by rw [e,z,mul_zero]))
  let U := enlarge r.sample.twist r.pos pd eq r.per
  obtain ⟨p,h⟩ := q.put.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr q.inj)
  have back (x) : p (q.put x) = x := LinearMap.congr_fun h x
  obtain ⟨x,nx⟩ := r.live
  apply sep i k t _ _ _ U (r.put.comp p) (q.put x) (by rw [LinearMap.comp_apply,back];exact nx)
  intro w fix l
  obtain ⟨u,rfl⟩ := all w fix
  rw [← q.act,LinearMap.comp_apply,back,r.act,LinearMap.comp_apply,back]
  change _ = padded r.sample.twist d _ (l*N) _
  have cast : (N:ℤ) = d*(r.n:ℤ) := by exact_mod_cast eq
  rw [show l*(N:ℤ) = d*(l*r.n) by rw [cast];ring,padded_on _ pd]

variable {S : SimpleScalars C} (s : Scalars R) (same : s.value = S.value)
    (mark : B.Marked g) (c : C2Cofinite W) (one : Simple (𝟙_ C))

include all s same mark c one in
theorem known_pair (ord : orderOf g = N) (sep : Separates g N)
    (x : HasInverse X) (r : B.Known (R.model X x) g k) :
    S.Pair (A.obj 1) X ((Fractional.root N ^ k)⁻¹) := by
  have y := simple_inverse one x
  obtain ⟨p,t⟩ := S.exists_pair (A.invertible a 1) y
  have h : p⁻¹ ^ N = 1 := by rw [inv_pow,t.period a y,inv_one]
  obtain ⟨i,_,e⟩ := (Fractional.primitive (NeZero.pos N)).eq_pow_of_pow_eq_one h
  have m : S.Pair (A.obj 1) X ((Fractional.root N ^ i)⁻¹) := by rw [e,inv_inv];exact t
  obtain ⟨u,⟨q⟩⟩ := read_at mark s same c x m
  have eq := identify all sep r q
  have rem : i % N = k % N := by
    rw [← ord]
    exact (pow_eq_pow_iff_modEq.mp eq)
  have pr := Fractional.primitive (NeZero.pos N)
  have mod (j : ℕ) : Fractional.root N ^ (j%N) = Fractional.root N ^ j := by
    conv_rhs => rw [← Nat.mod_add_div j N,pow_add,pow_mul,pr.pow_eq_one,one_pow,mul_one]
  rw [← mod k,← rem,mod]
  exact m

#print axioms known_pair
end MonsterRoute.OppositeTensor.Phases.Axis
