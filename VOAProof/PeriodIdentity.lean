import ScaleRows

/-! The remaining analytic calculation for exchanging the two
periods can be stated entirely in scalar terms. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

open Offset

def inserted (pos : 0 < N) (j : ℕ) {x : ℝ} (hx : 0 < x) (m : ℕ) :=
  cusp m + evaluate 1 hx (coeffAt (0 : Fin 1) (phase_unit pos j) m)

/-- Test the coefficient identity on an arbitrary list of ordinary
mode values, written as a function with an upper cutoff. -/
def squareRead (D p : ℕ) (f : ℤ → ℂ) (m : ℤ) :=
  ∑ i ∈ Ico (-2:ℤ) (D:ℤ), sqBracketCoeffZ p m i * f i

def circleRead (D : ℕ) (f : ℤ → ℂ) (m : ℤ) (c : ℂ) :=
  ∑ i ∈ range (D+2), cbinom c i * f (m+i)

def doubleRead (D p : ℕ) (f : ℤ → ℂ) (r : Fin N) {x : ℝ} (hx : 0 < x) :=
  circleRead D f (-2) ((((p:ℤ)*N+r.val:ℤ):ℂ)/N) +
    ∑ m ∈ range (width D), evaluate N (dual_pos hx) (coefficient r m) * squareRead D p f m

def simpleRead (D p : ℕ) (f : ℤ → ℂ) (r : Fin N) (live : 0 < r.val) {x : ℝ} (hx : 0 < x) :=
  circleRead D f (-1) (((((p:ℤ)-1)*N+r.val:ℤ):ℂ)/N) +
    ∑ m ∈ range (width D), evaluate N (dual_pos hx) (simpleCoeff r live m) * squareRead D p f m

/-- No algebra, module, or trace occurs in this scalar assertion.
For a nonzero phase subtract the simple pole times the offset.
For the invariant phase a constant kernel has zero reading. -/
def PeriodIdentity (N : ℕ) : Prop :=
  ∀ (D p j : ℕ), 0 < p → p+1 ≤ D →
    ∀ r : Fin N, ((r.val:ℤ)+j)%N = 0 → ∀ (x : ℝ) (hx : 0 < x) (f : ℤ → ℂ),
    (∀ i, (D:ℤ) ≤ i → f i = 0) → (r.val = 0 → squareRead D p f 0 = 0) →
    squareRead D p f (-2) +
      (∑ m ∈ range (width D), pull x (inserted r.pos j hx) m * squareRead D p f m) =
      doubleRead D p f r hx -
        if live : 0 < r.val then ((r.val:ℂ)/N) * simpleRead D p f r live hx else 0

def modes (V : VertexOperatorAlgebra A) (F : A →ₗ[ℂ] ℂ) (u v : A) (i : ℤ) := F (V.smul u i v)

theorem read_square (F : A →ₗ[ℂ] ℂ) {p : ℕ} {q : ℤ} {u v}
    (hu : u ∈ V.grading p) (hv : v ∈ V.grading q) (le : (p:ℤ)+q+1 ≤ D)
    (m : ℤ) (hm : -2 ≤ m) :
    squareRead D p (modes V F u v) m = F (sqMode V m u v) := by
  rw [sqMode_of_mem_grading V hu,Int.toNat_natCast,
    vSqZ_eq_sum_Ico V hm _ _ (cut_at V hu hv (K := D) (by omega))]
  simp only [squareRead,modes,map_sum,map_smul,smul_eq_mul]

theorem read_circle (F : A →ₗ[ℂ] ℂ) (u v : A) (m : ℤ) (c : ℂ) :
    circleRead D (modes V F u v) m c = F (circle V u v m c (D+2)) := by
  simp only [circleRead,modes,circle,map_sum,map_smul,smul_eq_mul]

theorem pull_vanish (id : PeriodIdentity N) (s : Sample g N) (per : g^N = 1)
    (sr : StronglyRational V) (hol : Holomorphic V) {H : A →ₗ[ℂ] disk N}
    (w : wardAt g N (AlgHom.id ℂ (disk N)) H) (t : simpleAt g N H)
    {x : ℝ} (hx : 0 < x) (p : ℕ) (q : ℤ) (hp : 0 < p) (hq : 0 ≤ q)
    (le : (p:ℤ)+q+1 ≤ D) (u : A) (hu : u ∈ V.grading p) (v : A) (hv : v ∈ V.grading q)
    (j : ℕ) (ph : u ∈ g.twistedEigenspace N j) (pos : 0 < N) :
    ((evaluate N (dual_pos hx)).toLinearMap.comp H)
      (row V (width D) (pull x (inserted pos j hx)) u v) = 0 := by
  obtain ⟨r,hr⟩ := Offset.choose pos j
  let F := (evaluate N (dual_pos hx)).toLinearMap.comp H
  let f := modes V F u v
  have cut (i : ℤ) (hi : (D:ℤ) ≤ i) : f i = 0 := by
    rw [show f i = F (V.smul u i v) from rfl,cut_at V hu hv (K := D) (by omega) i hi,map_zero]
  have z (zero : r.val = 0) : squareRead D p f 0 = 0 := by
    rw [read_square F hu hv le _ (by decide)]
    have a := vanish_transfer s pos per sr hol w (invariant_zero s per hp hu hv ph r hr zero)
    change evaluate N (dual_pos hx) (H (sqMode V 0 u v)) = 0
    rw [a,map_zero]
  have m (i : ℕ) := read_square F hu hv le (i:ℤ) (by omega)
  have d : doubleRead D p f r hx = 0 := by
    have h := congrArg (evaluate N (dual_pos hx)) (w D p q hp hq le u hu v hv j ph r hr)
    simp only [map_add,map_sum,map_mul,map_zero,AlgHom.id_apply] at h
    simp only [doubleRead,f,read_circle,m]
    exact h
  have a (live : 0 < r.val) : simpleRead D p f r live hx = 0 := by
    have h := congrArg (evaluate N (dual_pos hx)) (t D p q hp hq le u hu v hv j ph r hr live)
    simp only [map_add,map_sum,map_mul,map_zero] at h
    simp only [simpleRead,f,read_circle,m]
    exact h
  have e := id D p j hp (by omega) r hr x hx f cut z
  rw [d] at e
  have right : (if live : 0 < r.val then ((r.val:ℂ)/N) * simpleRead D p f r live hx else 0) = 0 := by
    split
    · rw [a,mul_zero]
    · rfl
  rw [right,sub_zero] at e
  simp only [f,read_square F hu hv le (-2) le_rfl,m] at e
  rw [row_apply,map_add,map_sum]
  simp only [map_smul,smul_eq_mul]
  exact e

#print axioms pull_vanish
end MonsterRoute.Heat.Twining
end

/-! One scalar identity for the period lattice suffices for
every strongly rational holomorphic theory of a given order. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

theorem inserted_row {x : ℝ} (hx : 0 < x) (pos : 0 < N) (j : ℕ)
    {p : ℕ} {q : ℤ} (hp : 0 < p) {u v} (hu : u ∈ V.grading p) (hv : v ∈ V.grading q)
    (le : (p:ℤ)+q+1 ≤ D) :
    row V (width D) (inserted pos j hx) u v =
      Pres V p u v 0 + ∑ m ∈ range (width D),
        evaluate 1 hx (coeffAt (0 : Fin 1) (phase_unit pos j) m) • sqMode V m u v := by
  rw [← product_eq V hp hu hv D le,product_apply,row_apply]
  simp only [inserted,add_smul,Finset.sum_add_distrib,add_assoc]

theorem rotation_of_scalar (id : PeriodIdentity N) (s : Sample g N) (pos : 0 < N)
    (per : g^N = 1) (sr : StronglyRational V) (hol : Holomorphic V) : rotates g pos := by
  intro H w t x hx D P inv
  rintro _ ⟨p,q,u,v,j,hp,hq,le,hu,hv,ph,rfl⟩
  have a := gradeLE_mono V le (circle_filtered V hu hv (p:ℂ) (D+2))
  rw [integral_circle _ _ (by omega)] at a
  have b (m : ℕ) : sqMode V m u v ∈ gradeLE V D :=
    gradeLE_mono V (by omega) (sq_filtered V hu hv m (by omega))
  simp only [LinearMap.comp_apply,returns V P inv a,returns V P inv (b _)]
  let F := (evaluate N (dual_pos hx)).toLinearMap.comp H
  have h := pull_filtered F hx (inserted pos j hx) j
    (fun p q hp hq le u hu v hv ph => pull_vanish id s per sr hol w t hx p q hp hq le u hu v hv j ph pos)
    le hu hv ph
  rw [inserted_row hx pos j hp hu hv le] at h
  simp only [map_add,map_sum,map_smul,smul_eq_mul] at h
  exact h

#print axioms rotation_of_scalar
#check rotation_of_scalar
end MonsterRoute.Heat.Twining
end
