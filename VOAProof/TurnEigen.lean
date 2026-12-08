import ProductPaths
import WeightCoset

/-! The scalar of the double braiding fixes the entire shifted
index class, with the sign convention of twisted module modes. -/
noncomputable section
namespace MonsterRoute.Channels
open VOA Complex
set_option maxHeartbeats 1800000

def phase (p : ℂ) := exp (-(2*Real.pi*I)*p)

theorem phase_add (p q : ℂ) : phase (p+q) = phase p * phase q := by
  rw [phase,phase,phase,mul_add,exp_add]

theorem phase_eq (a p : ℂ) :
    phase a = phase p ↔ a ∈ Set.range (fun k : ℤ => p-k-1) := by
  rw [phase,phase,exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k,t⟩
    refine ⟨k-1,mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_⟩
    push_cast
    linear_combination t
  · rintro ⟨k,rfl⟩
    exact ⟨k+1,by push_cast;ring⟩

theorem turn_sq (n : ℂ) : turn n * turn n = phase n := by
  rw [turn,← exp_add,show -(Real.pi*I)*(n+1)+ -(Real.pi*I)*(n+1) =
    -(2*Real.pi*I)*n + -(2*Real.pi*I) by ring,exp_add,exp_neg,exp_two_pi_mul_I,inv_one,mul_one]
  rfl

variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {A B P : LWModule W} {Y Y' : Arrow A B P} {Z : Arrow B A P}

private theorem leading (h : Exchanged (A:=A) (B:=B) (P:=P) Y.val Z.val)
    (u : A.carrier) (v : B.carrier) (n : ℂ) (e : ∀ j : ℕ, 0 < j → Y.val (n+j) u v = 0) :
    Z.val n v u = turn n • Y.val n u v := by
  rw [h,finsum_eq_single _ (0:ℕ) (fun j ne => by rw [e j (Nat.pos_of_ne_zero ne),map_zero,smul_zero])]
  simp

theorem eigen_support (h : Exchanged (A:=A) (B:=B) (P:=P) Y.val Z.val)
    (g : Exchanged (A:=B) (B:=A) (P:=P) Z.val Y'.val) {c : ℂ}
    (e : ∀ n u v, Y'.val n u v = c • Y.val n u v)
    (n : ℂ) (ne : phase n ≠ c) (u : A.carrier) (v : B.carrier) : Y.val n u v = 0 := by
  obtain ⟨a,r⟩ := Y.property.truncation u v n
  obtain ⟨b,s⟩ := Z.property.truncation v u n
  have t (m : ℕ) (k : ℤ) (l : max a b - k ≤ (m:ℤ)) :
      Y.val (n+k) u v = 0 ∧ Z.val (n+k) v u = 0 := by
    induction m generalizing k with
    | zero => exact ⟨r k (by omega),s k (by omega)⟩
    | succ m ih =>
      have big (j : ℕ) (p : 0 < j) :
          Y.val (n+k+j) u v = 0 ∧ Z.val (n+k+j) v u = 0 := by
        rw [show n+k+j = n+((k+j:ℤ):ℂ) by push_cast;ring]
        exact ih _ (by omega)
      have x := leading h u v (n+k) (fun j p => (big j p).1)
      have y := leading g v u (n+k) (fun j p => (big j p).2)
      have eq : phase (n+k) = phase n := (phase_eq ..).mpr ⟨-k-1,by push_cast;ring⟩
      rw [e,x,smul_smul,turn_sq,eq] at y
      have z : Y.val (n+k) u v = 0 :=
        (smul_eq_zero.mp (show (phase n-c) • Y.val (n+k) u v = 0 by
          rw [sub_smul,y,sub_self])).resolve_left (sub_ne_zero.mpr ne)
      exact ⟨z,by rw [x,z,smul_zero]⟩
  simpa using (t (max a b).toNat 0 (by omega)).1

theorem weight_phase (h : Exchanged (A:=A) (B:=B) (P:=P) Y.val Z.val)
    (g : Exchanged (A:=B) (B:=A) (P:=P) Z.val Y'.val) {c : ℂ}
    (e : ∀ n u v, Y'.val n u v = c • Y.val n u v) (live : Y ≠ 0) :
    phase (A.h+B.h-P.h) = c := by
  by_contra no
  apply live
  apply Subtype.ext
  funext a
  refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
  change Y.val a u v = 0
  by_cases b : phase a = phase (A.h+B.h-P.h)
  · exact eigen_support h g e a (b.symm ▸ no) u v
  exact weight_coset Y.property a (mt (phase_eq ..).mpr b) u v

#print axioms eigen_support
#print axioms weight_phase
end MonsterRoute.Channels
