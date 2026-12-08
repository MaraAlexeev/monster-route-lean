import ChargeLattice

/-! Associativity on the highest lines. In the Jacobi identity take
the last nonvanishing modes for the adjacent pairs and one mode above
the last for the outer pair. Each sum has exactly one possible term. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}

theorem top_associativity (x y z : A) (a b d : ℤ)
    (xy : ∀ i, a < i → V.smul x i y = 0)
    (yz : ∀ i, b < i → V.smul y i z = 0)
    (xz : ∀ i, d ≤ i → V.smul x i z = 0) :
    V.smul (V.smul x a y) (d+b) z = V.smul x (a+d) (V.smul y b z) := by
  have h := V.jacobi x y z a d b
  rw [finsum_eq_single _ (0 : ℤ) (fun i n => by
    rcases lt_or_gt_of_ne n with lo|hi
    · rw [cbz_apply_neg _ lo,mul_zero,zero_smul]
    · rw [yz _ (by omega),xz _ (by omega),V.smul_zero_right,V.smul_zero_right,
        smul_zero,sub_self,smul_zero]),
    finsum_eq_single _ (0 : ℤ) (fun i n => by
      rcases lt_or_gt_of_ne n with lo|hi
      · rw [cbz_apply_neg _ lo,zero_smul]
      · rw [xy _ (by omega),V.smul_zero_left,smul_zero])] at h
  rw [add_zero,add_zero,sub_zero,sub_zero,sub_zero,xz _ le_rfl,V.smul_zero_right,
    smul_zero,sub_zero,cbz_zero,cbz_zero,show negOnePow 0 = 1 by simp [negOnePow],
    one_mul,one_smul,one_smul] at h
  simpa only [add_zero] using h.symm

namespace Frame
variable (F : Frame V) (sr : StronglyRational V) (hol : Holomorphic V)
    (c : V.centralCharge = 24)


theorem gram_cast (p q : ↥(F.chargeGroup sr)) : (F.gram sr hol c p q : ℂ) = F.innerCharge p.val q.val :=
  (F.integral sr hol c p.property q.property).choose_spec.symm

def lastMode (p q : ↥(F.chargeGroup sr)) := -F.gram sr hol c p q - 1

theorem mode_eq (p q : ↥(F.chargeGroup sr)) {k : ℤ} (h : F.innerCharge p.val q.val = -(k:ℂ)-1) :
    k = F.lastMode sr hol c p q := by
  rw [← F.gram_cast sr hol c] at h
  apply Int.cast_injective (α := ℂ)
  unfold lastMode
  push_cast
  linear_combination h

structure Lines where
  v : ↥(F.chargeGroup sr) → A
  grade : ↥(F.chargeGroup sr) → ℤ
  mem : ∀ p, v p ∈ V.grading (grade p)
  nz : ∀ p, v p ≠ 0
  high : ∀ p, Highest V p.val (v p)

theorem lines_exist : Nonempty (F.Lines sr) := by
  have h (p : ↥(F.chargeGroup sr)) : ∃ n x, x ∈ V.grading n ∧ x ≠ 0 ∧ Highest V p.val x := p.property
  choose n x m z g using h
  exact ⟨⟨x,n,m,z,g⟩⟩

variable {F sr}
namespace Lines
variable (l : F.Lines sr)
local notation "k" => F.lastMode sr hol c

theorem top (p q : ↥(F.chargeGroup sr)) :
    (∃ a : ℂ, a ≠ 0 ∧ V.smul (l.v p) (k p q) (l.v q) = a • l.v (p+q)) ∧
    (∀ j, k p q < j → V.smul (l.v p) j (l.v q) = 0) := by
  obtain ⟨i,e,z,h,g⟩ := F.leading_index sr hol c (l.mem p) (l.mem q) (l.high p) (l.high q)
    (l.nz p) (l.nz q)
  obtain rfl := F.mode_eq sr hol c p q e
  exact ⟨(highest_line F sr hol c (l.mem (p+q)) (V.smul_mem_grading (l.mem p) (l.mem q) _)
    (l.high (p+q)) g (l.nz _) z).2,h⟩

def coeff (p q : ↥(F.chargeGroup sr)) := (l.top hol c p q).1.choose
theorem nonzero (p q : ↥(F.chargeGroup sr)) : l.coeff hol c p q ≠ 0 := (l.top hol c p q).1.choose_spec.1
theorem product (p q : ↥(F.chargeGroup sr)) :
    V.smul (l.v p) (k p q) (l.v q) = l.coeff hol c p q • l.v (p+q) :=
  (l.top hol c p q).1.choose_spec.2

theorem cocycle (p q r : ↥(F.chargeGroup sr)) :
    l.coeff hol c p q * l.coeff hol c (p+q) r =
    l.coeff hol c q r * l.coeff hol c p (q+r) := by
  have t := top_associativity _ _ _ _ _ (-F.gram sr hol c p r)
    (l.top hol c p q).2 (l.top hol c q r).2
    (fun i h => (l.top hol c p r).2 i (by unfold lastMode; omega))
  have a : -F.gram sr hol c p r + k q r = k (p+q) r := by
    simp only [lastMode,map_add,LinearMap.add_apply]; ring
  have b : k p q + -F.gram sr hol c p r = k p (q+r) := by
    simp only [lastMode,map_add]; ring
  rw [a,b,l.product hol c,l.product hol c,V.smul_smul_left,V.smul_smul_right,
    l.product hol c,l.product hol c,smul_smul,smul_smul,add_assoc] at t
  exact smul_left_injective ℂ (l.nz _) t

theorem exchange (p q : ↥(F.chargeGroup sr)) :
    l.coeff hol c q p =
      (if Even (F.gram sr hol c p q) then (1:ℂ) else -1) * l.coeff hol c p q := by
  obtain ⟨i,e,_,h⟩ := F.leading_sign sr hol c (l.mem p) (l.mem q) (l.high p) (l.high q)
    (l.nz p) (l.nz q)
  have u := F.mode_eq sr hol c p q e
  have v : i = k q p := u.trans (by
    unfold lastMode
    rw [show F.gram sr hol c q p = F.gram sr hol c p q from (F.lattice sr hol c).isSymm.eq q p])
  have a : -i-1 = F.gram sr hol c p q := by unfold lastMode at u; omega
  rw [a,v,l.product hol c,← v,u,l.product hol c,smul_smul,add_comm q p] at h
  exact smul_left_injective ℂ (l.nz _) h
end Lines
end Frame
#print axioms top_associativity
#print axioms Frame.Lines.cocycle
#print axioms Frame.Lines.exchange
end MonsterRoute.Canonical
