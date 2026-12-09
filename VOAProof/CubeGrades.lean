import ModuleGrades
import ThreeLabels

/-! The mixed cube support is self-perpendicular. Its bottom weights
are nonnegative integers, and its total degree has finite fibres. -/
noncomputable section
namespace MonsterRoute.Three
open VOA MonsterRoute.Torsion
variable {p : ℕ} [hp : Fact p.Prime]

abbrev Triple (p : ℕ) := ZMod p × ZMod p × ZMod p
abbrev Grid3 (p : ℕ) := Plane p × Plane p × Plane p

def support3 : Triple p →+ Grid3 p where
  toFun x := ((x.1,x.2.1),(x.1,x.2.2),(-(x.2.1+x.2.2),x.1))
  map_zero' := by simp
  map_add' x y := by
    ext <;> simp [add_comm,add_left_comm,add_assoc]

def quadratic3 (x : Grid3 p) :=
  x.1.1*x.1.2 + x.2.1.1*x.2.1.2 + x.2.2.1*x.2.2.2

theorem null3 (x : Triple p) : quadratic3 (support3 x) = 0 := by
  change x.1*x.2.1 + x.1*x.2.2 + (-(x.2.1+x.2.2))*x.1 = 0
  ring

theorem perpendicular3 (y : Grid3 p) :
    (∀ x, quadratic3 (y + support3 x) = quadratic3 y) ↔ ∃ x, y = support3 x := by
  constructor
  · intro h
    have a := h (0,1,0)
    have b := h (0,0,1)
    have c := h (1,0,0)
    simp [quadratic3,support3] at a b c
    refine ⟨(y.1.1,y.1.2,y.2.1.2),?_⟩
    change y = ((y.1.1,y.1.2),(y.1.1,y.2.1.2),(-(y.1.2+y.2.1.2),y.1.1))
    ext <;> first | rfl | (linear_combination b - a) | (linear_combination c) | (linear_combination -a)
  · rintro ⟨z,rfl⟩ x
    rw [← map_add,null3,null3]

variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {L : Plane p → LWModule U}

def floor3 (L : Plane p → LWModule U) (y : Grid3 p) :=
  (L y.1).h + (L y.2.1).h + (L y.2.2).h

theorem integral3 (s : Spectrum L) (y : Grid3 p) (null : quadratic3 y = 0) :
    ∃ n : ℕ, floor3 L y = n := by
  have pos (x : Plane p) : 0 ≤ (L x).h.re := by
    by_contra! lt
    have e := (s.positive x.1 x.2 _ (L x).realized lt.le).2.2
    exact lt.ne (congrArg Complex.re e)
  obtain ⟨a,u⟩ := s.residue y.1.1 y.1.2 _ (L y.1).realized
  obtain ⟨b,v⟩ := s.residue y.2.1.1 y.2.1.2 _ (L y.2.1).realized
  obtain ⟨c,w⟩ := s.residue y.2.2.1 y.2.2.2 _ (L y.2.2).realized
  let r := (y.1.1*y.1.2).val + (y.2.1.1*y.2.1.2).val + (y.2.2.1*y.2.2.2).val
  have div : p ∣ r := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa [r,quadratic3] using null)
  obtain ⟨n,hn⟩ := div
  let k : ℤ := n+a+b+c
  have e : floor3 L y = k := by
    change (L (y.1.1,y.1.2)).h + (L (y.2.1.1,y.2.1.2)).h + (L (y.2.2.1,y.2.2.2)).h = _
    rw [u,v,w]
    have nz : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have h := congrArg (fun m : ℕ => (m:ℂ)) hn
    unfold r at h
    unfold k
    push_cast at h ⊢
    field_simp
    linear_combination h
  have nonneg : 0 ≤ (floor3 L y).re := by
    simp only [floor3,Complex.add_re]
    exact add_nonneg (add_nonneg (pos _) (pos _)) (pos _)
  rw [e,Complex.intCast_re] at nonneg
  have hk : 0 ≤ k := by exact_mod_cast nonneg
  exact ⟨k.toNat,e.trans (by exact_mod_cast (Int.toNat_of_nonneg hk).symm)⟩

abbrev Indices3 := (ℕ × ℕ) × ℕ

def total3 (d : ℕ) (i : Indices3) := d+i.1.1+i.1.2+i.2

theorem finite3 (d n : ℕ) : ((total3 d) ⁻¹' {n}).Finite := by
  refine (Set.finite_Iic ((n,n),n)).subset ?_
  intro i hi
  change d+i.1.1+i.1.2+i.2 = n at hi
  change (i.1.1 ≤ n ∧ i.1.2 ≤ n) ∧ i.2 ≤ n
  omega

#print axioms perpendicular3
#print axioms integral3
#print axioms finite3
end MonsterRoute.Three
