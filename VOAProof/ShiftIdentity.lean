import ShiftBounds
import ShiftInterpolationNodes
import VOA.Moonshine.HeisenbergTwistedModuleReduction

/-! Clear the fractional indices by following the charge of each state.
After this change of variables both sides of Jacobi are polynomials.
At displacement 30s they are the ordinary identity, conjugated by
translation through s times the Weyl vector. -/
noncomputable section
namespace MonsterRoute.Neighbour.Li
open VOA VOA.LatGen VOA.CartanLattices Module Canonical
local notation "V" => start 3

open VOA.Moonshine VOA.VertexOperatorAlgebra

def productIndex (p q : Index) (n : ℤ) : Index :=
  (p.1 + halfNorm triple p.2 + (q.1 + halfNorm triple q.2) - n - 1 -
    halfNorm triple (p.2+q.2),p.2+q.2)

theorem product_grade {p q : Index} {u v} (hu : u ∈ bigradα triple p)
    (hv : v ∈ bigradα triple q) (n : ℤ) :
    (V).smul u n v ∈ bigradα triple (productIndex p q n) := by
  apply Triplet.mem_bigradα_of_grading_of_charge
  · exact YfullGen_grading_mode triple (copies_even e8_even 3) (copies_pos e8_posDef 3)
      u (bigradα_le_gradingLatGen triple p.1 p.2 hu) v
      (bigradα_le_gradingLatGen triple q.1 q.2 hv) n
  · exact YfullGen_shiftsCharge triple (copies_even e8_even 3) (copies_pos e8_posDef 3)
      p.2 (bigradα_le_chargeSec triple p.1 p.2 hu) q.2 (-n-1) v
      (bigradα_le_chargeSec triple q.1 q.2 hv)

abbrev A (j : ℕ) (p : Index) := cut j (p.1.toNat+1)

def lhs (p q : Index) (u v x : FockSpace) (l k m : ℤ) (d : ℤ) (j : ℕ) :=
  (negOnePow d * cbz l d) •
    (A j p u (l+k-d) (A j q v (m+d) x) -
     negOnePow l • A j q v (l+m-d) (A j p u (k+d) x))

def topIndex (p : Index) (k : ℤ) (j : ℕ) : ℂ :=
  k - (j:ℂ) * F diagonal p.2 / 30

def rhs (p q : Index) (u v x : FockSpace) (l k m : ℤ) (d : ℕ) (j : ℕ) :=
  cbinom (topIndex p k j) d •
    A j (productIndex p q (l+d)) ((V).smul u (l+d) v) (k+m-d) x

theorem lhs_poly (p q : Index) (u v x : FockSpace) (l k m : ℤ) :
    Poly (fun j => ∑ᶠ d, lhs p q u v x l k m d j) := by
  obtain ⟨b,hb⟩ := cut_bound (p.1.toNat+1) u x
  obtain ⟨c,hc⟩ := cut_bound (q.1.toNat+1) v x
  refine poly_finsum (lhs p q u v x l k m) ?_ (Finset.Icc (0:ℤ) (max (b-k) (c-m))) ?_
  · intro d
    exact Poly.scale _ ((cut_poly _ _ _ (cut_poly _ _ _ (Poly.const x))).sub
      (Poly.scale _ (cut_poly _ _ _ (cut_poly _ _ _ (Poly.const x)))))
  · intro j d h
    rw [Function.mem_support] at h
    change lhs p q u v x l k m d j ≠ 0 at h
    unfold lhs A at h
    apply Finset.mem_Icc.mpr
    refine ⟨not_lt.mp fun neg => h ?_,not_lt.mp fun hi => h ?_⟩
    · rw [cbz_apply_neg _ neg,mul_zero,zero_smul]
    · rw [hb (k+d) (by omega),hc (m+d) (by omega),cut_zero,cut_zero,smul_zero,sub_self,smul_zero]

theorem rhs_poly (p q : Index) (u v x : FockSpace) (l k m : ℤ) :
    Poly (fun j => ∑ᶠ d, rhs p q u v x l k m d j) := by
  obtain ⟨b,hb⟩ := (V).toPreVertexAlgebra.smul_eventually_zero u v
  have h : Poly (topIndex p k) := by
    have e : topIndex p k = fun j : ℕ => (k:ℂ) - ((F diagonal p.2 : ℂ)/30) * j := by
      funext j
      unfold topIndex
      ring
    rw [e]
    exact (Poly.const _).sub (Poly.scale _ Poly.variable_poly)
  refine poly_finsum (rhs p q u v x l k m) ?_ (Finset.range (b-l).toNat) ?_
  · intro d
    exact Poly.smul (h.binom d) (cut_poly _ _ _ (Poly.const x))
  · intro j d ne
    apply Finset.mem_range.mpr
    by_contra bad
    apply ne
    unfold rhs A
    simp only [hb (l+d) (by omega),zero_cut,smul_zero]


private theorem T_sum {I : Type} (s : ℕ) (f : I → FockSpace) :
    T s (∑ᶠ i, f i) = ∑ᶠ i, T s (f i) :=
  (T s).toAddEquiv.map_finsum f

private theorem at_node (s : ℕ) {p : Index} {u} (hu : u ∈ bigradα triple p) (n x) :
    T s (A (30*s) p u n x) = (V).smul u (n-s*F diagonal p.2) (T s x) := by
  rw [A,integral_nodes s hu,pull,LinearEquiv.apply_symm_apply]

theorem node_identity (s : ℕ) {p q : Index} {u v}
    (hu : u ∈ bigradα triple p) (hv : v ∈ bigradα triple q)
    (x : FockSpace) (l k m : ℤ) :
    (∑ᶠ d, lhs p q u v x l k m d (30*s)) = ∑ᶠ d, rhs p q u v x l k m d (30*s) := by
  apply (T s).injective
  rw [T_sum,T_sum]
  have h := (V).borcherds u v (T s x) l (k-s*F diagonal p.2) (m-s*F diagonal q.2)
  rw [BL_as_finsum,BR] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply finsum_congr
    intro d
    rw [lhs,map_smul,map_sub,map_smul,at_node s hu,at_node s hv,at_node s hv,at_node s hu]
    ring_nf
  · symm
    apply finsum_nat_to_int
    · intro d neg
      rw [cbz_apply_neg _ neg,zero_smul]
    · intro d
      have top : topIndex p k (30*s) = ((k-s*F diagonal p.2:ℤ):ℂ) := by
        unfold topIndex
        push_cast
        ring
      rw [rhs,map_smul,at_node s (product_grade hu hv _),TwistedReduction.cbz_natCast,top]
      simp only [productIndex,map_add]
      ring_nf

theorem identity {p q : Index} {u v}
    (hu : u ∈ bigradα triple p) (hv : v ∈ bigradα triple q)
    (x : FockSpace) (l k m : ℤ) (j : ℕ) :
    (∑ᶠ d, lhs p q u v x l k m d j) = ∑ᶠ d, rhs p q u v x l k m d j :=
  Poly.interpolate (lhs_poly p q u v x l k m) (rhs_poly p q u v x l k m)
    (fun s => node_identity s hu hv x l k m) j

#print axioms node_identity
#print axioms identity
end MonsterRoute.Neighbour.Li
