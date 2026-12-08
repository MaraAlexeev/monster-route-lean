import ShiftCreation
import MomentumTranslation

/-! Collect a finite family of ordinary iterates at consecutive mode
numbers. This allows the correction coefficients to be carried through
the two halves of the iterate formula together. -/
noncomputable section
namespace MonsterRoute.Neighbour.Li
open VOA VOA.LatGen VOA.CartanLattices Module Canonical
local notation "V" => start 3

open VOA.VertexOperatorAlgebra

theorem swap_finite {I J M : Type} [AddCommGroup M] (s : Finset I) (f : I → J → M)
    (h : ∀ i ∈ s, (Function.support (f i)).Finite) :
    ∑ i ∈ s, ∑ᶠ k, f i k = ∑ᶠ k, ∑ i ∈ s, f i k := by
  classical
  let t := s.biUnion fun i => if hi : i ∈ s then (h i hi).toFinset else ∅
  have mem (i) (hi : i ∈ s) : Function.support (f i) ⊆ (t : Set J) := by
    intro k hk
    exact Finset.mem_biUnion.mpr ⟨i,hi,by simp [hi,hk]⟩
  rw [finsum_eq_sum_of_support_subset (s := t) _ (by
    intro k hk
    by_contra ne
    exact hk (Finset.sum_eq_zero fun i hi => by
      by_contra nz
      exact ne (mem i hi nz)))]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i hi => finsum_eq_sum_of_support_subset _ (mem i hi)

def row (a : triple.carrier) (l n : ℤ) (x : FockSpace)
    (D : ℤ → FockSpace → FockSpace) (k : ℤ) :=
  (negOnePow k * cbz l k) •
    (osc a (l-k) (D (n+k) x) - negOnePow l • D (l+n-k) (osc a k x))

def ordinary (u : FockSpace) (n : ℤ) (x : FockSpace) := (V).smul u n x

theorem iterate_row (a : triple.carrier) (l n : ℤ) (x u : FockSpace) :
    (V).smul (osc a l u) n x = ∑ᶠ k, row a l n x (ordinary u) k := by
  change (V).smul ((V).smul (hSt triple a) l u) n x = _
  rw [← BR_zero,← borcherds_base,BL_as_finsum]
  simp only [add_zero,zero_add]
  rfl

theorem row_finite (a : triple.carrier) (l n : ℤ) (x u : FockSpace) :
    (Function.support (row a l n x (ordinary u))).Finite := by
  obtain ⟨p,hp⟩ := (V).toPreVertexAlgebra.smul_eventually_zero (hSt triple a) x
  obtain ⟨q,hq⟩ := (V).toPreVertexAlgebra.smul_eventually_zero u x
  apply Set.Finite.subset (Set.finite_Icc (0:ℤ) (max p (q-n)))
  intro k hk
  rw [Function.mem_support] at hk
  rw [Set.mem_Icc]
  refine ⟨not_lt.mp fun h => hk ?_,not_lt.mp fun h => hk ?_⟩
  · rw [row,cbz_apply_neg _ h,mul_zero,zero_smul]
  · have e : osc a k x = 0 := hp k (by omega)
    rw [row,ordinary,hq _ (by omega),e,map_zero,ordinary,
      PreVertexAlgebra.smul_zero_right,smul_zero,sub_self,smul_zero]

def cut (j N : ℕ) (u : FockSpace) (n : ℤ) (x : FockSpace) :=
  ∑ d ∈ Finset.range N, (V).smul (coeff j d u) (n-d) x

theorem collect (j N : ℕ) (u : FockSpace) (a : triple.carrier) (l n : ℤ) (x) :
    (∑ d ∈ Finset.range N, (V).smul (osc a l (coeff j d u)) (n-d) x) =
      ∑ᶠ k, row a l n x (cut j N u) k := by
  simp_rw [iterate_row]
  rw [swap_finite _ _ (fun _ _ => row_finite _ _ _ _ _)]
  refine finsum_congr fun k => ?_
  simp only [row,ordinary,cut,map_sum,Finset.smul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [show n-d+k = n+k-d by ring,show l+(n-d)-k = l+n-k-d by ring]

theorem cut_creation (j N : ℕ) (u : FockSpace) (a : triple.carrier)
    (r : ℕ) (pos : 0 < r) (n : ℤ) (x) :
    cut j (r+N) (osc a (-(r:ℤ)) u) n x =
      (∑ᶠ k, row a (-(r:ℤ)) n x (cut j (r+N) u) k) +
      (factor j r * F diagonal a) • cut j N u (n-r) x := by
  unfold cut
  simp_rw [creation j a r pos,PreVertexAlgebra.smul_add_left]
  rw [Finset.sum_add_distrib,collect,Finset.sum_range_add]
  rw [Finset.sum_eq_zero (s := Finset.range r) (fun d hd => by
    rw [ite_eq_right (not_le.mpr (Finset.mem_range.mp hd)),PreVertexAlgebra.smul_zero_left]),
    zero_add,Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [ite_eq_left (by omega),Nat.add_sub_cancel_left,PreVertexAlgebra.smul_smul_left,
    show n-((r+d:ℕ):ℤ) = n-r-d by omega]

#print axioms cut_creation
end MonsterRoute.Neighbour.Li
