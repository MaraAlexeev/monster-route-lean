import ShiftIdentity

/-! Undo the index change. Off the second charge's support coset,
every term vanishes. On that coset the polynomial identity supplies
the two sides with the correct fractional binomial. -/
noncomputable section
namespace MonsterRoute.Neighbour.Li
open VOA VOA.LatGen VOA.CartanLattices Module Canonical
local notation "V" => start 3

open VOA.Moonshine

def Lterm (j : ℕ) (u v x : FockSpace) (l k m d : ℤ) :=
  (negOnePow d * cbz l d) •
    (fields j u (l*30+k-d*30) (fields j v (m+d*30) x) -
     negOnePow l • fields j v (l*30+m-d*30) (fields j u (k+d*30) x))

def Rterm (j : ℕ) (u v x : FockSpace) (l k m : ℤ) (d : ℕ) :=
  cbinom ((k:ℂ)/30) d • fields j ((V).smul u (l+d) v) (k+m-d*30) x

def Equation (j : ℕ) (u v x : FockSpace) (l k m : ℤ) : Prop :=
  (∑ᶠ d, Lterm j u v x l k m d) = ∑ᶠ d, Rterm j u v x l k m d

theorem normalized (j : ℕ) {p : Index} {u} (hu : u ∈ bigradα triple p)
    (n : ℤ) (x) : fields j u (30*n-offset j p) x = A j p u n x := by
  rw [at_mode j hu,LinearMap.sum_apply]
  rfl

theorem outside (j : ℕ) {p : Index} {u} (hu : u ∈ bigradα triple p)
    (n : ℤ) (h : ¬ 30 ∣ n + offset j p) : fields j u n = 0 := by
  rw [on_block j hu]
  simp [block,h]

theorem product_offset (j : ℕ) (p q : Index) (t : ℤ) :
    offset j (productIndex p q t) = offset j p + offset j q := by
  simp [offset,productIndex,map_add,mul_add]

theorem aligned (j : ℕ) {p q : Index} {u v}
    (hu : u ∈ bigradα triple p) (hv : v ∈ bigradα triple q)
    (x : FockSpace) (l k m : ℤ) :
    Equation j u v x l (30*k-offset j p) (30*m-offset j q) := by
  refine Eq.trans ?_ ((identity hu hv x l k m j).trans ?_)
  · refine finsum_congr fun d => ?_
    rw [Lterm,show l*30+(30*k-offset j p)-d*30 = 30*(l+k-d)-offset j p by ring,
      show 30*m-offset j q+d*30 = 30*(m+d)-offset j q by ring,
      show l*30+(30*m-offset j q)-d*30 = 30*(l+m-d)-offset j q by ring,
      show 30*k-offset j p+d*30 = 30*(k+d)-offset j p by ring,
      normalized j hu,normalized j hv,normalized j hv,normalized j hu]
    rfl
  · refine finsum_congr fun d => ?_
    have t : (((30*k-offset j p : ℤ):ℂ)/30) = topIndex p k j := by
      unfold offset topIndex
      push_cast
      ring
    rw [Rterm,t,show 30*k-offset j p+(30*m-offset j q)-(d:ℤ)*30 =
      30*(k+m-d)-offset j (productIndex p q (l+d)) by rw [product_offset]; ring,
      normalized j (product_grade hu hv _)]
    rfl

theorem homogeneous (j : ℕ) {p q : Index} {u v}
    (hu : u ∈ bigradα triple p) (hv : v ∈ bigradα triple q)
    (x : FockSpace) (l k m : ℤ) (good : 30 ∣ k + offset j p) :
    Equation j u v x l k m := by
  by_cases h : 30 ∣ m + offset j q
  · obtain ⟨a,ha⟩ := good
    obtain ⟨b,hb⟩ := h
    rw [show k = 30*a-offset j p by omega,show m = 30*b-offset j q by omega]
    exact aligned j hu hv x l a b
  unfold Equation
  rw [finsum_eq_zero_of_forall_eq_zero (fun d => by
    rw [Lterm,outside j hv _ (by omega),outside j hv (l*30+m-d*30) (by omega),
      LinearMap.zero_apply,LinearMap.zero_apply,map_zero,smul_zero,sub_self,smul_zero])]
  symm
  exact finsum_eq_zero_of_forall_eq_zero fun d => by
    rw [Rterm,outside j (product_grade hu hv _) _ (by rw [product_offset]; omega),
      LinearMap.zero_apply,smul_zero]

#print axioms homogeneous
end MonsterRoute.Neighbour.Li
