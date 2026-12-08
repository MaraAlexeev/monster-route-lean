import RootSums

/-! Express a multiset of angles as a virtual sum of complete cycles.
Testing against arbitrary functions records the multiplicity of every
root, including 1. Negative cycle coefficients are allowed. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine Fractional Products
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ}

def cycleSum (N d : ℕ) (f : ℕ → ℂ) := ∑ j ∈ allIndices N d, f j

def Represents (N : ℕ) (v : (ℕ → ℂ) → ℂ) (c : ℕ → ℤ) : Prop :=
  ∀ f, v f = ∑ d ∈ N.divisors, (c d : ℂ) * cycleSum N d f

def HasShape (N : ℕ) (v : (ℕ → ℂ) → ℂ) : Prop := ∃ c, Represents N v c

theorem zero_shape (N : ℕ) : HasShape N (fun _ => 0) :=
  ⟨fun _ => 0,fun _ => by simp⟩

theorem add_shape {u v} (a : HasShape N u) (b : HasShape N v) :
    HasShape N (fun f => u f + v f) := by
  obtain ⟨c,h⟩ := a
  obtain ⟨e,t⟩ := b
  exact ⟨fun d => c d + e d,fun f => by
    simp only [Int.cast_add,add_mul,Finset.sum_add_distrib,h f,t f]⟩

theorem sub_shape {u v} (a : HasShape N u) (b : HasShape N v) :
    HasShape N (fun f => u f - v f) := by
  obtain ⟨c,h⟩ := a
  obtain ⟨e,t⟩ := b
  exact ⟨fun d => c d - e d,fun f => by
    simp only [Int.cast_sub,sub_mul,Finset.sum_sub_distrib,h f,t f]⟩

theorem sum_shape (ds : List ℕ) (v : ℕ → (ℕ → ℂ) → ℂ)
    (h : ∀ d ∈ ds, HasShape N (v d)) :
    HasShape N (fun f => (ds.map (fun d => v d f)).sum) := by
  induction ds with
  | nil => simpa using zero_shape N
  | cons d ds ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_shape (h _ List.mem_cons_self) (ih fun _ t => h _ (List.mem_cons_of_mem _ t))

theorem primitive_shape (pn : 0 < N) (d : ℕ) (div : d ∣ N) :
    HasShape N (fun f => ((block N d).map f).sum) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have a : HasShape N (cycleSum N d) := by
      have m : d ∈ N.divisors := Nat.mem_divisors.mpr ⟨div,pn.ne'⟩
      exact ⟨fun j => if j = d then 1 else 0,fun f => by simp [apply_ite,ite_mul,m]⟩
    have b := sum_shape (N := N) (proper d) (fun j f => ((block N j).map f).sum) (by
      intro j hj
      simp [proper] at hj
      exact ih j hj.1 (hj.2.trans div))
    have eq : (fun f => ((block N d).map f).sum) =
        fun f => cycleSum N d f - ((proper d).map fun j => ((block N j).map f).sum).sum := by
      funext f
      rw [cycleSum,split_orders pn div,add_sub_cancel_right]
    rw [eq]
    exact sub_shape a b

theorem has_shape (pn : 0 < N) {r : Axis → ℕ} {ds : List ℕ}
    (eq : angles r = pieces N ds) (div : ∀ d ∈ ds, d ∣ N) :
    HasShape N (fun f => ∑ i, f (r i)) := by
  have e (f : ℕ → ℂ) : ∑ i, f (r i) = ((pieces N ds).map f).sum := by
    rw [← eq,angles,Multiset.map_map,Finset.sum_map_val]; rfl
  simp_rw [e]
  clear eq e
  induction ds with
  | nil => simpa [pieces] using zero_shape N
  | cons d ds ih =>
    have t : pieces N (d::ds) = (block N d : Multiset ℕ) + pieces N ds := by simp [pieces]
    simp only [t,Multiset.map_add,Multiset.sum_add,Multiset.map_coe,Multiset.sum_coe]
    exact add_shape (primitive_shape pn d (div d List.mem_cons_self))
      (ih fun a h => div a (List.mem_cons_of_mem _ h))

#print axioms has_shape
end MonsterRoute.Canonical.Quartic
