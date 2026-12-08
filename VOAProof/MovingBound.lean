import TailGeneration
import OddBound

/-! High primitive phases lie in the relative relation space.
Descend under translation until reaching one finite grade, then
use a uniform translation-torsion exponent on that grade. -/
noncomputable section
namespace MonsterRoute.CyclicFinite
open VOA VOA.VertexOperatorAlgebra Module Products Parity
set_option maxHeartbeats 1500000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {g : Aut V} {n : ℕ} {a : ℂ}
local notation "D" => V.toPreVertexAlgebra.T

theorem project {x} (m : x ∈ rel g) (n : ℕ) (a : ℂ) : avg g n a x ∈ rel g := by
  have t (i : ℕ) : (g^i) x ∈ rel g := by
    induction i with
    | zero => simpa [Aut.one_apply] using m
    | succ i ih => rw [pow_succ',Aut.mul_apply];exact aut_rel ih
  rw [avg_val]
  exact (rel g).smul_mem _ ((rel g).sum_mem fun i _ => (rel g).smul_mem _ (t i))

theorem translate (g : Aut V) (n : ℕ) (a : ℂ) (x) : avg g n a (D x) = D (avg g n a x) := by
  simp only [avg_val,aut_D,map_smul,map_sum]

theorem uniform_phase (simple : V.IsSimple) (pos : 0 < n) (per : g^n = 1)
    (pr : IsPrimitiveRoot a n) (d : ℤ) :
    ∃ k : ℕ, ∀ v ∈ V.grading d, v ∈ part g a → (D ^ k) v ∈ rel g := by
  classical
  let K := V.grading d ⊓ part g a
  let := V.finrank d
  let : FiniteDimensional ℂ K := Submodule.finiteDimensional_of_le (show K ≤ V.grading d from inf_le_left)
  obtain ⟨s,hs⟩ := (Submodule.fg_iff_finiteDimensional K).mpr inferInstance
  have bound (v : s) : ∃ k : ℕ, (D ^ k) v.val ∈ rel g := by
    have m : v.val ∈ K := hs ▸ Submodule.subset_span v.property
    exact torsion simple pos per (pr.ne_zero pos.ne') pr.pow_eq_one m.1 m.2
  choose k hk using bound
  let L := Finset.univ.sup k
  refine ⟨L,fun v h t => ?_⟩
  have m : v ∈ K := ⟨h,t⟩
  rw [← hs] at m
  clear h t
  induction m using Submodule.span_induction with
  | mem v h =>
    let x : s := ⟨v,h⟩
    have le : k x ≤ L := Finset.le_sup (Finset.mem_univ _)
    rw [← Nat.sub_add_cancel le,pow_add,End.mul_apply]
    exact D_pow_rel (hk x) _
  | zero => simp
  | add _ _ _ _ p q => rw [map_add];exact (rel g).add_mem p q
  | smul c _ _ p => rw [map_smul];exact (rel g).smul_mem c p

theorem moving (simple : V.IsSimple) (finite : C2Cofinite V)
    (pos : 0 < n) (per : g^n = 1) (pr : IsPrimitiveRoot a n) :
    ∃ N : ℕ, ∀ d : ℤ, N ≤ d → ∀ v ∈ V.grading d, v ∈ part g a → v ∈ rel g := by
  obtain ⟨N,h⟩ := generated simple finite pos per pr
  obtain ⟨k,t⟩ := uniform_phase simple pos per pr N
  have z (j : ℕ) : ∀ v ∈ V.grading ((N:ℤ)+j), v ∈ part g a →
      (D^(k-j)) v ∈ rel g := by
    induction j with
    | zero => simpa using t
    | succ j ih =>
      intro v m p
      let d := (N:ℤ)+(j+1:ℕ)
      obtain ⟨x,mx,_,⟨y,rfl⟩,eq⟩ := Submodule.mem_sup.mp (h d (by omega) v m p)
      have e := congrArg (fun u => avg g n a (piHom V d u)) eq
      change avg g n a (piHom V d (x+D y)) = avg g n a (piHom V d v) at e
      rw [map_add,map_add,project_D,translate,piHom_of_mem V m,avg_self pos (pr.ne_zero pos.ne') p,
        show d-1 = (N:ℤ)+j by unfold d;omega] at e
      rw [← e,map_add]
      refine (rel g).add_mem (D_pow_rel (project (project_rel mx _) _ _) _) ?_
      let u := avg g n a (piHom V ((N:ℤ)+j) y)
      have b := ih u (avg_grade (piHom_mem V _ y) _ _ _) (avg_mem per (pr.ne_zero pos.ne') pr.pow_eq_one _)
      rw [← End.mul_apply,← pow_succ]
      have le : k-j ≤ (k-(j+1))+1 := by omega
      exact (by
        rw [← Nat.sub_add_cancel le,pow_add,End.mul_apply]
        exact D_pow_rel b _)
  refine ⟨N+k,fun d l v m p => ?_⟩
  have t := z (d-N).toNat v
  rw [show (N:ℤ)+(d-N).toNat = d by omega] at t
  simpa only [show k-(d-N).toNat = 0 by omega,pow_zero,End.one_apply] using t m p

#print axioms moving
end MonsterRoute.CyclicFinite
