import TailPhases
import TailSkew
import OddTorsion

/-! Relative translation torsion for every cyclic phase. An eigen-
functional with translation eigenvalue one would give exponent -1
on its phase and hence exponent -n on the vacuum, an impossibility. -/
noncomputable section
namespace MonsterRoute.CyclicFinite
open VOA VOA.VertexOperatorAlgebra Module Products Parity
set_option maxHeartbeats 1600000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {g : Aut V} {n : ℕ} {a : ℂ}
local notation "D" => V.toPreVertexAlgebra.T

theorem old_mode (pos : 0 < n) (per : g^n = 1) {u} (fix : g u = u) (x i) (lo : i ≤ -2) :
    V.smul u i x ∈ rel g := by
  refine by_part pos per one_ne_zero (one_pow n) (fun y => V.smul y i x ∈ rel g)
    ?_ (fun _ _ p q => by rw [V.smul_add_left];exact (rel g).add_mem p q) (fixed.mpr fix)
  intro p y m k
  induction x using by_grade V with
  | zero => rw [V.smul_zero_right];exact (rel g).zero_mem
  | add _ _ h j => rw [V.smul_add_right];exact (rel g).add_mem h j
  | hom q x hx => exact Submodule.subset_span ⟨_,_,p,q,i,m,hx,fixed.mp k,lo,rfl⟩

theorem vanish (simple : V.IsSimple) (pos : 0 < n) (per : g^n = 1)
    (nz : a ≠ 0) (ra : a^n = 1) {f : Dual ℂ A} (t : Test g f) {y} (hy : y ∈ part g a) :
    f y = 0 := by
  by_cases ne : y = 0
  · rw [ne,map_zero]
  let F := f.comp (avg g n a)
  have first : part g a ≤ space V {F} (-1) := by
    intro u hu
    refine ⟨-2,?_⟩
    rintro _ rfl m l x
    simp only [F,LinearMap.comp_apply,avg_input nz hu]
    exact cancel t u _ (fixed.mp (avg_mem per one_ne_zero (one_pow n) x)) m l
  have z := propagate simple pos per nz ra hy ne first n pos
  rw [ra] at z
  have w := impossible (mul_ne_zero (by exact_mod_cast pos.ne') (neg_ne_zero.mpr one_ne_zero))
    (z (fixed.mpr g.map_vacuum)) F rfl y
  simpa only [F,LinearMap.comp_apply,avg_self pos nz hy] using w

theorem coboundary (simple : V.IsSimple) (pos : 0 < n) (per : g^n = 1)
    (nz : a ≠ 0) (ra : a^n = 1) {v} (hv : v ∈ part g a) :
    ∃ w, v + w - D w ∈ rel g := by
  let S := rel g ⊔ LinearMap.range (D - LinearMap.id)
  have m : v ∈ S := by
    by_contra nv
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ (show S.mkQ v ≠ 0 by simpa using nv)
    let f := l.comp S.mkQ
    have kill (x) (hx : x ∈ S) : f x = 0 := by
      change l (S.mkQ x) = 0
      rw [show S.mkQ x = 0 from (by simpa using hx),map_zero]
    have h : Test g f := by
      constructor
      · intro x
        apply sub_eq_zero.mp
        rw [← map_sub]
        exact kill _ (Submodule.mem_sup_right ⟨x,rfl⟩)
      · exact fun _ b x i lo => kill _ (Submodule.mem_sup_left (old_mode pos per b x i lo))
    exact one_ne_zero (hl.symm.trans (vanish simple pos per nz ra h hv))
  obtain ⟨x,hx,_,⟨w,rfl⟩,rfl⟩ := Submodule.mem_sup.mp m
  exact ⟨w,by rw [LinearMap.sub_apply,LinearMap.id_apply,show x + (D w - w) + w - D w = x by abel]; exact hx⟩

theorem torsion (simple : V.IsSimple) (pos : 0 < n) (per : g^n = 1)
    (nz : a ≠ 0) (ra : a^n = 1) {v d} (grade : v ∈ V.grading d) (hv : v ∈ part g a) :
    ∃ k : ℕ, (D ^ k) v ∈ rel g := by
  obtain ⟨w,h⟩ := coboundary simple pos per nz ra hv
  obtain ⟨N,cut⟩ := Parity.bounded V w
  have step (j) : piHom V j v + piHom V j w - D (piHom V (j-1) w) ∈ rel g := by
    have t := project_rel h j
    rwa [map_sub,map_add,project_D] at t
  have below (k : ℕ) : ∀ j : ℤ, j < d → j ≤ -(N:ℤ)-1+k → piHom V j w ∈ rel g := by
    induction k with
    | zero =>
      intro j _ le
      rw [cut j (by omega)]
      exact (rel g).zero_mem
    | succ k ih =>
      intro j lt le
      have t := step j
      rw [piHom_of_mem_ne V (by omega) grade,zero_add] at t
      simpa only [sub_add_cancel] using (rel g).add_mem t (D_rel (ih (j-1) (by omega) (by omega)))
  have above (k : ℕ) : (D ^ k) v + piHom V (d+k) w ∈ rel g := by
    induction k with
    | zero =>
      have t := step d
      rw [piHom_of_mem V grade] at t
      have b := below (d+N+2).toNat (d-1) (by omega) (by omega)
      simpa using (rel g).add_mem t (D_rel b)
    | succ k ih =>
      have t := step (d+(k+1:ℕ))
      rw [piHom_of_mem_ne V (by omega) grade,zero_add,
        show d + ((k+1:ℕ):ℤ) - 1 = d+k by omega] at t
      rw [pow_succ',End.mul_apply]
      have u := D_rel ih
      rw [map_add] at u
      convert (rel g).add_mem u t using 1
      abel
  let k := (N-d+1).toNat
  exact ⟨k,by simpa only [cut (d+k) (by dsimp [k]; omega),add_zero] using above k⟩

#print axioms torsion
end MonsterRoute.CyclicFinite
