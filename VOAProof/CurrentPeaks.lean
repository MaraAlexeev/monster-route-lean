import OscillatorModes

/-! The current modes truncate on every vector. The full equations for
nonnegative modes characterize exactly the placed coefficient space. -/
noncomputable section
namespace MonsterRoute.Oscillators
open Module DirectSum
set_option maxHeartbeats 1800000
variable (E : ℤ × ℤ → Type) [∀ d, AddCommGroup (E d)] [∀ d, Module ℂ (E d)]

theorem erase_finite {M : Type} [AddCommGroup M] [Module ℂ M] (f : Space M) :
    (Function.support (fun i => erase i f)).Finite := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g h k =>
    refine (h.union k).subset ?_
    intro i hi
    by_contra! no
    simp only [Set.mem_union,Function.mem_support,not_or,not_not] at no
    exact hi (by dsimp only;rw [map_add,no.1,no.2,add_zero])
  | single m x =>
    refine m.support.finite_toSet.subset ?_
    intro i hi
    exact Finsupp.mem_support_iff.mpr (fun z => hi (by dsimp only;rw [erase_word,z,Nat.cast_zero,zero_smul]))

theorem down_finite (v : Ambient E) : (Function.support (fun i => down E i v)).Finite := by
  induction v using DirectSum.induction_on with
  | zero => simp
  | add f g h k =>
    refine (h.union k).subset ?_
    intro i hi
    by_contra! no
    simp only [Set.mem_union,Function.mem_support,not_or,not_not] at no
    exact hi (by dsimp only;rw [map_add,no.1,no.2,add_zero])
  | of d x =>
    refine (erase_finite x).subset ?_
    intro i hi z
    change erase i x = 0 at z
    apply hi
    apply DFinsupp.ext
    intro t
    change erase i (component ℂ _ (fun j => Space (E j)) t (lof ℂ _ _ d x)) = 0
    by_cases e : d = t
    · subst t
      rw [component.lof_self,z]
    rw [component.of,dite_eq_right e,map_zero]

theorem current_cut (n m : ℂ) (v : Ambient E) :
    ∃ N : ℤ, ∀ c k, N ≤ k → current E n m c k v = 0 := by
  classical
  let S := (down_finite E v).toFinset
  refine ⟨(S.sup Prod.snd : ℕ)+2,fun c k h => ?_⟩
  match k with
  | .negSucc _ => omega
  | .ofNat 0 => rw [Int.ofNat_eq_natCast] at h;omega
  | .ofNat (j+1) =>
    have no : down E (c,j) v = 0 := by
      by_contra ne
      have mem : (c,j) ∈ S := (down_finite E v).mem_toFinset.mpr ne
      have le : j ≤ S.sup Prod.snd := Finset.le_sup (f := Prod.snd) mem
      rw [Int.ofNat_eq_natCast] at h
      omega
    rw [current,positive,LinearMap.smul_apply,no,smul_zero]

theorem current_peak {n m : ℂ} (nn : n ≠ 0) (nm : m ≠ 0) (d) (v : Ambient E) :
    (∀ c k, 0 ≤ k → current E n m c k v = (if k = 0 then charge m c d else 0) • v) ↔
      v ∈ LinearMap.range (put E d) := by
  rw [← peak_exact E nm]
  constructor
  · intro h
    refine ⟨fun c => h c 0 le_rfl,?_⟩
    rintro ⟨c,j⟩
    have q := h c (.ofNat (j+1)) (by rw [Int.ofNat_eq_natCast];omega)
    rw [current,positive,LinearMap.smul_apply,ite_eq_right (by rw [Int.ofNat_eq_natCast];omega),zero_smul] at q
    have nz : freq (c,j) ≠ 0 := by
      change (j:ℂ)+1 ≠ 0
      exact_mod_cast Nat.succ_ne_zero j
    have lev : level n m c ≠ 0 := by
      unfold level
      split
      · exact mul_ne_zero (mul_ne_zero two_ne_zero nn) nm
      exact mul_ne_zero two_ne_zero nn
    exact (smul_eq_zero.mp q).resolve_left (mul_ne_zero nz lev)
  intro h c k hk
  match k with
  | .negSucc _ => omega
  | .ofNat 0 => exact h.1 c
  | .ofNat (j+1) =>
    rw [current,positive,LinearMap.smul_apply,h.2,smul_zero,ite_eq_right (by rw [Int.ofNat_eq_natCast];omega),zero_smul]

#print axioms current_cut
#print axioms current_peak
end MonsterRoute.Oscillators
end
