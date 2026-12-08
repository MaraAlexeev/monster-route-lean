import GridPlacement

/-! The neutral copy and the original moving copy in the charged
space. Each exhausts the highest vectors at its specified charge. -/
noncomputable section
namespace MonsterRoute.Oscillators
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Reflection
open PowerSectors PowerSectors.Desc
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {n : ℕ} [NeZero n] {e : ExtendsFixed g W}
    (T : ReturnGrid e n)

theorem neutral_at (sv : V.IsSimple) (hn : 1 < n) :
    ∃ P : (orbifold (Subgroup.zpowers g)).carrier →ₗ[ℂ] Room T, Function.Injective P ∧
      (∀ v, AtCharge T (0,0) v ↔ v ∈ LinearMap.range P) ∧
      ∀ (u : (orbifold (Subgroup.zpowers g)).carrier) k w, P ((fixedTheory g).smul u k w) = fixedMode T u k (P w) := by
  obtain ⟨L,inj,all,act⟩ := ordinary_at T sv hn (0,0) (res_zero (n := n)) T.baseIndex res_zero
  have one : Fractional.root n ^ T.baseIndex.val = 1 := pow_zero _
  rw [one] at inj all
  let P := L.comp (orbifold (Subgroup.zpowers g)).carrier.subtype
  have mem (x : (orbifold (Subgroup.zpowers g)).carrier) : x.val ∈ part g 1 := fixed.mpr (x.property g (Subgroup.mem_zpowers g))
  refine ⟨P,LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr ?_),fun v => ?_,fun u k w => act u k w.val⟩
  · intro x hx
    exact Subtype.ext (inj x.val (mem x) hx)
  rw [all]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,fixed_mem g (fixed.mp hx)⟩,rfl⟩
  rintro ⟨x,rfl⟩
  exact ⟨x.val,mem x,rfl⟩

theorem moving_at (sv : V.IsSimple) (hn : 1 < n) :
    ∃ L : A →ₗ[ℂ] Room T,
      (∀ x ∈ part g (Fractional.root n), L x = 0 → x = 0) ∧
      (∀ v, AtCharge T (0,1) v ↔ ∃ x ∈ part g (Fractional.root n), L x = v) ∧
      ∀ (u : (orbifold (Subgroup.zpowers g)).carrier) k x, L (V.smul u.val k x) = fixedMode T u k (L x) := by
  have h := ordinary_at T sv hn (0,1) (res_zero (n := n)) ⟨1,hn⟩ (res_one hn)
  rwa [show Fractional.root n ^ (⟨1,hn⟩ : Fin n).val = Fractional.root n from pow_one _] at h

def axisMode (c : Bool) := current (fiber T) n (factor n) c

def axisState (vac : Room T) (c : Bool) := axisMode T c (-1) vac

theorem axis_read {vac : Room T} (hv : AtCharge T (0,0) vac) (b c : Bool) (k : ℤ) (hk : 0 ≤ k) :
    axisMode T b k (axisState T vac c) =
      if b = c ∧ k = 1 then level n (factor n) b • vac else 0 := by
  have z : axisMode T b k vac = 0 := by
    unfold axisMode
    rw [hv b k hk]
    simp [charge]
  have h := heisenberg (fiber T) (n:ℂ) (factor n) b c k (-1) vac
  change axisMode T b k (axisState T vac c) - axisMode T c (-1) (axisMode T b k vac) = _ at h
  rw [z,map_zero,sub_zero] at h
  rw [h]
  by_cases e : k = 1
  · subst k
    simp
  rw [ite_eq_right (fun t => e (by have := t.2;omega)),ite_eq_right (fun t => e t.2)]

#print axioms neutral_at
#print axioms moving_at
#print axioms axis_read
end MonsterRoute.Oscillators
end
