import CurrentRoots
import Frontier

/-! Follow a single component until its first return. The fixed currents
commute, so the return character cannot vanish on any root. -/
noncomputable section
namespace MonsterRoute.Periodic
open VOA VOA.CartanLattices Alcove
set_option maxHeartbeats 1000000
open VOA.LatGen VOA.AffineGeneral.LatticeLie VOA.Moonshine
set_option synthInstance.maxSize 4096

open Function

variable {g : Aut (start 3)} (A : RootAction g)

theorem RootAction.transport (n : ℕ) (i x hx) :
    ∃ (y : E) (hy : B y y = 2) (z : ℂˣ),
      (act g ^ n) (A.p (vec i x hx)) = (z:ℂ) • A.p (vec ((A.π^n) i) y hy) := by
  obtain ⟨y,hy,t⟩ := sends_pow A.sends n i x hx
  obtain ⟨z,hz⟩ := A.moves n (br i x hx)
  rw [t] at hz
  exact ⟨y,hy,z,hz⟩

theorem RootAction.separated (i a h) :
    Separated (act g) (minimalPeriod A.π i)
      (A.p (vec i a h)) (A.p (vec i (-a) (neg_root h))) := by
  let x := vec i a h
  obtain ⟨q,hq⟩ := detect _ (double_ne i a h)
  let read := q.comp ((LieAlgebra.ad ℂ Curr x).comp A.p.symm.toLieHom.toLinearMap)
  have eval (y z : Curr) : read ⁅A.p y,A.p z⁆ = q ⁅x,⁅y,z⁆⁆ := by
    rw [← A.p.map_lie]
    change q ⁅x,A.p.symm (A.p ⁅y,z⁆)⁆ = _
    rw [A.p.symm_apply_apply]
  refine ⟨read,by rw [eval]; exact hq,?_⟩
  intro m hm n hn ne
  obtain ⟨y,hy,c,hc⟩ := A.transport m i a h
  obtain ⟨z,hz,d,hd⟩ := A.transport n i (-a) (neg_root h)
  rw [hc,hd,smul_lie,lie_smul,map_smul,map_smul,eval]
  have inj (s t : ℕ) (hs : s < minimalPeriod A.π i) (ht : t < minimalPeriod A.π i)
      (e : (A.π ^ s) i = (A.π ^ t) i) : s = t := by
    simp only [Equiv.Perm.coe_pow] at e
    exact iterate_injOn_Iio_minimalPeriod hs ht e
  by_cases same : (A.π^m) i = (A.π^n) i
  · have mn := inj m n hm hn same
    have diff : i ≠ (A.π^m) i := by
      intro e
      have z := inj 0 m (by omega) hm e
      omega
    rw [← same,show x = vec i a h from rfl,leibniz_lie,different diff,different diff,
      zero_lie,lie_zero,add_zero,map_zero,smul_zero,smul_zero]
  · rw [different same,lie_zero,map_zero,smul_zero,smul_zero]

include A in
theorem RootAction.toral (pos : 0 < orderOf g) (i : Fin 3) : ToralCycle g := by
  let r := minimalPeriod A.π i
  have period : IsPeriodicPt A.π (orderOf g) i := by
    simpa only [IsPeriodicPt,IsFixedPt,Equiv.Perm.coe_pow] using A.period i
  have back : (A.π ^ r) i = i := by
    rw [Equiv.Perm.coe_pow]
    exact isPeriodicPt_minimalPeriod _ _
  have eigen (a h) : ∃ z : ℂˣ, currentAction (g^r) (A.p (vec i a h)) =
      (z:ℂ) • A.p (vec i a h) := by
    obtain ⟨z,hz⟩ := A.moves r (br i a h)
    rw [A.returns r i back] at hz
    exact ⟨z,(Subtype.ext (current_power g r _) :
      (act g ^ r) (A.p (vec i a h)) = currentAction (g^r) _).symm.trans hz⟩
  have lines : SimpleReturn i (currentAction (g^r)) A.p := by
    intro j
    obtain ⟨z,hz⟩ := eigen _ (data_simple j).1
    obtain ⟨w,hw⟩ := eigen _ (neg_root (data_simple j).1)
    exact ⟨z,w,hz,hw⟩
  obtain ⟨d,hd⟩ := return_character _ _ _ lines
  apply toral_of_return pos r (period.minimalPeriod_pos pos) period.minimalPeriod_dvd
    i A.p d _ (A.separated i)
  intro a h
  exact (Subtype.ext (current_power g r _) :
    (act g ^ r) _ = currentAction (g^r) _).trans (hd a h)

/-- Every finite-order first symmetry admitting a Leech extension has order at least 30. -/
theorem unrestricted_order (pos : 0 < orderOf g) (e : ExtendsFixed g leechVOA) :
    30 ≤ orderOf g := by
  obtain ⟨A⟩ := current_roots pos e
  exact leech_order pos e (A.toral pos 0)

#print axioms unrestricted_order
end MonsterRoute.Periodic
