import Calibrate

/-! For a realized pair of opposite rows the projection never dies
under transport. The calibrated pairing agrees on all states of the
destination, by averaging onto the relevant phase. -/
noncomputable section
namespace MonsterRoute.Opposite
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
open PowerSectors PowerSectors.Desc VOA.LogTensor
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {V : VertexOperatorAlgebra A} {g : Aut V} {n i j : ℕ} [NeZero n]
    {s : Sample (g^i) n} {r : End ℂ s.carrier}
local notation "pos" => (NeZero.pos n)
variable {B : Type} [AddCommGroup B] [Module ℂ B] {W : VertexOperatorAlgebra B}
    {t : Sample (g^j) n} {a : End ℂ t.carrier}
    {z : Aut W} {b : ℂ} {e : ExtendsFixed g W}
    {F : InvariantForm V} {Q : InvariantForm W}
local notation "X" => (fixedRow s pos)
local notation "Y" => (fixedRow t pos)
local notation "U" => (orbifoldVOA (Subgroup.zpowers g))
local notation "R" => (along e)

variable {P : B →ₗ[ℂ] s.carrier} {T : B →ₗ[ℂ] t.carrier}
    {per : g^n = 1}
    {data : ThreePoints F Q s r P z b}
    {other : ThreePoints F Q t a T z b⁻¹}
    {Z : IntertwiningOperator (along e) (fixedRow s (NeZero.pos n)) (fixedSource g)}
    {O : IntertwiningOperator (along e) (fixedRow t (NeZero.pos n)) (fixedSource g)}
    (law : RowProducts e z b F Q s r P (NeZero.pos n) per data Z)
    (invLaw : RowProducts e z b⁻¹ F Q t a T (NeZero.pos n) per other O)
    (H : ((fixedRow s (NeZero.pos n))).toWeakModule.Hom ((along e)).toWeakModule)
    (eq : ∀ x, H.toLinearMap x ∈ part z b ∧ P (H.toLinearMap x) = projects r n 1 x)

include law eq in
theorem column_hit (iq : Q.IsFullyInvariant) (rq : Q.leftRadical = ⊥)
    (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1) :
    ∃ w ∈ part z b⁻¹, ∃ x, Q.form w (H.toLinearMap x) ≠ 0 := by
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (law.row.live ⟨0,pos⟩)
  have rx : r x = (1:ℂ) • x := by simpa using End.mem_eigenspace_iff.mp hx
  obtain ⟨w,y,hy,ey,ny,_⟩ := short_twisted pos per law.row one_ne_zero (one_pow n) rx nx
  have live : H.toLinearMap y ≠ 0 := by
    intro no
    have h := (eq y).2
    rw [no,map_zero,keeps pos one_ne_zero ey] at h
    exact ny h.symm
  obtain ⟨f,_,one⟩ := detects R (hom_grade X R H (w := w) (x := y) hy) live
  let G := alongForm e iq rq
  obtain ⟨v,hv⟩ := G.contraEquiv.toLinearEquiv.surjective f
  refine ⟨avg z n b⁻¹ v,avg_mem pz (inv_ne_zero nb) (by rw [inv_pow,rb,inv_one]) v,y,?_⟩
  rw [avg_pair iq pos (eq y).1]
  change G.β v (H.toLinearMap y) ≠ 0
  rw [← G.dualPairing_Φ,show G.Φ v = f from hv,pair_value,one]
  exact one_ne_zero

include law invLaw eq in
theorem aligned (sv : Good (pack V)) (inverse : g^j = (g^i)⁻¹)
    (iq : Q.IsFullyInvariant) (rq : Q.leftRadical = ⊥)
    (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    (fx : ∀ u, z u = u ↔ u ∈ LinearMap.range e.f) :
    ∃ D : Identification s t, ∀ w x, pair X (D.iso (T w)) x = Q.form w (H.toLinearMap x) := by
  have ni := inv_ne_zero nb
  have ri : (b⁻¹)^n = 1 := by rw [inv_pow,rb,inv_one]
  obtain ⟨K,axis⟩ := invLaw.axes pz ni ri fx
  obtain ⟨D⟩ := identify s t sv per inverse
  obtain ⟨E,h⟩ := calibrate D per (alongForm e iq rq) H K invLaw.row T
    (fun w => invLaw.image ▸ (show T w ∈ LinearMap.range T from ⟨w,rfl⟩)) axis.back
    (column_hit law H eq iq rq pz nb rb)
  refine ⟨E,fun w x => ?_⟩
  have a : pair X (E.iso (T (avg z n b⁻¹ w))) x = Q.form (avg z n b⁻¹ w) (H.toLinearMap x) :=
    h _ (avg_mem pz ni ri w) x
  rwa [invLaw.project_avg ni,avg_pair iq pos (eq x).1] at a

def takeHom (law : RowProducts e z b F Q s r P pos per data Z) :
    (R).toWeakModule.Hom (X).toWeakModule where
  toLinearMap := P
  map_act := by
    intro u k x
    change P (W.smul (e.f u) k x) = mode (restrictedY s u) k (P x)
    rw [restricted_mode,law.act,mul_comm (n:ℤ)]

#print axioms aligned
end MonsterRoute.Opposite
end
