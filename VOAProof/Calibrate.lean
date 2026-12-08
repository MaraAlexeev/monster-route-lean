import PullPair
import CellScalar
import AxisGrid

/-! Transpose a column projection into the inverse row and fix the
scalar ambiguity of its identification with the contragredient. -/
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

def transport (D : Identification s t) (G : ModuleForm R)
    (H : (X).toWeakModule.Hom (R).toWeakModule) : B →ₗ[ℂ] t.carrier :=
  D.iso.symm.toLinearMap.comp ((pull X R H).comp G.Φ)

theorem transported (D : Identification s t) (G : ModuleForm R)
    (H : (X).toWeakModule.Hom (R).toWeakModule) (y x) :
    pair X (D.iso (transport D G H y)) x = G.β y (H.toLinearMap x) := by
  change pair X (D.iso (D.iso.symm (pull X R H (G.Φ y)))) x = _
  rw [D.iso.apply_symm_apply,pull_pair,← G.dualPairing_Φ]
  rfl

theorem transport_act (D : Identification s t) (per : g^n = 1) (G : ModuleForm R)
    (H : (X).toWeakModule.Hom (R).toWeakModule)
    (u : (orbifold (Subgroup.zpowers g)).carrier) (k y) :
    transport D G H ((R).toWeakModule.act u k y) = (Y).toWeakModule.act u k (transport D G H y) := by
  have eq (w) : D.iso (transport D G H w) = pull X R H (G.Φ w) := D.iso.apply_symm_apply _
  have h (w) : D.iso ((Y).toWeakModule.act u k w) = mode (YMdual X u) k (D.iso w) :=
    (Identification.hom s t D per).map_act u k w
  have m : G.Φ ((R).toWeakModule.act u k y) = mode (YMdual R u) k (G.Φ y) := (toDual G).map_act u k y
  apply D.iso.injective
  rw [eq,h,eq,m,pull_act]

theorem transport_scalar (D : Identification s t) (per : g^n = 1) (G : ModuleForm R)
    (H : (X).toWeakModule.Hom (R).toWeakModule) (K : (Y).toWeakModule.Hom (R).toWeakModule)
    (rt : Row t a) :
    ∃ c : ℂ, ∀ y ∈ PowerSectors.piece t a ⟨0,pos⟩,
      transport D G H (K.toLinearMap y) = c • y := by
  let L := (transport D G H).comp K.toLinearMap
  refine cell_scalar rt per ⟨0,pos⟩ L ?_
  intro u fu l y _
  let v : (orbifold (Subgroup.zpowers g)).carrier := ⟨u,fixed_mem g fu⟩
  have h (w) : (Y).toWeakModule.act v l w = t.twist.YM u (l*n) w := by
    change mode (restrictedY t v) l w = _
    rw [restricted_mode]
  simp only [L,LinearMap.comp_apply,← h,K.map_act,transport_act D per]

def rescale (D : Identification s t) (c : ℂ) (nc : c ≠ 0) : Identification s t where
  iso := D.iso.trans (LinearEquiv.smulOfNeZero ℂ _ c nc)
  intertwine := by
    intro v k x
    change c • D.iso _ = field X s.twist v k (c • D.iso x)
    rw [D.intertwine,map_smul]

theorem calibrate (D : Identification s t) (per : g^n = 1) (G : ModuleForm R)
    (H : (X).toWeakModule.Hom (R).toWeakModule) (K : (Y).toWeakModule.Hom (R).toWeakModule)
    (rt : Row t a) (P : B →ₗ[ℂ] t.carrier)
    (im : ∀ w, P w ∈ PowerSectors.piece t a ⟨0,pos⟩)
    (back : ∀ w ∈ part z b⁻¹, K.toLinearMap (P w) = w)
    (hit : ∃ w ∈ part z b⁻¹, ∃ x, G.β w (H.toLinearMap x) ≠ 0) :
    ∃ E : Identification s t, ∀ w ∈ part z b⁻¹, ∀ x, pair X (E.iso (P w)) x = G.β w (H.toLinearMap x) := by
  obtain ⟨c,hc⟩ := transport_scalar D per G H K rt
  have eq (w) (hw : w ∈ part z b⁻¹) : transport D G H w = c • P w := by
    simpa only [back w hw] using hc _ (im w)
  have nc : c ≠ 0 := by
    obtain ⟨w,hw,x,ne⟩ := hit
    intro h
    apply ne
    rw [← transported D G H,eq w hw,h,zero_smul,map_zero,map_zero,LinearMap.zero_apply]
  refine ⟨rescale D c nc,fun w hw x => ?_⟩
  change pair X (c • D.iso (P w)) x = _
  rw [← transported D G H,eq w hw,map_smul D.iso]

#print axioms calibrate
end MonsterRoute.Opposite
end
