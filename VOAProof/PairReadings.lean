import AxisGrid
import QuasiWard
import PhaseInduction
import JetDerivative

/-! The two readings of a pair of fields. The integer p records the
sum of the two mode numbers. Each reading makes sense before we
know whether they agree. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}


open VOA.LogTensor VOA.LogSkew VOA.Huang.LiRegular VOA.TwistedReduction
variable {e : ExtendsFixed g W} {pos : 0 < n}
variable (Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g))
    (O : IntertwiningOperator (along e) (fixedSource g) (fixedRow s pos))
    (R : B →ₗ[ℂ] A)
open Fractional.Jet (J Short)

theorem neutral_pull (pos : 0 < n) (pz : z^n = 1)
    (e : ExtendsFixed g W) (fx : ∀ u, z u = u ↔ u ∈ LinearMap.range e.f) :
    ∃ R : B →ₗ[ℂ] A, (∀ v, R (e.f v) = v.val) ∧
      ∀ m x, R (W.L m x) = V.L m (R x) := by
  obtain ⟨J,left⟩ := pull_exists e
  refine ⟨J.comp (avg z n 1),fun v => ?_,fun m x => ?_⟩
  · rw [LinearMap.comp_apply,avg_self pos one_ne_zero (fixed.mpr ((fx _).mpr ⟨v,rfl⟩)),left]
  obtain ⟨u,h⟩ := (fx _).mp (fixed.mp (avg_mem pz one_ne_zero (one_pow n) x))
  rw [LinearMap.comp_apply,LinearMap.comp_apply,avg_virasoro,← h,
    ← e.hom.map_L e.conformal,left,left]
  exact (sourceInclusion g).hom.map_L (sourceInclusion g).conformal m u

def orderedAt (F : InvariantForm V) (y w : B) (u v : A) (l p : ℤ) (k : ℂ) (j : ℕ) :=
  F.form (Z.val (k+l-j) y (O.val (p-k+j) w u)) v

def fusedAt (F : InvariantForm V) (y w : B) (u v : A) (l p : ℤ) (j : ℕ) :=
  F.form (V.smul (R (W.smul y (l+j) w)) (p-j) u) v

def orderedRead (F : InvariantForm V) (y w : B) (u v : A) (l p : ℤ) (k : ℂ) :=
  J l (-1) (orderedAt Z O F y w u v l p k)

def fusedRead (F : InvariantForm V) (y w : B) (u v : A) (l p : ℤ) (k : ℂ) :=
  J k 1 (fusedAt (W := W) R F y w u v l p)

theorem short_ordered (y w : B) (u v : A) (l p : ℤ) (k : ℂ) :
    Short (orderedAt Z O F y w u v l p k) := by
  obtain ⟨N,top⟩ := O.property.truncation w u (p-k)
  refine ⟨N.toNat,fun j hj => ?_⟩
  have h : O.val (p-k+j) w u = 0 := by
    have t := top j (by omega)
    rw [Int.cast_natCast] at t
    exact t
  rw [orderedAt,h,map_zero,map_zero,LinearMap.zero_apply]

theorem short_fused (y w : B) (u v : A) (l p : ℤ) :
    Short (fusedAt (W := W) R F y w u v l p) := by
  obtain ⟨N,top⟩ := W.toPreVertexAlgebra.smul_eventually_zero y w
  refine ⟨(N-l).toNat,fun j hj => ?_⟩
  rw [fusedAt,top _ (by omega),map_zero,PreVertexAlgebra.smul_zero_left,map_zero,LinearMap.zero_apply]

theorem io_translate {M : Type} [AddCommGroup M] [Module ℂ M]
    {N : Type} [AddCommGroup N] [Module ℂ N]
    {X : OrdVModule (orbifoldVOA (Subgroup.zpowers g)) M}
    {Y : OrdVModule (orbifoldVOA (Subgroup.zpowers g)) N}
    (I : IntertwiningOperator (along e) X Y) (q : ℂ) (y : B) (u : M) :
    I.val q (W.L (-1) y) u = -q • I.val (q-1) y u := by
  have h : W.L (-1) y = (along e).Lm1 y := by
    change _ = W.smul (e.f (orbifoldVOA (Subgroup.zpowers g)).conformalVector) 0 y
    rw [e.conformal]
    rfl
  rw [h,I.property.L_neg_one,LinearMap.smul_apply]

#print axioms neutral_pull
#print axioms io_translate
end MonsterRoute.PowerSectors.Desc
end
