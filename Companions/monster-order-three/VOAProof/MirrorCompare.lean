import MirrorArrows

/-! The precise remaining comparisons on one factor. Each is an
equality between complete matrix elements of genuine intertwiners
at real arguments. The exchange scalar includes the branch choice
for the negative real argument of the iterate. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA Module Channels Crossing VOA.Huang.MatrixCoeff
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7000
set_option backward.isDefEq.respectTransparency false

def Compare (a b : ℂ) (F G D : ℂ → ℂ → ℂ) (σ : ℂ) : Prop :=
  (∀ z : ℝ, 1 < z → z < 3/2 →
    a * complete (fun n => F n (σ-n)) z = complete (fun n => D n (σ-n)) ((z:ℂ)-1)) ∧
  (∀ z : ℝ, 1/2 < z → z < 1 →
    b * complete (fun n => G (σ-n) n) z = complete (fun n => D n (σ-n)) ((z:ℂ)-1))

variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {P Q R S T M N : LWModule U}

def Offset (P Q R : LWModule U) (p : ℂ) := ∃ d : ℤ, p = P.h+Q.h-R.h+d

private theorem scale {I} (i : IsIntertwiningOperator P.isMod Q.isMod R.isMod I) (a : ℂ) :
    IsIntertwiningOperator P.isMod Q.isMod R.isMod (a • I) :=
  (intertwiningSpace P.isMod Q.isMod R.isMod).smul_mem a i

private theorem scaled {I : IntertwiningModes P.carrier T.carrier S.carrier}
    {J : IntertwiningModes Q.carrier R.carrier T.carrier}
    (a : ℂ) (f : S.carrier →ₗ[ℂ] ℂ) (u v x m n) :
    prodCoeff (a • I) J f u v x m n = a * prodCoeff I J f u v x m n := by
  simp [prodCoeff]

theorem from_comparison (c : C2Cofinite U)
    (i : P.IsIrreducibleLW) (j : Q.IsIrreducibleLW) (k : R.IsIrreducibleLW) (l : S.IsIrreducibleLW)
    {I J K L Y Z}
    (hI : IsIntertwiningOperator P.isMod T.isMod S.isMod I)
    (hJ : IsIntertwiningOperator Q.isMod R.isMod T.isMod J)
    (hK : IsIntertwiningOperator Q.isMod M.isMod S.isMod K)
    (hL : IsIntertwiningOperator P.isMod R.isMod M.isMod L)
    (hY : IsIntertwiningOperator N.isMod R.isMod S.isMod Y)
    (hZ : IsIntertwiningOperator P.isMod Q.isMod N.isMod Z)
    {p q r : ℂ} (op : Offset P T S p) (oq : Offset P R M q) (or' : Offset P Q N r)
    {u : P.carrier} {v : Q.carrier} {x : R.carrier} {α β γ : ℂ}
    (hu : u ∈ P.isMod.weight α) (hv : v ∈ Q.isMod.weight β) (hx : x ∈ R.isMod.weight γ)
    {f : S.carrier →ₗ[ℂ] ℂ} {σ a b : ℂ}
    (h : Compare a b (prodCoeff I J f u v x) (prodCoeff K L f v u x) (iterCoeff Y Z f u v x) σ) :
    Branch (transition p r) (transition q r)
      (fun m => a * Edge.series (prodCoeff I J f u v x) σ p m)
      (fun m => b * Edge.reverse (prodCoeff K L f v u x) σ q m)
      (Edge.series (iterCoeff Y Z f u v x) σ r) := by
  obtain ⟨d,dp⟩ := op
  obtain ⟨e,eq⟩ := oq
  obtain ⟨t,tr⟩ := or'
  refine ordinary_branch c i j k l (scale hI a) hJ (scale hK b) hL hY hZ hu hv hx f σ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun m => scaled (I := I) (J := J) a f u v x _ _,fun m n => ?_⟩
    have z := (aligned (scale hI a) p d dp (fun m => prodCoeff (a • I) J f u v x m (σ-m))
      (fun m zero => by rw [prodCoeff,zero,map_zero])).2
    exact z m n
  · refine ⟨fun m => scaled (I := K) (J := L) b f v u x _ _,fun m n => ?_⟩
    exact (aligned hL q e eq (fun m => prodCoeff (b • K) L f v u x (σ-m) m)
      (fun m zero => by rw [prodCoeff,zero,map_zero,map_zero])).2 m n
  · exact aligned hZ r t tr (fun n => iterCoeff Y Z f u v x n (σ-n)) (fun m zero => by rw [iterCoeff,zero,map_zero,LinearMap.zero_apply,map_zero])
  · intro z hz nz
    have v' := h.1 z hz nz
    simp only [complete,scaled,mul_assoc,tsum_mul_left]
    exact v'
  · intro z hz nz
    have v' := h.2 z hz nz
    simp only [complete,scaled,mul_assoc,tsum_mul_left]
    exact v'

#print axioms from_comparison
end MonsterRoute.Reflection.Single.Series
end
