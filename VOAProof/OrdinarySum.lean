import RowSum
import RowGround
import VOA.Moonshine.VnatAxiomsVir

/-! Realize a finite set of ordinary lowest-weight modules on their
direct sum, with the old fields acting diagonally. -/
noncomputable section
namespace MonsterRoute.RowSum
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {G : Type} [Fintype G] (M : G → LWModule W)

def diagonal : D →ₗ[ℂ] FormalDist (End ℂ (Space M)) where
  toFun u k := LinearMap.pi fun i => ((M i).isMod.YM u k).comp (get M i)
  map_add' u v := by
    funext k
    apply LinearMap.ext
    intro x
    funext i
    change (M i).isMod.YM (u+v) k (x i) = (M i).isMod.YM u k (x i) + (M i).isMod.YM v k (x i)
    rw [map_add];rfl
  map_smul' b u := by
    funext k
    apply LinearMap.ext
    intro x
    funext i
    change (M i).isMod.YM (b • u) k (x i) = b • (M i).isMod.YM u k (x i)
    rw [map_smul];rfl

theorem cut (u : D) (x : Space M) :
    ∃ K : ℤ, ∀ k : ℤ, K ≤ k → mode (diagonal M u) k x = 0 := by
  choose b h using fun i => (M i).isMod.truncation u (x i)
  obtain ⟨K,hK⟩ := (Set.finite_range b).bddAbove
  exact ⟨K,fun k le => funext fun i => h i k ((hK ⟨i,rfl⟩).trans le)⟩

private theorem bounded_support {X : Type} [Zero X] (f : ℤ → X) (a : ℤ)
    (neg : ∀ i, i < 0 → f i = 0) (hi : ∀ i, a ≤ i → f i = 0) : Function.HasFiniteSupport f :=
  (Set.finite_Icc 0 a).subset fun i n => Set.mem_Icc.mpr
    ⟨le_of_not_gt (fun h => n (neg i h)),le_of_not_gt (fun h => n (hi i h.le))⟩

def weak : WeakModule W (Space M) where
  YM := diagonal M
  vacuum_YM := by
    funext k
    apply LinearMap.ext
    intro x
    funext i
    change (M i).isMod.YM W.vacuum k (x i) = _
    rw [(M i).isMod.vacuum_YM]
    by_cases h : k=0 <;> simp [h]
  truncation := cut M
  jacobi := by
    intro u v x l m n
    obtain ⟨a,ha⟩ := cut M u x
    obtain ⟨b,hb⟩ := cut M v x
    obtain ⟨c,hc⟩ := W.toPreVertexAlgebra.smul_eventually_zero u v
    funext j
    refine (show (∀ y z : Space M, get M j y = get M j z → y j = z j) from fun _ _ h => h) _ _ ?_
    rw [map_finsum (get M j) (bounded_support _ (max (a-m) (b-n))
        (by intro i hi;rw [cbz_apply_neg _ hi,mul_zero,zero_smul])
        (by intro i hi;rw [ha _ (by omega),hb _ (by omega),map_zero,map_zero,smul_zero,sub_self,smul_zero])),
      map_finsum (get M j) (bounded_support _ (c-l)
        (by intro i hi;rw [cbz_apply_neg _ hi,zero_smul])
        (by intro i hi;simp [hc (l+i) (by omega)]))]
    simp only [map_smul,map_sub]
    exact (M j).isMod.jacobi u v (x j) l m n

theorem act_put (u : D) (k : ℤ) (i : G) (x : (M i).carrier) :
    (weak M).act u k (put M i x) = put M i ((M i).isMod.act u k x) := by
  funext j
  change (M j).isMod.act u k (put M i x j) = _
  by_cases h : j=i
  · subst j
    rw [same,same]
  rw [off M h,off M h,WeakModule.act_def,map_zero]

#print axioms weak
end MonsterRoute.RowSum
