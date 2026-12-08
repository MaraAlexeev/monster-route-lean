import OrbitModule
import LambertRotation

/-! Ordinary induction for arbitrary simple modules in the centralizer
of a known axis. The fields on different summands can have unrelated
lowest weights. Only integral support and real associativity are used. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Phases.Axis
open VOA VOA.VertexOperatorAlgebra Channels Module
universe v u
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D V : Type} [AddCommGroup D] [Module ℂ D] [AddCommGroup V] [Module ℂ V]
    {W : VertexOperatorAlgebra D} {H : VertexOperatorAlgebra V}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Balanced C]
    {G : Type} [AddCommGroup G] [Fintype G]
    {A : Phases C G} {a : A.Onto} {R : Realization W C}
    (B : Axis A a R H) (M : G → LWModule W)

structure CentralFields where
  simple : ∀ i, (M i).IsIrreducibleLW
  op : ∀ i j k, i+j=k → Channels.Arrow (A.row a R i) (M j) (M k)
  on_int : ∀ i j k p (l : ℤ), Channels.Arrow.On (op i j k p) l
  unit : ∀ i u (k : ℤ) x, (op 0 i i (zero_add _)).val k (B.base u) x = (M i).isMod.act u k x
  assoc : ∀ i j k d e f p q r t,
    Channels.Arrow.Associates (A.field a R i j d p) (op d k f r) (op j k e q) (op i e f t)

namespace CentralFields
variable {B M} (F : B.CentralFields M)

def modes := B.split.modes F.op 1

theorem single (u : D) (k : ℤ) (i : G) (x : (M i).carrier) :
    F.modes (B.split.put 0 (B.base u)) k (RowSum.put M i x) =
      RowSum.put M i ((M i).isMod.act u k x) := by
  rw [modes,B.split.single _ _ 0 i i (zero_add _),Nat.cast_one,div_one,F.unit]

theorem ordinary (u : D) (k : ℤ) (x : RowSum.Space M) (i : G) :
    F.modes (B.split.put 0 (B.base u)) k x i = (M i).isMod.act u k (x i) := by
  nth_rw 1 [← RowSum.total _ x]
  rw [map_sum,Finset.sum_apply,Finset.sum_eq_single i]
  · rw [F.single,RowSum.same]
  · intro j _ ne
    rw [F.single,RowSum.off _ ne.symm]
  · simp

theorem jacobi (c : C2Cofinite W) (u v : V) (x : RowSum.Space M) (l m n : ℤ) :
    Identity H F.modes 1 u v x l m n := by
  apply B.split.assemble H F.op 1 (by decide)
  intro i _ j k
  have r : i+j+k = i+(j+k) := add_assoc ..
  have w : j+(i+k) = i+(j+k) := add_left_comm ..
  apply B.split.on_pieces H (A.field a R) F.op 1 (by decide) B.mul
    i j k (i+j) (j+k) (i+(j+k)) (i+k) rfl rfl r rfl rfl w
  simp only [Nat.cast_one,div_one]
  have s := add_comm j i
  exact Channels.Arrow.jacobi c (R.simple _ (A.invertible a i)) (R.simple _ (A.invertible a j))
    (F.simple k) (F.simple _) (F.assoc i j k _ _ _ rfl rfl r rfl)
    (F.assoc j i k _ _ _ s rfl r w) (A.exchange a R i j _ rfl s).skew
    (F.on_int _ _ _ _ m) (F.on_int _ _ _ _ n)
    (by simpa using A.on_int a R i j _ rfl 0) (by simpa using A.on_int a R j i _ s 0) _ _ _ l

def field : V →ₗ[ℂ] FormalDist (End ℂ (RowSum.Space M)) where
  toFun u k := F.modes u (-k-1)
  map_add' u v := by funext k;rw [map_add];rfl
  map_smul' c u := by funext k;rw [map_smul];rfl

theorem read (u : V) (k : ℤ) : mode (F.field u) k = F.modes u k := by
  change F.modes u (-(-k-1)-1) = _
  rw [show -(-k-1)-1=k by omega]

def weak (c : C2Cofinite W) : WeakModule H (RowSum.Space M) where
  YM := F.field
  vacuum_YM := by
    funext t
    have h : mode (F.field H.vacuum) (-t-1) = mode (1 : FormalDist (End ℂ (RowSum.Space M))) (-t-1) := by
      rw [F.read,← B.vac]
      apply LinearMap.ext
      intro x
      funext i
      rw [F.ordinary,WeakModule.act_def,(M i).isMod.vacuum_YM,mode_one,mode_one]
      split <;> rfl
    simpa [mode] using h
  truncation := by
    simp only [F.read]
    exact B.split.truncated F.op 1 (by decide)
  jacobi := by
    intro u v x l m n
    have h := F.jacobi c u v x l m n
    simp only [Identity,Nat.cast_one,mul_one,div_one] at h
    simp only [F.read]
    refine h.trans ?_
    apply finsum_nat_to_int
    · intro i ne
      rw [cbz_apply_neg _ ne,zero_smul]
    · intro i
      rw [Heat.Twining.binomial_int]

#print axioms weak
end CentralFields
end MonsterRoute.OppositeTensor.Phases.Axis
