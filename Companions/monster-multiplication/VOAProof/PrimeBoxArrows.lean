import PrimeBoxSpace

/-! Assemble ordinary intertwiners as integral fields before scalar
correction. Only arrows to the neutral channel must be nonzero. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision.Boxes
open VOA VOA.VertexOperatorAlgebra Module Gluing RowSum
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [AddCommGroup G] [Fintype G] {B : Type} [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra B} {L : G → LWModule V}

structure Normalized (L : G → LWModule V) where
  unit : B ≃ₗ[ℂ] (L 0).carrier
  act : ∀ u k v, unit (V.smul u k v) = mode ((L 0).isMod.YM u) k (unit v)
  op : ∀ i j l, i+j=l → IntertwiningOperator (L i).isMod (L j).isMod (L l).isMod
  live : ∀ i, op (-i) i 0 (neg_add_cancel i) ≠ 0
  left : ∀ j (k : ℤ) u v, (op 0 j j (zero_add j)).1 k (unit u) v = mode ((L j).isMod.YM u) k v
  create : ∀ i u, (op i 0 i (add_zero i)).1 (-1) u (unit V.vacuum) = u ∧
    ∀ k : ℤ, 0 ≤ k → (op i 0 i (add_zero i)).1 k u (unit V.vacuum) = 0

namespace Normalized
variable (A : Normalized L)

def piece (k : ℤ) (i j : G) (u : (L i).carrier) (v : (L j).carrier) : Space L :=
  put L (i+j) ((A.op i j _ rfl).1 k u v)

omit [Fintype G] in
theorem read (k : ℤ) (i j l : G) (h : i+j=l) (u v) :
    A.piece k i j u v = put L l ((A.op i j l h).1 k u v) := by subst l; rfl

def pair (k : ℤ) : Space L →ₗ[ℂ] End ℂ (Space L) :=
  LinearMap.mk₂ ℂ (fun x y => ∑ i, ∑ j, A.piece k i j (x i) (y j))
    (by intros; simp [piece,Finset.sum_add_distrib])
    (by intros; simp [piece,Finset.smul_sum])
    (by intros; simp [piece,Finset.sum_add_distrib])
    (by intros; simp [piece,Finset.smul_sum])

def Y : Space L →ₗ[ℂ] FormalDist (End ℂ (Space L)) where
  toFun x p := A.pair (-p-1) x
  map_add' x y := funext fun p => map_add (A.pair (-p-1)) x y
  map_smul' c x := funext fun p => map_smul (A.pair (-p-1)) c x

theorem modes (x : Space L) (k : ℤ) : mode (A.Y x) k = A.pair k x := by
  change A.pair (-(-k-1)-1) x = _
  rw [show -(-k-1)-1=k by omega]

theorem single (k : ℤ) (i j l : G) (h : i+j=l) (u v) :
    A.pair k (put L i u) (put L j v) = put L l ((A.op i j l h).1 k u v) := by
  change (∑ a, ∑ b, A.piece k a b (put L i u a) (put L j v b)) = _
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [RowSum.same,RowSum.same,A.read _ _ _ l h]
    · intro b _ ne
      rw [off L ne]
      simp [piece]
    · simp
  · intro a _ ne
    rw [off L ne]
    simp [piece]
  · simp

theorem action (i j l : G) (h : i+j=l) (u v) (k : ℤ) :
    mode (A.Y (put L i u)) k (put L j v) = put L l ((A.op i j l h).1 k u v) := by
  rw [A.modes,A.single k i j l h]

def base : B →ₗ[ℂ] Space L := (put L 0).comp A.unit.toLinearMap

omit [Fintype G] in
theorem base_inj : Function.Injective A.base := (inj 0).comp A.unit.injective

theorem neutral (u : B) (k : ℤ) :
    A.pair k (A.base u) = mode ((weak L).YM u) k := by
  apply LinearMap.ext
  intro x
  rw [on_sum _ x,on_sum (mode _ _) x]
  apply Finset.sum_congr rfl
  intro j _
  change A.pair k (put L 0 (A.unit u)) (put L j (x j)) = _
  rw [A.single k 0 j j (zero_add _),A.left]
  exact (act_put L u k j _).symm

theorem field_neutral (u : B) : A.Y (A.base u) = (weak L).YM u := by
  funext p
  change A.pair (-p-1) (A.base u) = _
  rw [A.neutral,mode_apply,show -(-p-1)-1=p by omega]

theorem creation (x : Space L) :
    mode (A.Y x) (-1) (A.base V.vacuum) = x ∧
    ∀ k : ℤ, 0 ≤ k → mode (A.Y x) k (A.base V.vacuum) = 0 := by
  have eq (k : ℤ) : mode (A.Y x) k (A.base V.vacuum) =
      ∑ i, put L i ((A.op i 0 i (add_zero i)).1 k (x i) (A.unit V.vacuum)) := by
    rw [A.modes,on_sum (A.pair k) x,LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => A.single _ _ _ _ (add_zero i) _ _
  constructor
  · rw [eq,Int.cast_neg,Int.cast_one]
    exact (Finset.sum_congr rfl fun i _ => congrArg (put L i) (A.create i (x i)).1).trans (total L x)
  intro k hk
  rw [eq]
  exact Finset.sum_eq_zero fun i _ => ((congrArg (put L i) ((A.create i (x i)).2 k hk)).trans (map_zero _))

theorem truncated (x y : Space L) :
    ∃ K : ℤ, ∀ k, K ≤ k → mode (A.Y x) k y = 0 := by
  have h (p : G × G) := (A.op p.1 p.2 _ rfl).2.truncation (x p.1) (y p.2) 0
  choose N cut using h
  obtain ⟨K,b⟩ := (Set.finite_range N).bddAbove
  refine ⟨K,fun k hk => ?_⟩
  rw [A.modes]
  change (∑ i, ∑ j, A.piece k i j (x i) (y j)) = 0
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have t := cut (i,j) k ((b (Set.mem_range_self (i,j))).trans hk)
  simpa [piece] using congrArg (put L (i+j)) t

#print axioms truncated
#print axioms creation
end Normalized
end MonsterRoute.Canonical.Subdivision.Boxes
