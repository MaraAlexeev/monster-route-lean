import OrbitModes
import ChannelPieces
import PhaseJacobi

/-! The Jacobi identities on ordinary summands give precisely the
twisted identity on the finite sum. The acting product is the
given vertex algebra product on its ordinary summands. -/
noncomputable section
namespace MonsterRoute.Channels.Split
open VOA Module
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {D V : Type} [AddCommGroup D] [Module ℂ D] [AddCommGroup V] [Module ℂ V]
    {W : VertexOperatorAlgebra D} {G : Type} [AddCommGroup G] [Fintype G]
    {A M : G → LWModule W} (B : Split A V) (H : VertexOperatorAlgebra V)
    (I : ∀ i j d, i+j=d → Arrow (A i) (A j) (A d))
    (Y : ∀ i j d, i+j=d → Arrow (A i) (M j) (M d)) (N : ℕ)

def Products : Prop :=
  ∀ i j d p u v (l : ℤ),
    H.smul (B.put i u) l (B.put j v) = B.put d ((I i j d p).val l u v)

private theorem project (pos : 0 < N) (i j k e f : G) (q : j+k=e) (t : i+e=f)
    (x : (A i).carrier) (y : (A j).carrier) (z : (M k).carrier) (l m n : ℤ) :
    (∑ᶠ a, direct (B.modes Y N) N (B.put i x) (B.put j y) (RowSum.put M k z) l m n a) =
    RowSum.put M f (∑ᶠ a, Arrow.front (Y j k e q) (Y i e f t) x y z ((m:ℂ)/N) ((n:ℂ)/N) l a) := by
  have h : (N:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [map_finsum _ (Arrow.front_fin ..)]
  refine finsum_congr fun a => ?_
  rw [direct,B.single Y N j k e q,B.single Y N i e f t,Arrow.front,map_smul]
  push_cast
  rw [show ((↑l:ℂ)*N+m-a*N)/N = (m:ℂ)/N+l-a by field_simp;ring,
    show ((n:ℂ)+a*N)/N = (n:ℂ)/N+a by field_simp]

theorem on_pieces (pos : 0 < N) (mul : B.Products H I)
    (i j k d e f g : G) (p : i+j=d) (q : j+k=e) (r : d+k=f)
    (t : i+e=f) (v : i+k=g) (w : j+g=f)
    (x : (A i).carrier) (y : (A j).carrier) (z : (M k).carrier) (l m n : ℤ)
    (h : Arrow.Jacobi (I i j d p) (Y d k f r) (Y j k e q) (Y i e f t)
      (Y i k g v) (Y j g f w) x y z ((m:ℂ)/N) ((n:ℂ)/N) l) :
    Identity H (B.modes Y N) N (B.put i x) (B.put j y) (RowSum.put M k z) l m n := by
  have nz : (N:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [identity_iff H _ N _ _ _ pos (B.truncated Y N pos),project B Y N pos i j k e f q t,
    project B Y N pos j i k g f v w,← map_smul,← map_sub,h,map_finsum _ (Arrow.rear_fin ..)]
  refine finsum_congr fun a => ?_
  rw [back,mul i j d p,B.single Y N d k f r,Arrow.rear,map_smul]
  push_cast
  rw [show ((m:ℂ)+n-a*N)/N = (m:ℂ)/N+(n:ℂ)/N-a by field_simp]

private theorem zero_first (H : VertexOperatorAlgebra V)
    {X : Type} [AddCommGroup X] [Module ℂ X]
    (F : V →ₗ[ℂ] ℤ → End ℂ X) (N : ℕ) (v : V) (x : X) (l k m : ℤ) :
    Identity H F N 0 v x l k m := by
  simp [Identity,PreVertexAlgebra.smul_def]

theorem assemble (pos : 0 < N) (u v : V) (x : RowSum.Space M) (l k m : ℤ)
    (h : ∀ i, B.get i u ≠ 0 → ∀ j t,
      Identity H (B.modes Y N) N (B.put i (B.get i u)) (B.put j (B.get j v))
        (RowSum.put M t (x t)) l k m) :
    Identity H (B.modes Y N) N u v x l k m := by
  have cut := B.truncated Y N pos
  have su : ∀ a, a ∈ (Finset.univ : Finset G) →
      Identity H (B.modes Y N) N (B.put a (B.get a u)) v x l k m := by
    intro i _
    by_cases e : B.get i u = 0
    · rw [e,map_zero]
      exact zero_first H _ _ _ _ _ _ _
    have sv : ∀ b, b ∈ (Finset.univ : Finset G) →
        Identity H (B.modes Y N) N (B.put i (B.get i u)) (B.put b (B.get b v)) x l k m := by
      intro j _
      rw [← RowSum.total M x]
      exact Finset.sum_induction_nonempty (fun t => RowSum.put M t (x t))
        (fun z => Identity H (B.modes Y N) N (B.put i (B.get i u)) (B.put j (B.get j v)) z l k m)
        (fun _ _ => Identity.last pos cut) Finset.univ_nonempty (fun t _ => h i e j t)
    rw [← B.total v]
    exact Finset.sum_induction_nonempty (fun j => B.put j (B.get j v))
      (fun z => Identity H (B.modes Y N) N (B.put i (B.get i u)) z x l k m)
      (fun _ _ => Identity.second pos cut) Finset.univ_nonempty sv
  rw [← B.total u]
  exact Finset.sum_induction_nonempty (fun i => B.put i (B.get i u))
    (fun z => Identity H (B.modes Y N) N z v x l k m)
    (fun _ _ => Identity.first pos cut) Finset.univ_nonempty su

#print axioms on_pieces
#print axioms assemble
end MonsterRoute.Channels.Split
