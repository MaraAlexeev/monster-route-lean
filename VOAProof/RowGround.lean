import RowAction

/-! A weight-one vector on a nonidentity row is automatically
primary. If its row has order greater than two, all its positive
self-products vanish as well. -/
noncomputable section
namespace MonsterRoute.Seeds
open VOA Module Fractional.Column
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {T : End ℂ A} {vac : A} {U : Set (FormalDist (End ℂ A))}
    {C : Stress U vac T} {W : VertexOperatorAlgebra B}
    {N : ℕ} [NeZero N] {D : Rows C N} {E : Old C W}

structure Embedding (D : Rows C N) (E : Old C W) (i : ZMod N) (M : LWModule W) where
  j : M.carrier →ₗ[ℂ] A
  q : A →ₗ[ℂ] M.carrier
  left : ∀ x, q (j x) = x
  right : ∀ x, j (q x) = D.p i x
  act : ∀ u k x, q (E.M.act u k x) = M.isMod.act u k (q x)
  put : ∀ u k x, j (M.isMod.act u k x) = E.M.act u k (j x)

variable {i : ZMod N} {M : LWModule W}

def Embedding.model (e : Embedding D E i M) (m : M.IsIrreducibleLW) : Model D E i :=
  ⟨M,m,e.j,e.q,e.left,e.right,e.act,e.put⟩

namespace Model
variable (S : Model D E i)

theorem nonpositive (ni : i ≠ 0) {d : ℤ} (hd : d ≤ 0)
    {x : S.M.carrier} (h : x ∈ S.M.isMod.weight d) : x = 0 := by
  have hx : S.j x ∈ C.grade d := by
    rw [C.weight,E.w,← map_smul]
    exact (S.put _ _ _).symm.trans (congrArg S.j (S.M.isMod.L0_weight _ _ h))
  apply S.inj
  rw [map_zero]
  rcases lt_or_eq_of_le hd with n|rfl
  · rwa [C.positive d n,Submodule.mem_bot] at hx
  rw [C.lowest] at hx
  obtain ⟨a,e⟩ := Submodule.mem_span_singleton.mp hx
  have t := D.other i 0 ni vac
  rw [D.unit] at t
  have q := S.inside x
  unfold Blocks.In at q
  rw [← e,map_smul,t,smul_zero] at q
  exact e.symm.trans q.symm

theorem ground (ni : i ≠ 0) {x : S.M.carrier} (h : x ∈ S.M.isMod.weight 1)
    (ne : x ≠ 0) : E.Ground (S.j x) where
  live := fun e => ne (S.inj (e.trans (map_zero _).symm))
  energy := by
    rw [← S.put]
    exact congrArg S.j ((S.M.isMod.L0_weight _ _ h).trans (one_smul _ _))
  primary := by
    intro n hn
    have t := mode_mem_weight S.M.isMod W.conformal_mem h n
    rw [show (1:ℂ)+((2:ℤ):ℂ)-((n:ℤ):ℂ)-1 = ((2-(n:ℤ):ℤ):ℂ) by push_cast;ring] at t
    rw [← S.put,WeakModule.act_def,S.nonpositive ni (by omega) t,map_zero]

theorem high (R : Model D E 1) (ni : i ≠ 0) {x : R.M.carrier}
    (h : x ∈ R.M.isMod.weight 1) (Y : Space R R S) (n : ℕ) (p : 0 < n) :
    Y.val n x x = 0 := by
  apply S.nonpositive ni (d:=1-(n:ℤ)) (by omega)
  have t := Huang.FusionTop.mem_weight Y.property h h (n:ℂ)
  rw [show (1:ℂ)+1-n-1 = ((1-(n:ℤ):ℤ):ℂ) by push_cast;ring] at t
  exact t

end Model
#print axioms Model.ground
#print axioms Model.high
end MonsterRoute.Seeds
