import MixedTerminal
import ObserveJacobi

/-! After projection to the ordinary row only pairs of moving
insertions need an associativity check. -/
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


open Fractional.Recovery
variable {e : ExtendsFixed g W} {j : Fin n}
namespace ReturnGrid
variable (T : ReturnGrid e n)


namespace Column
variable {T} (C : T.Column j)

abbrev returning := Native.post C.field (T.terminal j)

def MovingPairs : Prop :=
  ∀ l u, u ∈ (T.z^C.c).twistedEigenspace n l → T.z u ≠ u →
    ∀ v, T.z v ≠ v → ∀ x, ∃ K : ℤ, (K+l)%n = 0 ∧ ∀ p m,
      Native.forward n C.field C.returning u v x p K m =
        Native.iterate n W C.returning u v x p K m

theorem at_ordinary (u v : B) (x : T.space j) (p k m : ℤ) :
    Native.identity n W C.field C.returning u v x p k m ↔ C.AtTerminal u v x p k m := by
  let _ : NeZero n := ⟨T.pos.ne'⟩
  exact Native.project C.field (T.terminal j) C.truncation u v x p k m

theorem fixed_outer (sv : V.IsSimple) {l : ℕ} {u : B}
    (hu : u ∈ (T.z^C.c).twistedEigenspace n l) (fix : T.z u = u)
    (v : B) (x : T.space j) (p k m : ℤ) (ok : (k+l)%n = 0) :
    C.AtTerminal u v x p k m := by
  by_cases z : u = 0
  · subst u
    simp [AtTerminal,lhs,rhs,PreVertexAlgebra.smul_zero_left]
  have a : Fractional.root n ^ l = 1 := by
    rw [← phase_eq,mem] at hu
    rw [power (fixed.mpr fix),one_pow,one_smul] at hu
    exact (smul_left_injective ℂ z) (hu.symm.trans (one_smul ℂ u).symm)
  have d : (n:ℤ) ∣ (l:ℤ) := by exact_mod_cast (Fractional.primitive T.pos).dvd_of_pow_eq_one l a
  obtain ⟨w,eq⟩ := (T.fx u).mp fix
  subst u
  exact C.mixed_left sv w v x p k m (by simpa using dvd_sub (Int.dvd_of_emod_eq_zero ok) d)

theorem projected_iff (sv : V.IsSimple) :
    C.MovingPairs ↔ ∀ l u, u ∈ (T.z^C.c).twistedEigenspace n l →
      ∀ v x (p k m : ℤ), (k+l)%n = 0 → C.AtTerminal u v x p k m := by
  let _ : NeZero n := ⟨T.pos.ne'⟩
  constructor
  · intro h
    have H : Native.Assoc n (T.z^C.c) C.field C.returning := by
      refine ⟨fun k x => by rw [C.vacuum]; split <;> rfl,C.truncation,C.support,?_,?_⟩
      · intro l u hu k bad
        change (T.terminal j).comp (C.field u k) = 0
        rw [C.support l u hu k bad]
        ext
        simp
      intro l u hu v x
      by_cases a : T.z u = u
      · exact Native.one_of_identity C.truncation u v x (fun p k m ok =>
          (C.at_ordinary _ _ _ _ _ _).mpr (C.fixed_outer sv hu a v x p k m ok))
      by_cases b : T.z v = v
      · obtain ⟨w,eq⟩ := (T.fx v).mp b
        subst v
        exact Native.one_of_identity C.truncation u _ x (fun p k m ok =>
          (C.at_ordinary _ _ _ _ _ _).mpr (C.mixed_right sv hu w x p k m ok))
      exact h l u hu a v b x
    intro l u hu v x p k m ok
    exact (C.at_ordinary _ _ _ _ _ _).mp
      (Native.full H (by rw [pow_right_comm,T.period,one_pow]) hu v x p k m ok)
  · intro jac l u hu _ v _ x
    exact Native.one_of_identity C.truncation u v x (fun p k m ok =>
      (C.at_ordinary _ _ _ _ _ _).mpr (jac l u hu v x p k m ok))

#print axioms projected_iff
end Column
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
