import TerminalJacobi

/-! With one fixed input, the ordinary projection of Jacobi holds
for every vector, including all the off-grid second modes. -/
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

theorem along_sum {u v : B} {p k m : ℤ}
    (one : ∀ r (x : T.cell j r), C.AtTerminal u v (T.put j r x) p k m)
    (x : T.space j) : C.AtTerminal u v x p k m := by
  rw [← T.sum_put x]
  suffices ∀ s : Finset (Fin n), C.AtTerminal u v (∑ r ∈ s, T.put j r (x r)) p k m from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [AtTerminal,lhs,rhs]
  | @insert r s nr ih =>
    rw [sum_insert nr]
    have a := one r (x r)
    unfold AtTerminal at *
    have l (y z : T.space j) : (∑ᶠ i, C.lhs u v (y+z) p k m i) =
        (∑ᶠ i, C.lhs u v y p k m i)+(∑ᶠ i, C.lhs u v z p k m i) := by
      rw [← finsum_add_distrib (C.lhs_finite _ _ _ _ _ _) (C.lhs_finite _ _ _ _ _ _)]
      apply finsum_congr
      intro i
      simp only [lhs,map_add,smul_add,smul_sub]
      abel
    have b (y z : T.space j) : (∑ᶠ i, C.rhs u v (y+z) p k m i) =
        (∑ᶠ i, C.rhs u v y p k m i)+(∑ᶠ i, C.rhs u v z p k m i) := by
      rw [← finsum_add_distrib (C.rhs_finite _ _ _ _ _ _) (C.rhs_finite _ _ _ _ _ _)]
      apply finsum_congr
      intro i
      simp only [rhs,map_add,smul_add]
    rw [l,b,map_add,map_add,a,ih]

theorem mixed_left (sv : V.IsSimple)
    (u : (orbifold (Subgroup.zpowers g)).carrier) (v : B)
    (x : T.space j) (p k m : ℤ) (ok : (n:ℤ) ∣ k) :
    C.AtTerminal (e.f u) v x p k m := by
  obtain ⟨a,rfl⟩ := ok
  rw [mul_comm (n:ℤ)]
  exact C.along_sum (fun r y => C.fixed_first sv r y u v p a m) x

theorem mixed_right (sv : V.IsSimple) {l : ℕ} {v : B}
    (hv : v ∈ (T.z^C.c).twistedEigenspace n l)
    (u : (orbifold (Subgroup.zpowers g)).carrier) (x : T.space j)
    (p k m : ℤ) (ok : (k+l)%n = 0) : C.AtTerminal v (e.f u) x p k m := by
  by_cases h : (n:ℤ) ∣ m
  · obtain ⟨a,rfl⟩ := h
    rw [mul_comm (n:ℤ)]
    exact C.along_sum (fun r y => C.fixed_second sv r y v u p k a) x
  have fix : (T.z^C.c) (e.f u) = e.f u := by
    rw [power (fixed.mpr (T.fixed_image u)),one_pow,one_smul]
  have ph : e.f u ∈ (T.z^C.c).twistedEigenspace n 0 := by
    rw [← Fractional.phase_eq,pow_zero,fixed]
    exact fix
  have prod (a : ℤ) : W.smul v a (e.f u) ∈ (T.z^C.c).twistedEigenspace n l := by
    rw [← Fractional.phase_eq] at hv ⊢
    simpa only [mul_one] using multiply hv (fixed.mpr fix) a
  have off (q t : ℤ) (eq : q = m+t*n) : q%(n:ℤ) ≠ 0 := by
    rw [eq,Int.add_mul_emod_self_right]
    exact mt Int.dvd_of_emod_eq_zero h
  unfold AtTerminal
  rw [finsum_eq_zero_of_forall_eq_zero,finsum_eq_zero_of_forall_eq_zero]
  · intro i
    rw [rhs,C.support l _ (prod _) _ (by
      intro bad
      apply h
      have d := dvd_sub (Int.dvd_of_emod_eq_zero bad) (Int.dvd_of_emod_eq_zero ok)
      have r := dvd_add d (dvd_mul_left (n:ℤ) (i:ℤ))
      convert r using 1
      ring)]
    simp
  · intro i
    rw [lhs,C.support 0 _ ph (m+i*n) (off _ i (by simp)),
      C.support 0 _ ph (p*n+m-i*n) (off _ (p-i) (by push_cast; ring))]
    simp

#print axioms mixed_left
#print axioms mixed_right
end Column
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
