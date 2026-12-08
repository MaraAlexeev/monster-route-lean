import VacuumPhase

/-! The vacuum identification reflects weights. Consequently a
nonzero return has a unique preimage of exactly its output weight. -/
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

theorem reflect_weight {h} (x : T.cell j T.baseIndex)
    (hx : T.output j x ∈ adjWeight V h) :
    x.val ∈ (T.rows T.baseIndex).X.twist.weight h := by
  let R := T.rows T.baseIndex
  let v := (orbifoldVOA (Subgroup.zpowers g)).conformalVector
  let y : T.cell j T.baseIndex :=
    ⟨_,fixed_piece (pos := T.pos) R.law.row v 1 x.property⟩
  have a := (zeroTwist g T.pos).L0_weight h (T.output j x) hx
  change padded V n V.conformalVector n (T.output j x) = _ at a
  have b := padded_at (W := V) T.pos V.conformalVector 1
  rw [one_mul] at b
  rw [b] at a
  have eq : y = h • x := T.output_injective j (by
    rw [map_smul]
    exact (vacuum_commute R.Z v 1 x.val).symm.trans a)
  apply (Fractional.weight_iff _ _ _).mpr
  have m := congrArg Subtype.val eq
  change mode (restrictedY R.X v) 1 x.val = h • x.val at m
  rw [restricted_mode,one_mul] at m
  exact m

theorem lift_return (sv : V.IsSimple) (k : Fin n) {m h v}
    (mv : v ∈ W.grading m) (bv : v ∈ part T.z (T.a^k.val)⁻¹)
    (x : T.cell j k) (hx : x.val ∈ (T.rows k).X.twist.weight h) (q : ℤ) :
    ∃ y : T.cell j T.baseIndex,
      y.val ∈ (T.rows T.baseIndex).X.twist.weight (h+m-q/n-1) ∧
      T.output j y = (T.rows k).Z.val ((q:ℂ)/n) v x.val := by
  have a : (T.rows k).Z.val ((q:ℂ)/n) v x.val ∈ LinearMap.range (T.output j) := by
    rw [T.output_range sv]
    by_cases eq : (T.rows k).Z.val ((q:ℂ)/n) v x.val = 0
    · rw [eq]
      exact Submodule.zero_mem _
    have pr := Fractional.primitive T.pos
    exact ((T.rows k).law.support _ (pow_ne_zero j.val (pr.ne_zero T.pos.ne'))
      (by rw [pow_right_comm,pr.pow_eq_one,one_pow]) _ bv _
      (End.mem_eigenspace_iff.mp x.property) _ eq).1
  obtain ⟨y,hy⟩ := a
  refine ⟨y,T.reflect_weight y ?_,hy⟩
  rw [hy,add_comm h]
  exact return_weight _ mv hx _

theorem stop_return (k : Fin n) {m h v}
    (mv : v ∈ W.grading m) (x : T.cell j k) (hx : x.val ∈ (T.rows k).X.twist.weight h)
    (q : ℤ) (hq : bound n 0 h m ≤ q) : (T.rows k).Z.val ((q:ℂ)/n) v x.val = 0 := by
  by_contra ne
  have wt := return_weight (T.rows k).Z mv hx ((q:ℂ)/n)
  have a := adj_nonnegative (fun e => ne (e.le wt))
  have nn : (0:ℝ) < n := by exact_mod_cast T.pos
  have b : (n:ℝ)*(h.re+m-0) ≤ q := Int.ceil_le.mp hq
  have t : h.re+m-0 ≤ (q:ℝ)/n := (le_div_iff₀ nn).mpr (by rwa [mul_comm])
  simp only [Complex.sub_re,Complex.add_re,Complex.one_re,Complex.intCast_re,
    ← Complex.ofReal_natCast,Complex.div_ofReal_re] at a
  linarith

#print axioms lift_return
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
