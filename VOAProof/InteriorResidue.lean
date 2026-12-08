import InteriorModes

/-! Source and target weights force the residue of every interior
mode. This uses no assumption on composition. -/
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
variable {e : ExtendsFixed g W} {pos : 0 < n}
    {Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g)}
    {j : Fin n} (D : Reader z b Z r j)

variable {k : ℕ} {X : Sample (g^k) n} {S : End ℂ X.carrier}
    (src : Row X S) (tgt : Row s r) (c : ℕ) (low : ℝ) (R : Single B X.carrier A)

theorem shift_residue (pos : 0 < n) (src : Row X S) (tgt : Row s r)
    {x y h} (hx : x ∈ X.twist.weight h) (jx : x ∈ piece X S j) (nx : x ≠ 0)
    (m q : ℤ) (hy : y ∈ s.twist.weight (h+m-q/n-1)) (jy : y ∈ piece s r j) (ny : y ≠ 0) :
    (n:ℤ) ∣ q+((i:ℤ)-k)*j.val := by
  obtain ⟨a,ha⟩ := src.weight j h x hx jx nx
  obtain ⟨d,hd⟩ := tgt.weight j _ y hy jy ny
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [ha] at hd
  field_simp at hd
  refine ⟨a+m-1-d,?_⟩
  have eq : (q:ℂ)+((i:ℂ)-k)*j.val = (n:ℂ)*(a+m-1-d) := by
    linear_combination -hd
  exact_mod_cast eq

include src tgt in
theorem Reader.residue (v : B) {x} (jx : x ∈ piece X S j) (q : ℤ)
    (off : ¬ (n:ℤ) ∣ q+((i:ℤ)-k)*j.val) : D.interior X c low R q v x = 0 := by
  have pr := Fractional.primitive pos
  have na := pow_ne_zero j.val (pr.ne_zero pos.ne')
  have ra : (Fractional.root n ^ j.val)^n = 1 := by
    rw [pow_right_comm,pr.pow_eq_one,one_pow]
  refine by_column pos src na ra (fun y => D.interior X c low R q v y = 0) ?_
    (fun _ _ a b => by rw [map_add,a,b,add_zero]) (End.mem_eigenspace_iff.mp jx)
  intro h y hy ay
  refine DoubleCover.by_grade W (fun w => D.interior X c low R q w y = 0) ?_
    (fun _ _ a b => by rw [map_add,LinearMap.add_apply,a,b,add_zero]) v
  intro m w mw
  by_cases ny : y = 0
  · rw [ny,map_zero]
  by_contra ne
  exact off (shift_residue pos src tgt hy (End.mem_eigenspace_iff.mpr ay) ny m q
    (D.interior_grade X c low R mw hy q) (D.interior X c low R q w y).property
    (fun e => ne (Subtype.ext e)))

#print axioms Reader.residue
end MonsterRoute.PowerSectors.Desc
end
