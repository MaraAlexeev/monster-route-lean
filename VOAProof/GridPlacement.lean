import GridSpace

/-! The original and twisted highest spaces required for reflection,
including their full actions of the common algebra. -/
noncomputable section
namespace MonsterRoute.Oscillators
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Reflection
open PowerSectors PowerSectors.Desc
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {n : ℕ} [NeZero n] {e : ExtendsFixed g W}
    (T : ReturnGrid e n)

theorem ordinary_at (sv : V.IsSimple) (hn : 1 < n) (d : ℤ × ℤ)
    (hi : residue n d.1 = T.baseIndex) (j : Fin n) (hj : residue n d.2 = j) :
    ∃ L : A →ₗ[ℂ] Room T,
      (∀ x ∈ part g (Fractional.root n ^ j.val), L x = 0 → x = 0) ∧
      (∀ v, AtCharge T d v ↔ ∃ x ∈ part g (Fractional.root n ^ j.val), L x = v) ∧
      ∀ (u : (orbifold (Subgroup.zpowers g)).carrier) k x, L (V.smul u.val k x) = fixedMode T u k (L x) := by
  obtain ⟨P,hp⟩ := T.lift_projection sv j
  obtain ⟨inj,exact',act⟩ := place_exact T hn d hi hj
  have nz := pow_ne_zero j.val ((Fractional.primitive T.pos).ne_zero T.pos.ne')
  have back (x) (hx : x ∈ part g (Fractional.root n ^ j.val)) : T.output j (P x) = x :=
    (hp x).trans (avg_self T.pos nz hx)
  refine ⟨(place T d hi hj).comp P,?_,?_,?_⟩
  · intro x hx zero
    have z : P x = 0 := inj (zero.trans (map_zero _).symm)
    rw [← back x hx,z,map_zero]
  · intro v
    rw [exact']
    constructor
    · rintro ⟨y,rfl⟩
      refine ⟨T.output j y,T.output_phase y,?_⟩
      exact congrArg (place T d hi hj) (T.output_injective j (back _ (T.output_phase y)))
    rintro ⟨x,_,rfl⟩
    exact ⟨P x,rfl⟩
  intro u k x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,act]
  apply congrArg (place T d hi hj)
  apply T.output_injective j
  rw [hp,ReturnGrid.avg_action]
  have h := vacuum_commute (T.rows T.baseIndex).Z u k (P x).val
  change V.smul u.val k (T.output j (P x)) = T.output j (cellAction T T.baseIndex j u k (P x)) at h
  rwa [hp] at h

theorem twisted_at (hn : 1 < n) :
    let S := (T.rows ⟨1,hn⟩).X
    ∃ L : S.carrier →ₗ[ℂ] Room T,
      (∀ x ∈ integral S.twist, L x = 0 → x = 0) ∧
      (∀ v, AtCharge T (1,0) v ↔ ∃ x ∈ integral S.twist, L x = v) ∧
      ∀ (u : (orbifold (Subgroup.zpowers g)).carrier) k x, x ∈ integral S.twist →
        L (S.twist.YM u.val ((n:ℤ)*k) x) = fixedMode T u k (L x) := by
  intro S
  let i : Fin n := ⟨1,hn⟩
  let Z := T.cell T.baseIndex i
  let P := place T (1,0) (res_one hn) (show residue n 0 = T.baseIndex from res_zero)
  obtain ⟨inj,exact',act⟩ := place_exact T hn (1,0) (res_one hn)
    (show residue n 0 = T.baseIndex from res_zero)
  obtain ⟨J,left⟩ := Z.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective Z))
  have back (v : Z) : J v.val = v := LinearMap.congr_fun left v
  have mem : integral S.twist = Z := integral_cell T hn
  rw [mem]
  refine ⟨P.comp J,?_,?_,?_⟩
  · intro x hx h
    have a : J x = 0 := inj (h.trans (map_zero P).symm)
    exact congrArg Subtype.val ((back ⟨x,hx⟩).symm.trans a)
  · intro v
    rw [exact']
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y.val,y.property,congrArg P (back y)⟩
    rintro ⟨x,_,rfl⟩
    exact ⟨J x,rfl⟩
  intro u k x hx
  let y : Z := ⟨x,hx⟩
  let w := cellAction T i T.baseIndex u k y
  have e : w.val = S.twist.YM u.val ((n:ℤ)*k) x := by
    change mode (restrictedY S u) k x = _
    rw [restricted_mode,mul_comm (n:ℤ)]
  change P (J _) = fixedMode T u k (P (J y.val))
  rw [← e,back,back]
  exact (act u k y).symm

#print axioms ordinary_at
#print axioms twisted_at
end MonsterRoute.Oscillators
end
