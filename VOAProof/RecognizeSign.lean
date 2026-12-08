import SignClass
import FrickeLaw

/-! Among realized involutions the sign class can be recognized either
by the destination or by the Fricke test. No classification of Monster
involutions enters this argument. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster DoubleCover PowerSectors.Desc
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false

theorem conjugate_of_data {g : Aut VnatVOA} (D : MoonData g) : IsConj g moonSign := by
  have ne : g ≠ 1 := fun h => by have t := D.ord; rw [h,orderOf_one] at t; contradiction
  let F := D.matching
  obtain ⟨j,bj,agree⟩ := F.rigid moon_good.2.1 moon_good.2.1 D.sq ne
  have eq : j.push bj g = moonSign := by
    apply same_involution (V := VnatVOA) moon_good.2.1 ((j.push_order bj g).trans D.ord) sign_order
    intro y
    constructor
    · obtain ⟨x,rfl⟩ := bj.2 y
      rw [j.push_apply bj, j.inj.eq_iff]
      intro hx
      rw [agree x hx,← F.parity,hx]
    · obtain ⟨x,rfl⟩ := F.f.surjective y
      intro h
      have hx : g x = x := F.f.injective ((F.parity x).trans h)
      rw [← agree x hx,j.push_apply bj,hx]
  let v : Aut VnatVOA :=
    { toLinearEquiv := LinearEquiv.ofBijective j.f bj
      map_vacuum := j.hom.map_vacuum
      map_omega := j.conformal
      map_smul' := j.hom.map_smul }
  refine ⟨⟨v,v⁻¹,mul_inv_cancel _,inv_mul_cancel _⟩,?_⟩
  change v * g = moonSign * v
  apply Aut.ext
  apply LinearEquiv.ext
  intro x
  change j.f (g x) = moonSign (j.f x)
  rw [← eq,j.push_apply bj]

theorem sign_of_leech {Y : Obj} {g : Aut VnatVOA} {e : ExtendsFixed g Y.V}
    (hy : Good Y) (cy : Cyclic 2 e) (l : point Y = leechPoint) : IsConj g moonSign := by
  obtain ⟨T,_,back⟩ := ReturnGrid.reverse_two moon_good.2.1 hy.2.1 cy
  obtain ⟨i,bij⟩ := (same (X := Y) (Y := pack leechVOA)).mp l
  obtain ⟨z,f,⟨D⟩⟩ := extension_data Twist.inversion_unique i bij T.back back VnatVOA_grading_one
  have eq : g = z := same_involution (V := VnatVOA) moon_good.2.1 cy.2.1 D.ord
    (fun x => (T.back_image x).trans (f x).symm)
  rw [eq]
  exact conjugate_of_data D

theorem leech_iff_sign {Y : Obj} {g : Aut VnatVOA} {e : ExtendsFixed g Y.V}
    (hy : Good Y) (cy : Cyclic 2 e) : point Y = leechPoint ↔ IsConj g moonSign :=
  ⟨sign_of_leech hy cy,fun h => sign_destination h hy cy⟩

theorem nonfricke_iff_sign {Y : Obj} {g : Aut VnatVOA} {e : ExtendsFixed g Y.V}
    (hy : Good Y) (cy : Cyclic 2 e) : ¬ Modular.fricke g ↔ IsConj g moonSign :=
  (Modular.leech_iff_nonfricke hy cy).symm.trans (leech_iff_sign hy cy)

#print axioms leech_iff_sign
#print axioms nonfricke_iff_sign
end MonsterRoute.Canonical
end
