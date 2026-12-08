import DistinctCriterion
import SignRoute

/-! Every realized order-two move has a reverse move. In particular,
the defining sign of Moonshine really takes Moonshine back to the
Leech theory. This supplies existence in the sign destination theorem. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster PowerSectors.Desc
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}

theorem same_involution (sv : StronglyRational V) {g h : Aut V}
    (og : orderOf g = 2) (oh : orderOf h = 2) (same : ∀ x, g x = x ↔ h x = x) : g = h := by
  obtain ⟨F,iv,rd,_⟩ := DoubleCover.normalized sv
  have fix (f : Aut V) (p : orderOf f = 2) (x : A) : f (x+f x) = x+f x := by
    have sq : f*f = 1 := by rw [← pow_two,← p,pow_orderOf_eq_one]
    rw [map_add,← Aut.mul_apply,sq,Aut.one_apply,add_comm]
  apply Aut.ext
  apply LinearEquiv.ext
  intro x
  change g x = h x
  let z := g x - h x
  have gz : g z = z := by
    rw [show z = x+g x-(x+h x) by unfold z;abel,map_sub,fix g og,(same _).mpr (fix h oh x)]
  have vanish (v : A) : F.form z v = 0 := by
    have p := DoubleCover.invariant iv g x (v+g v)
    have q := DoubleCover.invariant iv h x (v+g v)
    have r := DoubleCover.invariant iv g z v
    rw [fix g og] at p
    rw [(same _).mp (fix g og v)] at q
    rw [gz] at r
    have eq : F.form z (v+g v) = 0 := by
      rw [show z = g x-h x from rfl,map_sub,LinearMap.sub_apply,p,q,sub_self]
    rw [map_add,r] at eq
    linear_combination eq / 2
  have zero : z ∈ F.leftRadical := by
    rw [InvariantForm.mem_leftRadical]
    exact LinearMap.ext vanish
  rwa [rd,Submodule.mem_bot,show z = g x-h x from rfl,sub_eq_zero] at zero

theorem two_way {X Y : Point} (h : Edge X 2 Y) :
    Edge Y 2 X := by
  obtain ⟨U,W,hu,hw,ex,ey,g,e,cy⟩ := h
  obtain ⟨T,_,back⟩ := ReturnGrid.reverse_two hu.2.1 hw.2.1 cy
  exact ⟨W,U,hw,hu,ey,ex,T.z,T.back,back⟩

theorem sign_to_leech : ∃ e : ExtendsFixed moonSign leechVOA, Cyclic 2 e := by
  obtain ⟨T,_,back⟩ := ReturnGrid.reverse_two leech_good.2.1 moon_good.2.1 inversion_cyclic
  have eq : T.z = moonSign := same_involution moon_good.2.1 T.oz sign_order
    (fun x => (T.fx x).trans (sign_fixed x).symm)
  rw [← eq]
  exact ⟨T.back,back⟩

theorem sign_edge : Edge moonPoint 2 leechPoint := by
  obtain ⟨e,h⟩ := sign_to_leech
  exact ⟨_,_,moon_good,leech_good,rfl,rfl,moonSign,e,h⟩

#print axioms two_way
#print axioms sign_to_leech
#print axioms sign_edge
end MonsterRoute.Canonical
end
