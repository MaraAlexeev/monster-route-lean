import SignReturn

/-! Transport the constructed return along conjugacy and characterize
the set of destinations of each representative of the sign class. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine AutMonster Involutions
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

theorem sign_class_return {g : Aut VnatVOA} (conj : IsConj g moonSign) :
    ∃ e : ExtendsFixed g leechVOA, Cyclic 2 e := by
  obtain ⟨u,h⟩ := conj.symm
  let v : Aut VnatVOA := u.val
  have eq : v * moonSign = g * v := h
  let j : Inclusion VnatVOA VnatVOA :=
    ⟨v.toLinearEquiv.toLinearMap,v.toLinearEquiv.injective,⟨v.map_vacuum,v.map_smul'⟩,v.map_omega⟩
  obtain ⟨_,cy⟩ := sign_to_leech
  exact move_forward (g := moonSign) (k := g) j v.toLinearEquiv.bijective
    (fun x => congrArg (fun a : Aut VnatVOA => a x) eq)
    ((SemiconjBy.orderOf_eq v eq).symm.trans sign_order) cy

theorem sign_class_iff {g : Aut VnatVOA} (conj : IsConj g moonSign) (n : ℕ) (y : Point) :
    (∃ Y : Obj, Good Y ∧ point Y = y ∧ ∃ e : ExtendsFixed g Y.V, Cyclic n e) ↔
      n = 2 ∧ y = leechPoint := by
  constructor
  · rintro ⟨Y,hy,rfl,_,cy⟩
    obtain ⟨u,h⟩ := conj
    exact ⟨cy.2.1.symm.trans ((SemiconjBy.orderOf_eq u.val h).trans sign_order),
      sign_destination ⟨u,h⟩ hy cy⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨pack leechVOA,leech_good,rfl,sign_class_return conj⟩

#print axioms sign_class_return
#print axioms sign_class_iff
end MonsterRoute.Canonical
end
