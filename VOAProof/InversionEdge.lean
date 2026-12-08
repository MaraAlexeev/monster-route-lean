import Orbifolds
import Inversion

/-! The order-two construction satisfies the same cyclic rule used
for every order. Only the separate endpoint membership questions remain. -/
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine VOA.Moonshine.AutMonster
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B} {g : Aut V}

theorem cyclic_two {e : ExtendsFixed g W} (h : InvolutionConstruction g e) : Cyclic 2 e := by
  obtain ⟨og,_,M,add,modC,T,simple,weight,z,p,oz,fix,ker,ran,sign,act⟩ := h
  refine ⟨by decide,og,z,-1,IsPrimitiveRoot.neg_one 0 (by decide),oz,fix,?_⟩
  intro i hi lt
  have one : i = 1 := by omega
  subst i
  rw [pow_one]
  unfold Sector Selected
  simp only [pow_one]
  have inj (x : B) (odd : z x = (-1:ℂ) • x) (zero : p x = 0) : x = 0 := by
    have m : x ∈ LinearMap.ker p := zero
    rw [ker,← fix] at m
    rw [neg_one_smul,m] at odd
    exact neg_fixed_zero x odd.symm
  refine ⟨M,add,modC,T,p,simple,?_,?_,?_,inj,?_,ran.le,fun _ => ran,fun bad => (bad (by decide)).elim⟩
  · simpa only [Nat.cast_ofNat] using weight
  · simpa only [Nat.cast_ofNat] using act
  · intro x
    rw [sign,neg_one_smul]
  · have moved : ∃ x, z x ≠ x := by
      by_contra! all
      have eq : z = 1 := Aut.ext (LinearEquiv.ext all)
      rw [eq,orderOf_one] at oz
      contradiction
    obtain ⟨x,ne⟩ := moved
    have sq : z * z = 1 := by rw [← pow_two,← oz,pow_orderOf_eq_one]
    have zz : z (z x) = x := congrArg (fun a : Aut W => a x) sq
    have odd : z (z x - x) = (-1:ℂ) • (z x - x) := by rw [map_sub,zz,neg_one_smul,neg_sub]
    exact ⟨_,odd,fun eq => ne (sub_eq_zero.mp (inj _ odd eq))⟩

theorem inversion_cyclic : Cyclic 2 inversionEmbedding :=
  cyclic_two inversion_construction

theorem inversion_edge (l : Good (pack leechVOA)) (m : Good (pack VnatVOA)) :
    Edge (point (pack leechVOA)) 2 (point (pack VnatVOA)) :=
  ⟨_,_,l,m,rfl,rfl,leechTheta,inversionEmbedding,inversion_cyclic⟩

#print axioms inversion_cyclic
#print axioms inversion_edge
end MonsterRoute.Canonical
