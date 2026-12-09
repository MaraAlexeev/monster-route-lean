import MirrorHuangMaps
import OrdinaryNormalization

/-! The two concrete unit normalizations agree with the categorical
unitors. Checking the vacuum coefficient suffices by Schur's lemma. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series.Native
open VOA VOA.Huang VOA.Huang.FusionUnit VOA.Huang.FusionProduct VOA.Huang.TensorCat CategoryTheory
open VOA.SkewIntertwiner VOA.Huang.BraidingSkew Channels
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 17000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {P Q : LWModule U}

theorem identity_live (P : LWModule U) : 𝟙 (obj P) ≠ 0 := by
  obtain ⟨x,_,h⟩ := Submodule.exists_mem_ne_zero_of_ne_bot P.realized
  intro e
  exact h (congrArg (fun f : obj P ⟶ obj P => f.val x) e)

theorem scalar_end (simple : P.IsIrreducibleLW) (f : obj P ⟶ obj P) :
    ∃ a : ℂ, f = a • 𝟙 (obj P) := by
  have nz : (𝟙 (obj P) : obj P ⟶ obj P).val ≠ 0 := fun h => identity_live P (Subtype.ext h)
  obtain ⟨a,h⟩ := exists_smul_eq_of_hom simple simple f.property (𝟙 (obj P) : obj P ⟶ obj P).property nz
  exact ⟨a,Subtype.ext h.symm⟩

theorem at_vector {X : Ordinary U} (simple : P.IsIrreducibleLW)
    (g : X ⟶ obj P) (e : X ≅ obj P) (x : X.carrier) (v : P.carrier) (hv : v ≠ 0)
    (a : g.val x = v) (b : e.hom.val x = v) : g = e.hom := by
  obtain ⟨c,h⟩ := scalar_end simple (e.inv ≫ g)
  have t : g = c • e.hom := by
    have u := congrArg (fun f => e.hom ≫ f) h
    simpa only [Iso.hom_inv_id_assoc,Linear.comp_smul,Category.comp_id] using u
  rw [t] at a
  change c • e.hom.val x = v at a
  rw [b] at a
  rw [t,smul_left_injective ℂ hv (a.trans (one_smul ℂ v).symm),one_smul]

theorem right_vacuum (P : LWModule U) (x : P.carrier) :
    (skew vacuumObject (obj P) (obj P) (moduleIntertwiner P.isMod)).1 (-1) x U.vacuum = x := by
  have val (k : ℤ) :
      (moduleIntertwiner P.isMod).1 k U.vacuum x = if k = -1 then x else 0 := by
    change moduleModes P.isMod k U.vacuum x = _
    rw [moduleModes_apply_intCast,P.isMod.vacuum_YM,mode_one]
    split <;> rfl
  have a := skewModes_apply (L := P.isMod.Lm1) (c := omegaPhase) (trunc_of_isIntertwining (moduleIntertwiner P.isMod).property)
    (((-1:ℤ):ℂ)) x U.vacuum
  rw [sSum,finsum_eq_single _ (0:ℕ)] at a
  · rw [sTerm,Nat.cast_zero,add_zero,val,ite_eq_left rfl] at a
    norm_num [omegaPhase,sc] at a
    exact a
  intro j h
  rw [sTerm,← Int.cast_natCast j,← Int.cast_add,val,ite_eq_right (by omega),map_zero,smul_zero]

variable {G : Type} [AddCommGroup G] {L : G → LWModule U}
    (D : OrdinaryArrows L) (F : FusionChoice U)

def neutral : vacuumObject ≅ obj (L 0) :=
  Ordinary.isoOfModuleEquiv ⟨D.unit,D.act⟩

theorem left_unit (i : G) (simple : (L i).IsIrreducibleLW)
    (h : IsUniversal (D.op 0 i i (zero_add i))) :
    tensorHom F (neutral D).hom (𝟙 (obj (L i))) ≫ (arrow F _ h).hom =
      (leftUnitor F (obj (L i))).hom := by
  obtain ⟨x,_,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (L i).realized
  apply at_vector simple _ (leftUnitor F (obj (L i)))
    ((F vacuumObject (obj (L i))).intertwiner.1 ((-1:ℤ):ℂ) U.vacuum x) x nz
  · have e := tensorHom_intertwiner F (neutral D).hom (𝟙 (obj (L i))) ((-1:ℤ):ℂ) U.vacuum x
    refine (congrArg (arrow F _ h).hom.val e).trans ((read F _ h ((-1:ℤ):ℂ) (D.unit U.vacuum) x).trans ?_)
    rw [D.left,(L i).isMod.vacuum_YM,mode_one,ite_eq_left rfl,Module.End.one_apply]
  refine (leftUnitor_intertwiner F (obj (L i)) ((-1:ℤ):ℂ) U.vacuum x).trans ?_
  change moduleModes (L i).isMod _ U.vacuum x = _
  rw [moduleModes_apply_intCast,(L i).isMod.vacuum_YM,mode_one,ite_eq_left rfl,Module.End.one_apply]

theorem right_unit (i : G) (simple : (L i).IsIrreducibleLW)
    (h : IsUniversal (D.op i 0 i (add_zero i))) :
    tensorHom F (𝟙 (obj (L i))) (neutral D).hom ≫ (arrow F _ h).hom =
      (rightUnitor F (obj (L i))).hom := by
  obtain ⟨x,_,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (L i).realized
  apply at_vector simple _ (rightUnitor F (obj (L i)))
    ((F (obj (L i)) vacuumObject).intertwiner.1 (-1) x U.vacuum) x nz
  · have e := tensorHom_intertwiner F (𝟙 (obj (L i))) (neutral D).hom (-1) x U.vacuum
    exact (congrArg (arrow F _ h).hom.val e).trans
      ((read F _ h (-1) x (D.unit U.vacuum)).trans (D.create i x).1)
  exact (rightUnitor_intertwiner F (obj (L i)) (-1) x U.vacuum).trans (right_vacuum _ _)

#print axioms left_unit
#print axioms right_unit
end MonsterRoute.Reflection.Single.Series.Native
end
