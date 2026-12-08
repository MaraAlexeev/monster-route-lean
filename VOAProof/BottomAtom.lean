import ActivePhases
import HolomorphicZhu

/-! Any nonzero region of the weak bottom closed under zero modes
contains the bottom of an actual simple ordinary module. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.VertexOperatorAlgebra Module ModuleVacuum VHat VHat.DLM3
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {T : WeakModule V M} {S : Submodule ℂ M}

structure BottomSpace (T : WeakModule V M) (S : Submodule ℂ M) : Prop where
  bot : S ≤ Omega T
  act : ∀ u x, x ∈ S → oLevW T 0 u x ∈ S

namespace BottomSpace
variable (h : BottomSpace T S)

def raw : A →ₗ[ℂ] End ℂ S where
  toFun u := (oLevW T 0 u).restrict (h.act u)
  map_add' := by intro u v;ext x;change oLevW T 0 (u+v) x.val = _;rw [map_add];rfl
  map_smul' := by intro c u;ext x;change oLevW T 0 (c • u) x.val = _;rw [map_smul];rfl

def action : VOA.A V →ₗ[ℂ] End ℂ S :=
  (O V).liftQ h.raw (fun _ m => LinearMap.ext fun x => Subtype.ext (O_annihilates_Omega T m (h.bot x.property)))

theorem apply_mk (u) (x : S) : (h.action (VOA.mk V u) x).val = oLevW T 0 u x.val := rfl

theorem vac (T : WeakModule V M) (x) : oLevW T 0 V.vacuum x = x := by
  rw [oLevW_homogeneous T 0 V.vacuum_mem,T.vacuum_YM]
  simp

def rep : AMod V where
  carrier := S
  ρ := h.action
  ρ_one := LinearMap.ext fun x => Subtype.ext (vac T x.val)
  ρ_mul := fun u v => LinearMap.ext fun x => Subtype.ext (oOmega_zhuMul_mult T u v (h.bot x.property))

include h

theorem finite_piece (c : C2Cofinite V) (ne : S ≠ ⊥) :
    ∃ U : Submodule ℂ M, U ≤ S ∧ U ≠ ⊥ ∧ FiniteDimensional ℂ U ∧ BottomSpace T U := by
  obtain ⟨x,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  let X : S := ⟨x,m⟩
  let f := S.subtype.comp (h.action.flip X)
  have e (u) : f (VOA.mk V u) = oLevW T 0 u x := rfl
  have le : LinearMap.range f ≤ S := by rintro _ ⟨v,rfl⟩;exact Subtype.property _
  let := finiteDimensional_A_of_C2Cofinite V c
  refine ⟨_,le,fun z => n ?_,by infer_instance,⟨le.trans h.bot,?_⟩⟩
  · have w := LinearMap.mem_range_self f (VOA.mk V V.vacuum)
    rwa [e,vac,z,Submodule.mem_bot] at w
  · rintro u _ ⟨v,rfl⟩
    obtain ⟨t,rfl⟩ := (O V).mkQ_surjective v
    change oLevW T 0 u (f (VOA.mk V t)) ∈ _
    exact ⟨VOA.mk V (zhuMul V u t),by rw [e,e,oOmega_zhuMul_mult T _ _ (h.bot m)]⟩

theorem atom (c : C2Cofinite V) (ne : S ≠ ⊥) :
    ∃ U : Submodule ℂ M, U ≤ S ∧ ∃ b : BottomSpace T U, IsSimpleAMod b.rep := by
  classical
  let P := fun n => ∃ U : Submodule ℂ M, U ≤ S ∧ U ≠ ⊥ ∧
    FiniteDimensional ℂ U ∧ BottomSpace T U ∧ finrank ℂ U = n
  obtain ⟨U,e,z,d,b⟩ := h.finite_piece c ne
  have ex : ∃ n, P n := ⟨_,U,e,z,d,b,rfl⟩
  obtain ⟨W,l,n,fd,r,t⟩ := Nat.find_spec ex
  refine ⟨W,l,r,Submodule.nontrivial_iff_ne_bot.mpr n,fun K => or_iff_not_imp_left.mpr (fun nz => ?_)⟩
  let Y := K.carrier.map W.subtype
  have le : Y ≤ W := by rintro _ ⟨x,_,rfl⟩;exact x.property
  have live : Y ≠ ⊥ := by
    obtain ⟨x,m,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
    exact fun q => nx (Subtype.ext (q.le (show x.val ∈ Y from ⟨x,m,rfl⟩)))
  have st : BottomSpace T Y := by
    refine ⟨le.trans r.bot,?_⟩
    rintro u _ ⟨x,m,rfl⟩
    exact ⟨_,K.ρ_mem (VOA.mk V u) m,rfl⟩
  let := FiniteDimensional.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)
  have eq : Y = W := Submodule.eq_of_le_of_finrank_le le (by
    rw [t]
    exact Nat.find_min' ex ⟨Y,le.trans l,live,inferInstance,st,rfl⟩)
  apply top_unique
  intro x _
  obtain ⟨a,m,q⟩ := eq.ge x.property
  exact (show a=x from Subtype.ext q) ▸ m

#print axioms atom
end BottomSpace
end MonsterRoute.Canonical.ZhuTest
