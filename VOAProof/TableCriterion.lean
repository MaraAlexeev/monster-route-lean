import FiniteTable

/-! Restriction gives the converse, so the finite test is exact. -/
noncomputable section
namespace MonsterRoute.Tables
open VOA VOA.VertexOperatorAlgebra Products Module
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (V : VertexOperatorAlgebra A) (W : VertexOperatorAlgebra B)
local notation "P" => A × B
local notation "Space" => Submodule ℂ (A × B)
local notation "m" => act V W
local notation "vac" => (V.vacuum,W.vacuum)

variable {V W} {d : ℤ}

def restrictRow (j : Inclusion V W) (d i : ℤ) : Space where
  carrier := {x | x.1 ∈ V.grading i ∧ j.f x.1 = x.2 ∧ (i < 0 ∨ 2*d ≤ i → x = 0)}
  zero_mem' := ⟨Submodule.zero_mem _,map_zero _,fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨p,q,r⟩ ⟨t,u,v⟩
    exact ⟨Submodule.add_mem _ p t,(map_add j.f _ _).trans (congrArg₂ (· + ·) q u),
      fun h => by rw [r h,v h,add_zero]⟩
  smul_mem' := by
    rintro c a ⟨p,q,r⟩
    exact ⟨Submodule.smul_mem _ c p,(map_smul j.f _ _).trans (congrArg (c • ·) q),
      fun h => by rw [r h,smul_zero]⟩

def restrictTable (j : Inclusion V W) (two : 2 ≤ d) : Table V W d where
  row := restrictRow j d
  outside := by
    intro i e
    exact eq_bot_iff.mpr (fun x h => h.2.2 e)
  grade := by
    rintro i x ⟨p,q,_⟩
    exact ⟨p,q ▸ j.grade i p⟩
  unique := by
    rintro i x y z ⟨_,p,_⟩ ⟨_,q,_⟩
    exact p.symm.trans q
  cover := fun i lo hi x hx => ⟨j.f x,hx,rfl,fun e => by omega⟩
  unit := ⟨V.vacuum_mem,j.hom.map_vacuum,fun e => by omega⟩
  conformal := ⟨V.conformal_mem,j.conformal,fun e => by omega⟩
  combine := by
    rintro p q _ _ lo hi x ⟨a,b,_⟩ y ⟨e,f,_⟩
    exact ⟨by simpa only [act,show p+q- -2-1 = p+q+1 by ring] using V.smul_mem_grading a e (-2),
      (j.hom.map_smul _ _ _).trans (by rw [b,f]; rfl),fun h => by omega⟩
  singular := by
    rintro p q _ _ _ _ k _ _ x ⟨a,b,_⟩ y ⟨e,f,_⟩
    exact ⟨V.smul_mem_grading a e k,(j.hom.map_smul _ _ _).trans (by rw [b,f]; rfl),fun h => by omega⟩

theorem table_iff (c : Cut V d) (v : StronglyRational V) (w : StronglyRational W)
    (dim : ∀ i, finrank ℂ (V.grading i) = finrank ℂ (W.grading i)) :
    Nonempty (Table V W d) ↔ ∃ j : Inclusion V W, Function.Bijective j.f :=
  ⟨fun ⟨D⟩ => D.identify c v w dim,fun ⟨j,_⟩ => ⟨restrictTable j c.two⟩⟩

#print axioms table_iff
#check table_iff
end MonsterRoute.Tables
