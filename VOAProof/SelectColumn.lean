import ColumnRotation
import VacuumPhase

/-! The original row is selected by the dual lift. At a generator
it is exactly the sum of the integral weights. -/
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

def original (j : Fin n) := LinearMap.range (T.put j T.baseIndex)

theorem original_iff (x : T.space j) :
    x ∈ T.original j ↔ T.scale j x = x := by
  constructor
  · rintro ⟨y,rfl⟩
    funext i
    change T.a^i.val • T.put j T.baseIndex y i = _
    rw [put,LinearMap.single_apply]
    by_cases eq : i = T.baseIndex
    · subst i
      rw [show T.a^T.baseIndex.val = 1 from pow_zero _,one_smul]
    · rw [Pi.single_eq_of_ne eq,smul_zero]
  · intro hx
    refine ⟨x T.baseIndex,?_⟩
    funext i
    rw [put,LinearMap.single_apply]
    by_cases eq : i = T.baseIndex
    · subst i
      rw [Pi.single_eq_same]
    rw [Pi.single_eq_of_ne eq]
    by_contra ne
    have a : T.a^i.val = 1 := smul_left_injective ℂ (Ne.symm ne)
      ((congrFun hx i).trans (one_smul ℂ _).symm)
    exact eq (Fin.ext (T.pr.pow_inj i.isLt T.pos (a.trans (pow_zero _).symm)))

theorem original_integral (j : Fin n) :
    T.original j ≤ ⨆ m : ℤ, T.grade j (m:ℂ) := by
  rintro _ ⟨x,rfl⟩
  refine T.by_cell T.baseIndex (fun y : T.cell j T.baseIndex =>
    T.put j T.baseIndex y ∈ ⨆ m : ℤ, T.grade j (m:ℂ)) ?_
    (fun _ _ a b => by rw [map_add]; exact Submodule.add_mem _ a b) x
  intro h y hy
  by_cases zero : y = 0
  · rw [zero,map_zero]
    exact Submodule.zero_mem _
  obtain ⟨m,hm⟩ := (T.rows T.baseIndex).law.row.weight j h _ hy y.property
    (fun eq => zero (Subtype.ext eq))
  have eq : h = (m:ℂ) := by simpa [baseIndex] using hm
  rw [eq] at hy
  exact (le_iSup (fun d : ℤ => T.grade j (d:ℂ)) m) (T.put_grade T.baseIndex y hy)

namespace Column
variable {T} (C : T.Column j)

theorem selected (hn : 1 < n) (jac : C.JointJacobi) :
    Selected T.z (C.asTwist jac) (T.original j) := by
  refine ⟨fun cop => le_antisymm (T.original_integral j) (iSup_le fun m => ?_),
    fun _ => ⟨T.scale j,T.scale_period j,C.implement,C.spin,fun x => T.original_iff x⟩⟩
  intro x hx
  apply (T.original_iff x).mpr
  have eq := C.spin (m:ℂ) x hx
  rw [PowerSectors.turn_int,one_smul] at eq
  obtain ⟨d,_,hd⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop hn
  have a : ((T.scale j)^C.c)^d = T.scale j := by
    rw [← pow_mul,pow_eq_pow_mod (C.c*d) (T.scale_period j),hd,pow_one]
  have fix (t : ℕ) : (((T.scale j)^C.c)^t) x = x := by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ',End.mul_apply,ih,eq]
  simpa only [a] using fix d

#print axioms selected
end Column
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
