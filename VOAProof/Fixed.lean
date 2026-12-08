import Currents
import Extension
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.RingTheory.RootsOfUnity.Complex
import VOA.Core.GriessAutomorphism

/-! A periodic automorphism of a nonzero complex semisimple Lie algebra fixes
a nonzero vector. The smallest occupied cyclic degree would otherwise give
an ad-nilpotent element orthogonal to everything for the Killing form. -/
namespace MonsterRoute
open Module LieAlgebra
variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

private theorem wrap (n i j : ℕ) (hi : 0 < i) (hj : j < n) :
    ∃ k ≤ n, ∃ r < i, j + k*i = n + r := by
  have ex : ∃ k, n ≤ j + k*i := ⟨n,by nlinarith⟩
  let k := Nat.find ex
  have a : n ≤ j + k*i := Nat.find_spec ex
  have b : k ≤ n := Nat.find_min' ex (by nlinarith)
  have c : k ≠ 0 := by intro h; rw [h,zero_mul] at a; omega
  have d : ¬ n ≤ j + (k-1)*i := Nat.find_min ex (show k-1 < k by omega)
  have e : (k-1)*i + i = k*i := by
    rw [← Nat.succ_mul, show (k-1).succ = k by omega]
  exact ⟨k,b,j+k*i-n,by omega,by omega⟩

theorem periodic_fixed [Nontrivial L] [IsSemisimple ℂ L] (g : L ≃ₗ⁅ℂ⁆ L)
    (n : ℕ) (hn : 0 < n) (period : (g.toLieHom.toLinearMap)^n = 1) :
    ∃ x : L, x ≠ 0 ∧ g x = x := by
  classical
  let F : End ℂ L := g.toLieHom.toLinearMap
  have per : F^n = 1 := period
  have ss : F.IsSemisimple := Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (1:ℂ) (show (n:ℂ) ≠ 0 by exact_mod_cast hn.ne') one_ne_zero).squarefree
    (by simp [per])
  have : NeZero n := ⟨hn.ne'⟩
  let ζ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑n)
  have primitive : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  have index {b : ℂ} (ev : F.HasEigenvalue b) : ∃ j < n, ζ^j = b := by
    obtain ⟨v,hv⟩ := ev.exists_hasEigenvector
    have t := hv.pow_apply n
    rw [per,Module.End.one_apply] at t
    exact primitive.eq_pow_of_pow_eq_one (smul_left_injective ℂ hv.2 (t.symm.trans (one_smul ℂ v).symm))
  by_contra no
  have vanish {a : L} (h : g a = a) : a = 0 := by
    by_contra ha
    exact no ⟨a,ha,h⟩
  have existsI : ∃ i : ℕ, F.HasEigenvalue (ζ^i) := by
    obtain ⟨b,ev⟩ := F.exists_eigenvalue
    obtain ⟨j,_,rfl⟩ := index ev
    exact ⟨j,ev⟩
  let i := Nat.find existsI
  have ev : F.HasEigenvalue (ζ^i) := Nat.find_spec existsI
  obtain ⟨x,hx⟩ := ev.exists_hasEigenvector
  have gx : g x = ζ^i • x := hx.apply_eq_smul
  have hi : 0 < i := Nat.pos_of_ne_zero (fun z => hx.2 (vanish (by simpa [z] using gx)))
  let D := ad ℂ L x
  have nil : IsNilpotent D := by
    refine ⟨n,LinearMap.ext fun y => ?_⟩
    have mem : y ∈ ⨆ b, F.eigenspace b := by rw [ss.iSup_eigenspace_eq_top]; trivial
    change (D^n) y = 0
    refine Submodule.iSup_induction _ (motive := fun a => (D^n) a = 0) mem ?_ (map_zero _) ?_
    · intro b v hv
      by_cases z : v = 0
      · simp [z]
      have eb : F.HasEigenvalue b := Module.End.hasEigenvalue_of_hasEigenvector ⟨hv,z⟩
      obtain ⟨j,hj,rfl⟩ := index eb
      have shift (k : ℕ) : g ((D^k) v) = ζ^(j+k*i) • (D^k) v := by
        induction k with
        | zero => simpa using (show g v = ζ^j • v from Module.End.mem_eigenspace_iff.mp hv)
        | succ k ih =>
          rw [pow_succ',Module.End.mul_apply]
          change g ⁅x,(D^k) v⁆ = _ • ⁅x,(D^k) v⁆
          rw [g.map_lie,gx,ih,smul_lie,lie_smul,smul_smul,Nat.succ_mul,← add_assoc,
              pow_add ζ (j+k*i),mul_comm]
      obtain ⟨k,hk,r,hr,eq⟩ := wrap n i j hi hj
      apply VOA.pow_apply_eq_zero_of_le (N:=k) _ hk
      by_contra nz
      have t := shift k
      rw [eq,pow_add,primitive.pow_eq_one,one_mul] at t
      exact Nat.find_min existsI hr (Module.End.hasEigenvalue_of_hasEigenvector
        (x := (D^k) v) ⟨Module.End.mem_eigenspace_iff.mpr t,nz⟩)
    · intro a b ha hb; rw [map_add,ha,hb,add_zero]
  apply hx.2
  apply (IsKilling.killingForm_nondegenerate ℂ L).1
  intro y
  have mem : y ∈ ⨆ b, F.eigenspace b := by rw [ss.iSup_eigenspace_eq_top]; trivial
  refine Submodule.iSup_induction _ (motive := fun a => killingForm ℂ L x a = 0) mem ?_ (map_zero _) ?_
  · intro b v hv
    have gv : g v = b • v := Module.End.mem_eigenspace_iff.mp hv
    by_cases inv : ζ^i * b = 1
    · have br : ⁅x,v⁆ = 0 := vanish (by rw [g.map_lie,gx,gv,smul_lie,lie_smul,smul_smul,inv,one_smul])
      have comm : Commute D (ad ℂ L v) := by
        change D * _ = _ * D
        apply LinearMap.ext
        intro w
        change ⁅x,⁅v,w⁆⁆ = ⁅v,⁅x,w⁆⁆
        rw [leibniz_lie,br,zero_lie,zero_add]
      exact isNilpotent_iff_eq_zero.mp (LinearMap.isNilpotent_trace_of_isNilpotent
        (comm.isNilpotent_mul_right nil))
    · have eq := killingForm_of_equiv_apply g x v
      rw [gx,gv,map_smul (killingForm ℂ L),LinearMap.smul_apply,map_smul,smul_smul,smul_eq_mul] at eq
      exact (mul_eq_zero.mp (show (ζ^i*b-1) * killingForm ℂ L x v = 0 by
        rw [sub_mul,eq,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr inv)
  · intro a b ha hb; rw [map_add,ha,hb,add_zero]

open VOA
variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
variable {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}

noncomputable def currentAction (g : Aut V) : V.grading 1 ≃ₗ⁅ℂ⁆ V.grading 1 :=
  { GriessAut.autRestrict g 1 with
    map_lie' := fun {x y} => Subtype.ext (g.map_smul x 0 y) }

theorem current_power (g : Aut V) (n : ℕ) (x : V.grading 1) :
    (((currentAction g).toLieHom.toLinearMap^n) x : V.grading 1).val = (g^n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply]
    exact congrArg (fun v => g v) ih

theorem semisimple_survives {g : Aut V} (e : ExtendsFixed g W)
    (pos : 0 < orderOf g) (ss : LieAlgebra.IsSemisimple ℂ (V.grading 1))
    (nz : V.grading 1 ≠ ⊥) : W.grading 1 ≠ ⊥ := by
  have := V.finrank 1
  have nt := Submodule.nontrivial_iff_ne_bot.mpr nz
  have per : (currentAction g).toLieHom.toLinearMap ^ orderOf g = 1 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [current_power,pow_orderOf_eq_one]
    rfl
  obtain ⟨x,hx,hg⟩ := periodic_fixed (currentAction g) _ pos per
  exact fixed_survives e x.property (fun h => hx (Subtype.ext h)) (congrArg Subtype.val hg)

#print axioms semisimple_survives
#print axioms periodic_fixed
end MonsterRoute
