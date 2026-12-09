import PrimeAxis
import OneTurn
import PullTwist

/-! A single occurrence of an ordinary simple in a twisted row suffices.
The implementing operator is produced from uniqueness of the twist.
No multiplicity, phase numbering or equivariance is imposed on that
occurrence. The implementing operator may choose a different copy. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA Products Fractional Module
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {X F : Obj} {g : Aut X.V} {n i : ℕ}
    (I : FixedCopy F.V g) (s : Sample (g^i) n) (M : LWModule F.V)

/-- The ordinary intertwining maps into the restriction of the twist. -/
def intoTwist : Submodule ℂ (M.carrier →ₗ[ℂ] s.carrier) where
  carrier := {f | ∀ u k v, f (mode (M.isMod.YM u) k v) =
    s.twist.YM (I.j.f u) ((n:ℤ)*k) (f v)}
  zero_mem' := by simp
  add_mem' := by
    intro f h a b u k v
    simp only [LinearMap.add_apply,a u k v,b u k v,map_add]
  smul_mem' := by
    intro c f h u k v
    simp only [LinearMap.smul_apply,h u k v,map_smul]

namespace intoTwist
variable {I s M}

theorem act (f : intoTwist I s M) (u k v) : f.val (mode (M.isMod.YM u) k v) =
    s.twist.YM (I.j.f u) ((n:ℤ)*k) (f.val v) := f.property _ _ _

theorem grade (f : intoTwist I s M) {w v} (h : v ∈ M.isMod.weight w) :
    f.val v ∈ s.twist.weight w := by
  rw [weight_iff]
  have a := intoTwist.act f F.V.conformalVector 1 v
  rw [I.j.conformal,Int.mul_one,M.isMod.L0_weight _ _ h,map_smul] at a
  exact a.symm

theorem injective (f : intoTwist I s M) (ir : M.isMod.IsIrreducible) (ne : f ≠ 0) :
    Function.Injective f.val := by
  let K : WeakModule.Submodule' M.isMod.toWeakModule :=
    { carrier := LinearMap.ker f.val
      act_mem := by
        intro u k v h
        exact (intoTwist.act f u k v).trans (by rw [show f.val v = 0 from h,map_zero]) }
  apply LinearMap.ker_eq_bot.mp
  refine ((ir.2 K).resolve_right fun e => ne (Subtype.ext (LinearMap.ext fun v => ?_)))
  exact (show v ∈ K.carrier from e.ge trivial)

theorem finite (I : FixedCopy F.V g) (s : Sample (g^i) n) (ir : M.isMod.IsIrreducible) :
    FiniteDimensional ℂ (intoTwist I s M) := by
  obtain ⟨v,h,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot M.realized
  let ev : intoTwist I s M →ₗ[ℂ] s.twist.weight M.h :=
    { toFun := fun f => ⟨f.val v,intoTwist.grade f h⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let _ := s.twist.finrank M.h
  apply FiniteDimensional.of_injective ev
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro f hf
  by_contra ne
  have nz : f ≠ 0 := fun e => ne e
  exact nv (intoTwist.injective f ir nz ((congrArg Subtype.val (LinearMap.mem_ker.mp hf)).trans (map_zero f.val).symm))

end intoTwist

theorem implementer (hx : Good X) (pn : 0 < n) (per : g^n = 1) :
    ∃ r : End ℂ s.carrier, Function.Injective r ∧
      ∀ u k x, r (s.twist.YM u k x) = s.twist.YM (g u) k (r x) := by
  let j : Inclusion X.V X.V :=
    ⟨g.toLinearEquiv.toLinearMap,g.toLinearEquiv.injective,
      ⟨g.map_vacuum,g.map_smul'⟩,g.map_omega⟩
  have comm (u) : (g^i) (j.f u) = j.f ((g^i) u) := by
    change (g^i) (g u) = g ((g^i) u)
    rw [← Aut.mul_apply,← Aut.mul_apply,← pow_succ,← pow_succ']
  let T := DoubleCover.pull j comm s.twist
  have ir (S : Submodule ℂ s.carrier)
      (h : ∀ u k x, x ∈ S → T.YM u k x ∈ S) : S = ⊥ ∨ S = ⊤ := by
    apply s.simple S
    intro u k x m
    obtain ⟨v,rfl⟩ := g.toLinearEquiv.surjective u
    exact h v k x m
  let t : Sample (g^i) n :=
    { carrier := s.carrier, twist := T, simple := ir, w := s.w,
      low := s.low, x := s.x, mem := s.mem, ne := s.ne }
  have p : (g^i)^n = 1 := by rw [← pow_mul,mul_comm,pow_mul,per,one_pow]
  obtain ⟨f,h⟩ := one_twist hx pn p s t
  exact ⟨f.toLinearMap,f.injective,h⟩


/-- Diagonalize on the finite map space, even when a priori several
copies of this same simple could occur in the restriction. -/
theorem intoTwist.eigenmap
    (a : End ℂ s.carrier)
    (act : ∀ u k x, a (s.twist.YM u k x) = s.twist.YM (g u) k (a x))
    (ir : M.isMod.IsIrreducible) (live : ∃ f : intoTwist I s M, f ≠ 0) :
    ∃ (c : ℂ) (f : intoTwist I s M), f ≠ 0 ∧ ∀ v, a (f.val v) = c • f.val v := by
  let P := intoTwist I s M
  let R : End ℂ P :=
    { toFun := fun f => ⟨a.comp f.val,by
        intro u k v
        rw [LinearMap.comp_apply,intoTwist.act f,act,I.fx,LinearMap.comp_apply]⟩
      map_add' := fun _ _ => Subtype.ext (LinearMap.ext fun _ => map_add a _ _)
      map_smul' := fun _ _ => Subtype.ext (LinearMap.ext fun _ => map_smul a _ _) }
  obtain ⟨b,bn⟩ := live
  let _ : Nontrivial P := ⟨⟨b,0,bn⟩⟩
  let _ : FiniteDimensional ℂ P := intoTwist.finite I s ir
  obtain ⟨c,ev⟩ := R.exists_eigenvalue
  obtain ⟨f,h,nf⟩ := ev.exists_hasEigenvector
  have eq (v) : a (f.val v) = c • f.val v :=
    LinearMap.congr_fun (congrArg Subtype.val (End.mem_eigenspace_iff.mp h)) v
  exact ⟨c,f,nf,eq⟩

theorem normalized (hx : Good X) (pn : 0 < n) (per : g^n = 1)
    (ir : M.isMod.IsIrreducible) (live : ∃ f : intoTwist I s M, f ≠ 0) :
    ∃ (r : End ℂ s.carrier) (f : intoTwist I s M), Function.Injective f.val ∧
      (∀ u k x, r (s.twist.YM u k x) = s.twist.YM (g u) k (r x)) ∧
      ∀ v, r (f.val v) = f.val v := by
  obtain ⟨a,inj,act⟩ := implementer s hx pn per
  obtain ⟨c,f,nf,eq⟩ := intoTwist.eigenmap I s M a act ir live
  have ne : c ≠ 0 := by
    intro z
    apply nf
    refine Subtype.ext (LinearMap.ext fun v => inj ?_)
    change a (f.val v) = a 0
    rw [eq,z,zero_smul,map_zero]
  exact ⟨c⁻¹ • a,f,intoTwist.injective f ir nf,
    fun u k x => by simp only [LinearMap.smul_apply,act,map_smul],
    fun v => by rw [LinearMap.smul_apply,eq,inv_smul_smul₀ ne]⟩

#print axioms normalized
end MonsterRoute.Canonical.Subdivision
