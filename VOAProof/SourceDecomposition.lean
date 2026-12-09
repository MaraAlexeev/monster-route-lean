import SourcePhases
import SourceTrace

/-! The actual eigenspace list gives the holomorphic source restriction
and the correct adjoint summand without any ordinary fusion inputs. -/
noncomputable section
namespace MonsterRoute.SourcePhases
open VOA VOA.VertexOperatorAlgebra Products Canonical Finset
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 6144
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {g : Aut V} {n : ℕ} [NeZero n]

theorem total (period : g^n = 1) (x : A) : ∑ j : ZMod n, avg g n (phase j) x = x := by
  let f := (∑ j : ZMod n, avg g n (phase j)) - LinearMap.id
  have h : LinearMap.ker f = ⊤ := by
    apply phases (NeZero.pos n) root period
    intro k y hy
    let i : ZMod n := k
    have e : phase i = Fractional.root n ^ k := by
      rw [phase,show i = (k : ZMod n) from rfl,ZMod.val_natCast,← pow_eq_pow_mod _ root.pow_eq_one]
    rw [← e] at hy
    rw [LinearMap.mem_ker]
    unfold f
    rw [LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.id_apply,sub_eq_zero]
    rw [sum_eq_single_of_mem i (mem_univ _),avg_self (NeZero.pos n) (nz i) hy]
    intro j _ ne
    exact avg_other (per j) (nz j) (per i) (fun t => ne (injective t.symm)) hy
  have z := LinearMap.mem_ker.mp (show x ∈ LinearMap.ker f by rw [h]; trivial)
  simpa only [f,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.id_apply,sub_eq_zero] using z

omit [NeZero n] in
private theorem graded (j : ZMod n) (w : ℂ) {x : A} (hx : x ∈ adjWeight V w) :
    avg g n (phase j) x ∈ adjWeight V w := by
  by_cases e : ∃ m : ℤ, (m : ℂ) = w
  · obtain ⟨m,rfl⟩ := e
    rw [adjWeight_cast] at hx ⊢
    rw [avg_val]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ ((ZhuTest.asInclusion (g^i)).grade m hx)
  rw [adjWeight_eq_bot V (not_exists.mp e),Submodule.mem_bot] at hx ⊢
  rw [hx,map_zero]

def decomposition (hv : V.IsSimple) (ord : orderOf g = n) :
    Three.SourceSum (Reflection.original g).j (family hv ord) := by
  have period : g^n = 1 := by rw [← ord,pow_orderOf_eq_one]
  exact
    { put := fun j => (space g j).carrier.subtype
      get := fun j => (avg g n (phase j)).codRestrict (space g j).carrier
        (fun x => avg_mem period (nz j) (per j) x)
      same := fun j x => Subtype.ext (avg_self (NeZero.pos n) (nz j) x.property)
      total := total period
      up := fun _ _ _ hx => hx
      down := fun j w _ hx => graded (g := g) j w hx
      act := fun _ _ _ _ => rfl }

theorem generator (hv : V.IsSimple) (ord : orderOf g = n) (x) :
    g ((decomposition hv ord).put 1 x) = Fractional.root n • (decomposition hv ord).put 1 x := by
  rw [← one]
  exact mem.mp x.property

theorem vacuum (hv : V.IsSimple) (ord : orderOf g = n) :
    Nonempty (ModuleEquiv (fixedTheory g) (family hv ord 0).isMod
      (adjointModule (fixedTheory g))) := by
  let I := Reflection.original g
  let f := I.j.f.codRestrict (space g (0 : ZMod n)).carrier (fun u => by
    change I.j.f u ∈ part g (phase (0 : ZMod n))
    rw [phase,ZMod.val_zero,pow_zero]
    exact fixed.mpr (I.fx u))
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ e => I.j.inj (congrArg (fun z : (space g (0 : ZMod n)).carrier => z.val) e),fun x => ?_⟩
    have m : x.val ∈ part g (phase (0 : ZMod n)) := x.property
    rw [phase,ZMod.val_zero,pow_zero] at m
    obtain ⟨u,h⟩ := (I.range _).mp (fixed.mp m)
    exact ⟨u,Subtype.ext h⟩
  have iso : ModuleEquiv (fixedTheory g) (adjointModule (fixedTheory g))
      (family hv ord 0).isMod :=
    ⟨LinearEquiv.ofBijective f bij,fun u k v => Subtype.ext (I.j.hom.map_smul u k v)⟩
  exact ⟨iso.symm⟩

#print axioms decomposition
#print axioms generator
#print axioms vacuum
end MonsterRoute.SourcePhases
