import Reduction
import Transport
import VOA.Modules.StronglyRational
import VOA.Modules.Rationality

/-! The ambient space consists of conformal VOA isomorphism classes.
The actual family is its strongly rational holomorphic subspace.
Working in the ambient space lets us state membership problems for
named examples without assuming their solutions. -/
noncomputable section
namespace MonsterRoute
open VOA
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}

def Inclusion.inverse (j : Inclusion V W) (h : Function.Bijective j.f) : Inclusion W V := by
  let b := LinearEquiv.ofBijective j.f h
  have eq (x) : j.f (b.symm x) = x := b.apply_symm_apply _
  refine ⟨b.symm.toLinearMap,b.symm.injective,⟨j.inj ?_,fun x n y => j.inj ?_⟩,j.inj ?_⟩
  · exact (eq _).trans j.hom.map_vacuum.symm
  · change j.f (b.symm _) = j.f (V.smul (b.symm x) n (b.symm y))
    rw [eq,j.hom.map_smul,eq,eq]
  · exact (eq _).trans j.conformal.symm

theorem Inclusion.inverse_bijective (j : Inclusion V W) (h : Function.Bijective j.f) :
    Function.Bijective (j.inverse h).f := (LinearEquiv.ofBijective j.f h).symm.bijective

def Inclusion.autEquiv (j : Inclusion V W) (h : Function.Bijective j.f) : Aut V ≃* Aut W := by
  apply MulEquiv.ofBijective (j.pushHom h)
  let k := j.inverse h
  have t (x) : k.f (j.f x) = x := (LinearEquiv.ofBijective j.f h).symm_apply_apply x
  have u (x) : j.f (k.f x) = x := (LinearEquiv.ofBijective j.f h).apply_symm_apply x
  constructor
  · intro a b e
    apply Aut.ext
    apply LinearEquiv.ext
    intro x
    apply j.inj
    rw [← j.push_apply h,← j.push_apply h b]
    exact congrArg (fun z : Aut W => z (j.f x)) e
  · intro z
    refine ⟨k.push (j.inverse_bijective h) z,?_⟩
    apply Aut.ext
    apply LinearEquiv.ext
    intro x
    change j.push h _ x = z x
    conv_lhs => rw [← u x]
    rw [j.push_apply,k.push_apply,u]

/-- Conjugating the generator transports its entire fixed algebra. -/
def Inclusion.onFixed (j : Inclusion V W) (h : Function.Bijective j.f) (g : Aut V) :
    ExtendsFixed g (orbifoldVOA (Subgroup.zpowers (j.push h g))) :=
  (forgetFixed (j.push h g)).factor (j.comp (forgetFixed g)) (by
    intro x
    have eq : g x.val = x.val := x.property _ (Subgroup.mem_zpowers _)
    exact ⟨⟨j.f x.val,fixed_mem _ ((j.push_apply h g _).trans (congrArg j.f eq))⟩,rfl⟩)

/-- Restrict the inverse map to the fixed algebra of the transported generator. -/
def Inclusion.backFixed (j : Inclusion V W) (h : Function.Bijective j.f) (g : Aut V) :
    ExtendsFixed (j.push h g) (orbifoldVOA (Subgroup.zpowers g)) :=
  (forgetFixed g).factor ((j.inverse h).comp (forgetFixed (j.push h g))) (by
    intro x
    have eq : j.push h g x.val = x.val := x.property _ (Subgroup.mem_zpowers _)
    let y := (j.inverse h).f x.val
    have t : j.f y = x.val := (LinearEquiv.ofBijective j.f h).apply_symm_apply _
    have fix : g y = y := j.inj (by rw [← j.push_apply h,t,eq])
    exact ⟨⟨y,fixed_mem _ fix⟩,rfl⟩)

namespace Canonical

def Iso (X Y : Obj) : Prop := ∃ j : Inclusion X.V Y.V, Function.Bijective j.f

theorem Iso.refl (X) : Iso X X :=
  ⟨⟨LinearMap.id,Function.injective_id,⟨rfl,fun _ _ _ => rfl⟩,rfl⟩,Function.bijective_id⟩

theorem Iso.symm {X Y} : Iso X Y → Iso Y X := by
  rintro ⟨j,h⟩
  exact ⟨j.inverse h,j.inverse_bijective h⟩

theorem Iso.trans {X Y Z} : Iso X Y → Iso Y Z → Iso X Z := by
  rintro ⟨i,h⟩ ⟨j,k⟩
  exact ⟨j.comp i,k.comp h⟩

def isoSetoid : Setoid Obj := ⟨Iso,⟨Iso.refl,Iso.symm,Iso.trans⟩⟩
abbrev Point := Quotient isoSetoid
def point (X : Obj) : Point := Quotient.mk isoSetoid X

theorem same {X Y} : point X = point Y ↔ Iso X Y := ⟨Quotient.exact,fun h => Quotient.sound (s := isoSetoid) h⟩

/-- The CFT grading and one-dimensional vacuum line are part of the
LeanVOA package once the vacuum is nonzero. There is no label parameter,
charge cutoff, list of approved examples, or assumption of uniqueness. -/
def Good (X : Obj) : Prop :=
  X.V.vacuum ≠ 0 ∧ StronglyRational X.V ∧ Holomorphic X.V

def Member (x : Point) : Prop := ∃ X, Good X ∧ point X = x
abbrev Theory := {x : Point // Member x}

def theory (X : Obj) (h : Good X) : Theory := ⟨point X,X,h,rfl⟩

theorem theory_eq {X Y} (h : Good X) (k : Good Y) :
    theory X h = theory Y k ↔ Iso X Y := by
  exact ⟨fun e => same.mp (congrArg Subtype.val e),fun e => Subtype.ext (same.mpr e)⟩

theorem exhaustive (t : Theory) : ∃ X h, theory X h = t := by
  obtain ⟨X,h,e⟩ := t.property
  exact ⟨X,h,Subtype.ext e⟩

variable {X Y : Obj}

theorem Iso.charge (h : Iso X Y) (nz : Y.V.vacuum ≠ 0) :
    X.V.centralCharge = Y.V.centralCharge := by
  obtain ⟨j,_⟩ := h
  exact (j.charge nz).symm

theorem Iso.quiet (h : Iso X Y) (q : X.quiet) : Y.quiet := by
  obtain ⟨j,b⟩ := h
  apply le_bot_iff.mp
  intro y hy
  have m := (j.inverse b).grade 1 hy
  rw [show X.V.grading 1 = ⊥ from q,Submodule.mem_bot] at m
  rw [Submodule.mem_bot]
  exact ((j.inverse b).inj (m.trans (map_zero _).symm))

theorem Iso.finite (h : Iso X Y) (f : X.fin) : Y.fin := by
  obtain ⟨j,b⟩ := h
  let : Finite (Aut X.V) := f
  exact Finite.of_injective _ (j.autEquiv b).symm.injective

theorem Iso.group (h : Iso X Y) {G : Type} [Group G] (t : X.groupIs G) : Y.groupIs G := by
  obtain ⟨j,b⟩ := h
  obtain ⟨u⟩ := t
  exact ⟨u.trans (j.autEquiv b)⟩

def Quiet (x : Point) := ∃ X, point X = x ∧ X.quiet
def FinSym (x : Point) := ∃ X, point X = x ∧ X.fin
def HasGroup (x : Point) (G : Type) [Group G] := ∃ X, point X = x ∧ X.groupIs G

theorem quiet_iff : Quiet (point X) ↔ X.quiet := by
  exact ⟨fun ⟨_,e,q⟩ => (same.mp e).quiet q,fun q => ⟨X,rfl,q⟩⟩

theorem finite_iff : FinSym (point X) ↔ X.fin := by
  exact ⟨fun ⟨_,e,f⟩ => (same.mp e).finite f,fun f => ⟨X,rfl,f⟩⟩

theorem group_iff {G : Type} [Group G] : HasGroup (point X) G ↔ X.groupIs G := by
  exact ⟨fun ⟨_,e,t⟩ => (same.mp e).group t,fun t => ⟨X,rfl,t⟩⟩

#print axioms theory_eq
#print axioms exhaustive
#print axioms group_iff
end Canonical
end MonsterRoute
