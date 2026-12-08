import PullTwist
import Orbifolds

/-! Moving a cyclic construction across an isomorphism of its source.
This includes the lift and rotation law for every non-generating power. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA DoubleCover
set_option maxHeartbeats 750000
variable {A B D : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup D] [Module ℂ D] {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
  {U : VertexOperatorAlgebra D} {g : Aut V} {k : Aut W} {n : ℕ}

theorem pull_cyclic (j : Inclusion W V) (bij : Function.Bijective j.f)
    (h : ∀ x, g (j.f x) = j.f (k x)) (ord : orderOf k = n)
    {e : ExtendsFixed g U} (cy : Cyclic n e) : Cyclic n (e.comp (restrict j h)) := by
  obtain ⟨p,_,z,ξ,pr,oz,fix,sec⟩ := cy
  refine ⟨p,ord,z,ξ,pr,oz,fun x => ?_,fun i hi lt => ?_⟩
  · rw [fix]
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨v,rfl⟩ := restrict_surj j h bij u
      exact ⟨v,rfl⟩
    · rintro ⟨u,rfl⟩
      exact ⟨(restrict j h).f u,rfl⟩
  have powers (a : ℕ) (x) : (g^a) (j.f x) = j.f ((k^a) x) := by
    induction a with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ a ih => rw [pow_succ',pow_succ',Aut.mul_apply,Aut.mul_apply,ih,h]
  obtain ⟨M,add,modC,T,f,simple,wt,act,sign,inj,ne,ran,sel⟩ := sec i hi lt
  refine ⟨M,add,modC,pull j (powers i) T,f,?_,wt,?_,sign,inj,ne,ran,sel.1,?_⟩
  · intro S closed
    apply simple
    intro u l x hx
    obtain ⟨v,rfl⟩ := bij.2 u
    exact closed v l x hx
  · intro u l x
    have t := act ((restrict j h).f u) l x
    rw [restrict_val] at t
    exact t
  · intro nc
    obtain ⟨r,o,eq,w,fix⟩ := sel.2 nc
    refine ⟨r,o,?_,w,fix⟩
    intro u l x
    have t := eq (j.f u) l x
    rw [h] at t
    exact t

theorem move_forward (j : Inclusion V W) (bij : Function.Bijective j.f)
    (h : ∀ x, j.f (g x) = k (j.f x)) (ord : orderOf k = n)
    {e : ExtendsFixed g U} (cy : Cyclic n e) : ∃ a : ExtendsFixed k U, Cyclic n a := by
  have r (x) : j.f ((j.inverse bij).f x) = x := (LinearEquiv.ofBijective j.f bij).apply_symm_apply x
  have t (x) : g ((j.inverse bij).f x) = (j.inverse bij).f (k x) := j.inj (by rw [h,r,r])
  exact ⟨_,pull_cyclic _ (j.inverse_bijective bij) t ord cy⟩

/-- The graph can be tested with a prescribed representative on the source side. -/
theorem concrete_source {X : Obj} {y} (s : Edge (point X) n y) :
    ∃ Y, Good Y ∧ point Y = y ∧ ∃ (k : Aut X.V) (e : ExtendsFixed k Y.V), Cyclic n e := by
  obtain ⟨Z,Y,_,hy,hz,eq,g,e,cy⟩ := s
  obtain ⟨j,bij⟩ := same.mp hz
  exact ⟨Y,hy,eq,j.push bij g,move_forward j bij (fun x => (j.push_apply bij g x).symm)
    ((j.push_order bij g).trans cy.2.1) cy⟩

#print axioms pull_cyclic
#print axioms concrete_source
end MonsterRoute.Canonical
