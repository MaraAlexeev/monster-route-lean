import ProbePassage

/-! Necessity of the numerical forecasts, relation tests and marked
terminal values, even without simplicity. -/
noncomputable section
namespace MonsterRoute.Fractional.Column
open VOA Module
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M I : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} (P : Probes I M)
    (T : TwistedModule g 2 M)

def observed : Responses P A where
  value := fun u k x i => P.p i (T.YM u k x)
  add_u := by intros;simp
  mul_u := by intros;simp
  add_x := by intros;simp
  mul_x := by intros;simp
  target := fun u k x => Submodule.span ℂ {T.YM u k x}
  finite := fun _ _ _ => by infer_instance
  fits := fun u k x => fits_of_vector _ (⟨T.YM u k x,Submodule.subset_span rfl⟩ :
    Submodule.span ℂ {T.YM u k x})

theorem observed_field : (observed P T).field = T.YM := by
  apply LinearMap.ext
  intro u
  funext k
  apply LinearMap.ext
  intro x
  exact P.ext (fun i => (observed P T).single u k x i)

namespace Table
variable {P} (B : Table g P)

def marked_unit : Prop :=
  ∀ i, ∃ t, B.w t = V.vacuum ∧ B.m t = -2 ∧ B.B t = B.B i

theorem predicts_observed (h : B.agrees T) : B.predicts (observed P T) := by
  intro v q x i
  obtain ⟨a,ha⟩ := T.truncation (B.w i) x
  obtain ⟨b,hb⟩ := T.truncation v x
  exact ⟨max 0 (a-B.m i),b,fun d hd c hc => B.forced h v q x i d c
    (fun m l => ha m (by omega)) (fun m l => hb m (by omega))⟩

theorem evaluated_observed (marks : B.marked_unit) (h : B.agrees T) :
    B.Evaluated (observed P T) := by
  refine ⟨B.predicts_observed T h,fun i => ?_⟩
  obtain ⟨t,w,m,e⟩ := marks i
  refine ⟨t,w,m,e,fun u k x => ?_⟩
  obtain ⟨f,hf⟩ := h t
  change P.p t (T.YM u k x) = _
  rw [← B.marked t,hf,w,m,T.vacuum_YM,← e,hf]
  norm_num

#print axioms evaluated_observed
end Table
end MonsterRoute.Fractional.Column
