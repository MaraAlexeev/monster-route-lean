import HalfRead
import TwiningRows
import ChargedCopies

/-! One ordinary map into either twist of Leech suffices when a quiet
theory contains Leech plus. The trivial twist is ruled out by currents. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Products Fractional
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {Y : Obj} {z : Aut Y.V} (I : FixedCopy leechVOAPlus z)

def AdmitsHalf : Prop :=
  ∃ g : Aut leechVOA, (g = 1 ∨ g = leechTheta) ∧
    ∃ (M : Type) (_a : AddCommGroup M) (_m : @Module ℂ M _ _a.toAddCommMonoid)
      (T : TwistedModule g 2 M),
      Nonempty (HalfRead (X:=pack leechVOA) I (forgetFixed leechTheta) T)

private theorem ordinary_read (s : Sample (1 : Aut leechVOA) 2) :
    ∃ f : s.carrier →ₗ[ℂ] (pack leechVOA).A, Function.Injective f ∧
      ∀ u k x, f (s.twist.YM u (2*k) x) = leechVOA.smul u k (f x) := by
  let t : Sample (1 : Aut leechVOA) 1 :=
    { carrier := s.carrier
      twist := shrink s.twist (by decide) (by decide : 0 < 2) rfl
      simple := shrink_simple s.twist (by decide) (by decide : 0 < 2) rfl (by simp) s.simple
      w := s.w, low := s.low, x := s.x, mem := s.mem, ne := s.ne }
  obtain ⟨f,h⟩ := one_twist leech_good (by decide) (by simp) t (Heat.Twining.ordinary leech_good.2.1)
  exact ⟨f.toLinearMap,f.injective,fun u k x => h u k x⟩

theorem identify_half (hy : Good Y) (quiet : Y.quiet) (per : z^2 = 1) (read : AdmitsHalf I) :
    point Y = moonPoint := by
  obtain ⟨g,t,M,_,_,T,⟨P⟩⟩ := read
  have sq : leechTheta^2 = 1 := by rw [← inversion_cyclic.2.1,pow_orderOf_eq_one]
  obtain ⟨s,⟨Q⟩⟩ := P.extract hy.2.1.simple per (by rcases t with rfl|rfl;exact one_pow _;exact sq)
  obtain ⟨x,m,nx⟩ := Q.live
  rcases t with rfl|rfl
  · obtain ⟨f,inj,h⟩ := ordinary_read s
    let J := Reflection.original leechTheta
    have e : point Y = leechPoint := by
      apply identify_partial (X:=pack leechVOA) (w:=leechTheta) (I:=I) (J:=J) hy leech_good per sq
      refine ⟨f.comp Q.f,fun u i y _ => ?_,x,m,fun e => nx (inj (e.trans (map_zero f).symm))⟩
      rw [LinearMap.comp_apply,Q.act]
      exact h u.val i (Q.f y)
    exact (not_quiet_leech (e ▸ quiet_iff.mpr quiet)).elim
  obtain ⟨w,_,_,ow,fix,_⟩ := inversion_cyclic.2.2
  let J : FixedCopy leechVOAPlus w := ⟨inversionEmbedding,fix⟩
  obtain ⟨f,inj,h⟩ := insert_sample (Y:=pack VnatVOA) leech_good inversion_cyclic s
  apply identify_partial (X:=pack VnatVOA) (w:=w) (I:=I) (J:=J) hy moon_good per (by rw [← ow,pow_orderOf_eq_one])
  refine ⟨f.comp Q.f,fun u i y _ => ?_,x,m,fun e => nx (inj _ (Q.into x) e)⟩
  rw [LinearMap.comp_apply,Q.act]
  exact h u i _ (Q.into y)

#print axioms identify_half
end MonsterRoute.Canonical
