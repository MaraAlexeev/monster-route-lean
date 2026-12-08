import SimpleBottom

/-! Keep a homogeneous vector in a simple subquotient of any half-twist.
The bottom is found after quotienting, so the ambient weights may be negative. -/
noncomputable section
namespace MonsterRoute.Fractional.Column
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {T : TwistedModule g 2 M}


theorem simple_sample_free (per : g^2 = 1) (x : M) (nx : x ≠ 0) (gen : Generates T x) :
    ∃ (s : Sample g 2) (q : M →ₗ[ℂ] s.carrier), q x ≠ 0 ∧
      (∀ u k y, q (T.YM u k y) = s.twist.YM u k (q y)) ∧
      ∀ a y, y ∈ T.weight a → q y ∈ s.twist.weight a := by
  obtain ⟨S,h,out,max⟩ := maximal_avoiding (T := T) x nx
  have nonzero : S.mkQ x ≠ 0 := fun e => out
    (by rw [← Submodule.ker_mkQ S]; exact LinearMap.mem_ker.mpr e)
  obtain ⟨a,lo,live⟩ := simple_bottom (quotient h) (by decide) per (quotient_simple x gen h max) (S.mkQ x) nonzero
  obtain ⟨y,hy,ny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
  let s : Sample g 2 := {
    carrier := M ⧸ S
    twist := quotient h
    simple := quotient_simple x gen h max
    w := a, low := lo, x := y, mem := hy, ne := ny }
  exact ⟨s,S.mkQ,nonzero,fun _ _ _ => rfl,fun _ y m => ⟨y,m,rfl⟩⟩

theorem retain_free (per : g^2 = 1) {x : M} {a}
    (hx : x ∈ T.weight a) (nx : x ≠ 0) :
    ∃ (s : Sample g 2) (q : orbit T x →ₗ[ℂ] s.carrier), q ⟨x,start x⟩ ≠ 0 ∧
      ∀ u k y, q (inside (closed x) u k y) = s.twist.YM u k (q y) := by
  let S := orbit T x
  let W := restrict (closed x) (graded per hx)
  let y : S := ⟨x,start x⟩
  have gen : Generates W y := by
    intro U st m
    have inv : stable T (U.map S.subtype) := by
      rintro u k _ ⟨z,hz,rfl⟩
      exact ⟨W.YM u k z,st _ _ _ hz,rfl⟩
    have le := minimal inv (show x ∈ U.map S.subtype from ⟨y,m,rfl⟩)
    exact eq_top_iff.mpr (fun z _ => by
      obtain ⟨t,ht,e⟩ := le z.property
      exact (S.subtype_injective e) ▸ ht)
  obtain ⟨s,q,live,eq,_⟩ := simple_sample_free per y (fun e => nx (congrArg Subtype.val e)) gen
  exact ⟨s,q,live,eq⟩

#print axioms retain_free
end MonsterRoute.Fractional.Column
