import CircleSummands

/-! Construct the ambient VOA and perform the exchange starting with
projective fields. The ambient VOA needs neither a rationality proof
nor a holomorphicity proof. Only the original and proposed destination
use strong rationality, in the last application of cyclic rigidity. -/
noncomputable section
namespace MonsterRoute.Gluing
open VOA Module
set_option maxHeartbeats 800000
variable {G A : Type} [AddCommGroup G] [Fintype G] [AddCommGroup A] [Module ℂ A]
open VOA.VertexOperatorAlgebra Reflection Fractional Canonical Products
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {B : Type} [AddCommGroup B] [Module ℂ B] {V : VertexOperatorAlgebra B}
  {g : Aut V} {s : Sample g (orderOf g)} {D : Fields G A} {C : Conformal D}

namespace Summands
variable (T : Summands C s) (S : D.P.Solution)

theorem root_pair (q : V.grading 1 = ⊥) (pos : 0 < orderOf g)
    (fricke : s.w = 1-1/(orderOf g:ℂ)) :
    ∃ r : Roots (C.build S), r.h = T.h.val ∧ r.k = T.k.val := by
  let W := C.build S
  let h : W.grading 1 := T.h
  let k : W.grading 1 := T.k
  let f : W.grading 1 := T.opposite
  have nz : W.smul (T.ground s.x) 1 f ≠ 0 := by
    obtain ⟨i,j,hi,hj⟩ := T.homogeneous
    change D.corrected S (T.ground s.x) (-1-1) T.opposite ≠ 0
    rw [D.product S i j _ _ hi hj]
    exact smul_ne_zero (scalar_ne _) T.pair
  have ne : T.ground s.x ≠ 0 := by
    intro z
    exact nz (by rw [z,W.smul_zero_left])
  obtain ⟨b,stress⟩ := T.stress
  have eq : (T.core S).put (fixedTheory g).conformalVector = W.conformalVector -
      (1/(4*(orderOf g:ℂ))) • W.smul h (-1) h - b • W.smul k (-1) k := by
    rw [unchanged S _ T.h0,unchanged S _ T.k0]
    exact stress
  have low : W.smul ((T.core S).put (fixedTheory g).conformalVector) 1 (T.ground s.x) =
      (1-1/(orderOf g:ℂ)) • T.ground s.x := by
    change (C.build S).smul (T.put (fixedTheory g).conformalVector) 1 (T.ground s.x) = _
    rw [unchanged S _ (T.neutral _),← T.energy,s.twist.L0_weight _ _ s.mem,map_smul,fricke]
  obtain ⟨e,ev,_,he,ke⟩ := (T.core S).fricke_current pos eq ne
    ((T.highest S _ _ _).mpr T.charge) low
  have comm : ⁅h,k⁆ = 0 := Subtype.ext ((unchanged S _ T.h0 0 k).trans T.commute)
  have cross : W.smul h 1 k = 0 := (unchanged S _ T.h0 1 k).trans T.cross
  have hh : W.smul h 1 h ≠ 0 := by rw [unchanged S _ T.h0]; exact T.hh
  have kk : W.smul k 1 k ≠ 0 := by rw [unchanged S _ T.k0]; exact T.kk
  have hf : ⁅h,f⁆ = (-2:ℂ) • f := Subtype.ext ((unchanged S _ T.h0 0 f).trans T.minus)
  have kf : ⁅k,f⁆ = 0 := Subtype.ext ((unchanged S _ T.k0 0 f).trans T.zero)
  let p : Plane W := ⟨h,k,e,f,he,hf,ke,kf,(T.core S).plane (fixed_quiet q) comm cross hh kk,
    cross,kk,by rw [ev]; exact nz⟩
  exact p.roots

include T in
theorem auxiliary {π : Grid →+ G} (L : Periods π) (iso : ∀ x, D.P.O x x = 0)
    (q : V.grading 1 = ⊥) (pos : 0 < orderOf g) (fricke : s.w = 1-1/(orderOf g:ℂ))
    {Y : Obj} (use : usesFirst s.twist Y) : Auxiliary s := by
  obtain ⟨sol⟩ := D.P.normalize L iso
  exact (T.copies sol).from_roots T.primitive (T.root_pair sol q pos fricke) use

include T in
theorem destination {π : Grid →+ G} (L : Periods π) (iso : ∀ x, D.P.O x x = 0)
    (q : V.grading 1 = ⊥) (pos : 0 < orderOf g) (fricke : s.w = 1-1/(orderOf g:ℂ))
    {Y : Obj} (use : usesFirst s.twist Y) (hy : StronglyRational Y.V)
    (hv : StronglyRational V) : ∃ j : Inclusion Y.V V, Function.Bijective j.f := by
  have fit := fits_of_auxiliary (T.auxiliary L iso q pos fricke use)
  obtain ⟨_,_,⟨p⟩⟩ := use
  exact p.identify hy hv fit

end Summands
#print axioms Summands.root_pair
#print axioms Summands.auxiliary
#print axioms Summands.destination
end MonsterRoute.Gluing
