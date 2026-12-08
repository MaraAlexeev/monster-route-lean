import ColumnTensor
import RestrictArrow

/-! Matching the acting axis to the old eigenspaces fixes every
projection and every twisting phase. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.PowerSectors.Desc.ReturnGrid
open VOA VOA.VertexOperatorAlgebra Products Fractional Canonical OppositeTensor
open Fractional.Recovery
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {n : ℕ} [NeZero n] {e : ExtendsFixed g W} {j : Fin n}
    {T : ReturnGrid e n}
    {C : Type 1} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] [Balanced C]
    {P : Phases C (Fin n)} {p : P.Onto} {R : Realization (fixedTheory g) C}

structure OldAxis (T : ReturnGrid e n) (L : Phases.Axis P p R W) : Prop where
  label : ∀ i x, L.split.put i x ∈ part T.z (T.a^i.val)
  unit : ∀ u, L.split.put 0 (L.base u) = e.f u

variable (T)

omit [NeZero n] in
theorem root_add (i k : Fin n) : T.a^(i+k).val = T.a^i.val * T.a^k.val := by
  change T.a^((i.val+k.val)%n) = _
  rw [← pow_eq_pow_mod _ T.pr.pow_eq_one,pow_add]

theorem root_neg (i : Fin n) : T.a^(-i).val = (T.a^i.val)⁻¹ := by
  apply mul_right_cancel₀ (T.nz i)
  rw [← T.root_add,neg_add_cancel,Fin.val_zero,pow_zero,inv_mul_cancel₀ (T.nz i)]

variable {T} {L : Phases.Axis P p R W} (O : OldAxis T L)

namespace OldAxis
include O

theorem project (i : Fin n) (v : B) :
    avg T.z n (T.a^i.val) v = L.split.put i (L.split.get i v) := by
  nth_rw 1 [← L.split.total v]
  rw [map_sum,Finset.sum_eq_single i,avg_self T.pos (T.nz i) (O.label _ _)]
  · intro k _ ne
    have h : T.a^k.val ≠ T.a^i.val :=
      fun e => ne (Fin.ext (T.pr.pow_inj k.isLt i.isLt e))
    exact avg_other (T.root_eq i) (T.nz i) (T.root_eq k) h (O.label _ _)
  · simp

theorem onto : Function.Surjective L.base := by
  intro x
  obtain ⟨u,h⟩ := (T.fx _).mp (fixed.mp (by simpa using O.label 0 x))
  exact ⟨u,(Function.LeftInverse.injective (L.split.same 0)) ((O.unit u).trans h)⟩

theorem respects (i : Fin n) :
    Channels.Respects (P.row p R i).isMod (along e) (L.split.put i) := by
  intro u k v
  have h : P.mul 0 i i (zero_add _) = (P.one.inv ▷ P.obj i) ≫ (λ_ _).hom := by
    rw [← P.left,← Category.assoc,← comp_whiskerRight,Iso.inv_hom_id,id_whiskerRight,
      Category.id_comp]
  have t := L.mul 0 i i (zero_add _) (L.base u) v k
  rw [O.unit,Phases.field,h] at t
  exact (congrArg (L.split.put i) (L.left (P.invertible p i) u k v)).symm.trans t.symm

theorem projects_power (i : Fin n) (v : B) (k : ℕ) :
    L.split.get i ((T.z^k) v) = (T.a^i.val)^k • L.split.get i v := by
  nth_rw 1 [← L.split.total v]
  rw [map_sum,map_sum,Finset.sum_eq_single i,power (O.label i _),map_smul,L.split.same]
  · intro r _ ne
    rw [power (O.label r _),map_smul,L.split.off i r ne.symm,smul_zero]
  · simp

end OldAxis

namespace Column
variable (K : T.Column j)

def charge (i : Fin n) := ((T.a^i.val)^K.c)⁻¹

theorem charge_add (i k : Fin n) : K.charge (i+k) = K.charge i * K.charge k := by
  rw [charge,T.root_add,mul_pow,mul_inv,charge,charge]

omit [NeZero n] in
theorem sign (m : ℕ) : Channels.phase (-(m:ℂ)/n) = (Fractional.root n ^ m)⁻¹ := by
  rw [Channels.phase,Fractional.root,← Complex.exp_nat_mul,← Complex.exp_neg]
  congr 1
  ring

include O in
theorem aligned (l : ℕ) (v) (h : v ∈ (T.z^K.c).twistedEigenspace n l)
    (i : Fin n) (ne : L.split.get i v ≠ 0) :
    K.charge i = Channels.phase (-(l:ℂ)/n) := by
  rw [← Fractional.phase_eq,mem] at h
  have t := O.projects_power i v K.c
  rw [h,map_smul] at t
  rw [charge,sign]
  exact congrArg Inv.inv (smul_left_injective ℂ ne t).symm

include O in
theorem phase_num (i : Fin n) (x : (P.row p R i).carrier) (y : T.cell j (-i))
    (q : ℤ) (nz : K.arrow T.baseIndex (-i) q (L.split.put i x) y ≠ 0) :
    Channels.phase ((q:ℂ)/n) = K.charge i := by
  let l := j.val*i.val
  have t : L.split.put i x ∈ (T.z^K.c).twistedEigenspace n l := by
    rw [← Fractional.phase_eq,mem,power (O.label i x),pow_right_comm,K.align,← pow_mul]
  have m : (q+l)%(n:ℤ)=0 := by
    by_contra no
    exact nz (by rw [K.arrow_support _ _ t q no,LinearMap.zero_apply])
  have ne : L.split.get i (L.split.put i x) ≠ 0 := by
    rw [L.split.same]
    rintro rfl
    exact nz (by rw [map_zero,map_zero,LinearMap.zero_apply])
  exact ((Channels.phase_index T.pos l q).mpr m).trans (K.aligned O l _ t i ne).symm

#print axioms aligned
#print axioms phase_num
end Column
end MonsterRoute.PowerSectors.Desc.ReturnGrid
