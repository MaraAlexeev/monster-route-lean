import CurrentShift
import RelativeLevel

/-! Start with the ground product of two charges. Every higher
coefficient is forced into the same linear span. The argument
takes place simultaneously on an arbitrary finite family. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products Canonical
set_option maxHeartbeats 900000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
  {g : Aut V} {N : ℕ} {I : Type} [Fintype I] (D : I → Sample g N)
local notation "P" => Tuple D

def invisible (u : A) (S : Submodule ℂ (I → ℂ)) : Submodule ℂ P :=
  ⨅ k, S.comap ((read D).comp (op D u k))

omit [Fintype I] in
theorem invisible_iff {u : A} {S : Submodule ℂ (I → ℂ)} {y} :
    y ∈ invisible D u S ↔ ∀ k, read D (op D u k y) ∈ S := by
  rw [invisible,Submodule.mem_iInf]
  rfl

omit [Fintype I] in
theorem by_frame (F : Frame V) (S : Submodule ℂ P) (k) (y : P)
    (h : ∀ i, op D (F.b i) k y ∈ S) : ∀ u ∈ V.grading 1, op D u k y ∈ S := by
  let L := (S.mkQ.comp (stateMap D k y)).comp (V.grading 1).subtype
  exact fun u hu => (Submodule.Quotient.mk_eq_zero S).mp
    (F.on_basis L (fun i => (Submodule.Quotient.mk_eq_zero S).mpr (h i)) ⟨u,hu⟩)
variable (F : Frame V) (r : Axis → ℕ)
  (ph : ∀ i, 0 < r i ∧ r i < N ∧ (F.b i).val ∈ g.twistedEigenspace N (r i))

include ph in
omit [Fintype I] in
theorem up_invisible (pos : 0 < N) (per : g^N = 1) {u} (hu : Charged V u)
    (S : Submodule ℂ (I → ℂ)) : RaisesInto D (invisible D u S) := by
  intro v hv k neg y hy
  apply by_frame D F _ _ _ _ v hv
  intro i
  obtain ⟨c,eq⟩ := shift_comm D (ph i).2.2 (F.b i).property hu k
  apply (invisible_iff D).mpr
  intro l
  rw [← sub_sub_cancel (op D (F.b i) k (op D u l y)) (op D u l (op D (F.b i) k y)),
    eq,map_sub,read_negative D pos per (F.b i).property k neg,map_smul]
  exact S.sub_mem S.zero_mem (S.smul_mem _ ((invisible_iff D).mp hy _))

include ph in
theorem propagate (pos : 0 < N) (per : g^N = 1)
    (sr : StronglyRational V) (hol : Holomorphic V) (c : V.centralCharge = 24)
    {u v : A} (hu : Charged V u) (hv : Charged V v) {b : ℤ} (grade : v ∈ V.grading b)
    (S : Submodule ℂ (I → ℂ)) (base : op D v ((b-1)*N) (tuple D) ∈ invisible D u S)
    (n : ℤ) : op D v n (tuple D) ∈ invisible D u S := by
  let K := invisible D u S
  have up := up_invisible D F r ph pos per hu S
  induction n using WellFounded.induction (measure fun t : ℤ => ((b-1)*N-t).toNat).wf with
  | h n ih =>
    rcases lt_trichotomy n ((b-1)*N) with lt|eq|gt
    · have down : LowersInto D K (op D v n (tuple D)) := by
        intro t ht k hk
        apply by_frame D F _ _ _ _ t ht
        intro i
        obtain ⟨d,comm⟩ := shift_comm D (ph i).2.2 (F.b i).property hv k
        have zero : op D (F.b i) k (tuple D) = 0 := funext fun j =>
          above (D j).twist pos per (F.b i).property (D j).low (D j).mem k (by omega)
        rw [sub_eq_iff_eq_add.mp (comm n _),zero,map_zero,add_zero]
        exact K.smul_mem _ (ih (k+n) (show ((b-1)*N-(k+n)).toNat < ((b-1)*N-n).toNat by omega))
      have nz : (b:ℂ)-(n:ℂ)/N-1 ≠ 0 := by
        intro h
        have t : (n:ℂ)/N = b-1 := by linear_combination -h
        have e : n = (b-1)*N := by
          exact_mod_cast (div_eq_iff (show (N:ℂ) ≠ 0 by exact_mod_cast pos.ne')).mp t
        omega
      apply relative_level D pos per F r ph sr hol c up down _ nz
      intro i
      rw [show (D i).w + ((b:ℂ)-n/N-1) = (D i).w+b-n/N-1 by ring]
      exact shifts (D i).twist pos per grade (D i).mem n
    · exact eq.symm ▸ base
    · have z : op D v n (tuple D) = 0 := funext fun i =>
        above (D i).twist pos per grade (D i).low (D i).mem _ gt
      rw [z]; exact K.zero_mem

#print axioms propagate
end MonsterRoute.Fractional
