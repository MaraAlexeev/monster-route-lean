import MirrorFactors

/-! The shared cyclic table determines all offsets. In particular the
lattice shift required by Edge and the spectrum required by one_coset
follow from the same ordinary residues and positivity used in subdivision. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA Module Canonical.Subdivision
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 12000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {U X : Obj} {L : Label n → LWModule U.V}

def Residues (L : Label n → LWModule U.V) : Prop :=
  ∀ x, ∃ k : ℤ, (L x).h = ((x.1*x.2).val:ℂ)/n + k

variable (r : Residues (U := U) L)
include r

theorem row_weight (t : ℤ) (i : ZMod n) :
    ∃ k : ℤ, (Row (U := U) L t i).h = (k:ℂ) - ((t:ℂ)+i.val)*i.val/n := by
  obtain ⟨k,h⟩ := r ((t:ZMod n)+i,-i)
  let a := (((t:ZMod n)+i)*(-i)).val
  have m : (n:ℤ) ∣ (a:ℤ) + (t+i.val)*i.val := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    unfold a
    push_cast
    simp
  obtain ⟨b,e⟩ := m
  have z : (a:ℂ) + ((t:ℂ)+i.val)*i.val = (n:ℂ)*b := by exact_mod_cast e
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  refine ⟨k+b,h.trans ?_⟩
  change (a:ℂ)/n + k = _
  rw [Int.cast_add]
  field_simp
  linear_combination z

theorem total_weight (t : ℤ) (i : ZMod n) :
    ∃ k : ℤ, (Row (U := U) L t i).h + (Lat n t i).h = (t:ℂ)^2/(4*n) + k := by
  obtain ⟨k,h⟩ := row_weight r t i
  obtain ⟨b,e⟩ := lattice_residue n (t+2*i.val)
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  refine ⟨k+b,?_⟩
  unfold Lat
  rw [h,e]
  push_cast
  field_simp
  ring

theorem opposite_offset (t : ℤ) (i j l : ZMod n) {p : ℂ}
    (h : Offset (Row (U := U) L 0 i) (Row (U := U) L t j) (Row (U := U) L t l) p) :
    Offset (Lat n 0 i) (Lat n t j) (Lat n t l) (-p) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨a,ha⟩ := total_weight r 0 i
  obtain ⟨b,hb⟩ := total_weight r t j
  obtain ⟨c,hc⟩ := total_weight r t l
  refine ⟨c-a-b-k,?_⟩
  norm_num at ha
  push_cast
  linear_combination -hk-ha-hb+hc

variable {S : AddSubgroup (Label n)} (copy : Canonical.Subdivision.Copy U X L S)
    (pos : ∀ x, (L x).h.re ≤ 0 → x = 0)
include copy pos

theorem base_nonnegative (x : Label n) : 0 ≤ (L x).h.re := by
  by_contra! neg
  have eq : x = label n 0 0 := by rw [pos x neg.le];simp [label];rfl
  subst x
  obtain ⟨k,hk⟩ := r (label n 0 0)
  have h : (L (label n 0 0)).h = (k:ℂ) := by simpa [label] using hk
  have m : k < 0 := by rw [h] at neg;simpa using neg
  obtain ⟨e,t⟩ := origin copy
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (L (label n 0 0)).realized
  unfold parts at e
  obtain ⟨u,rfl⟩ := e.surjective v
  have a : u ∈ U.V.grading k := by
    rw [Deform.grading_eq_L_zero_eigenspace,End.mem_eigenspace_iff]
    change U.V.smul U.V.conformalVector 1 u = _
    apply e.injective
    rw [t,map_smul,← h]
    exact (L (label n 0 0)).isMod.L0_weight _ _ hv
  rw [U.V.positivity k m,Submodule.mem_bot] at a
  exact nv (by rw [a,map_zero])

theorem spectrum : Grades.Spectrum (U := U) (block (U := U) L 0) where
  positive := fun _ => base_nonnegative r copy pos _
  residue := fun i => by simpa [Row,pow_two] using row_weight r 0 i

theorem Factors.ordinary (B : Factors (U := U) L) (su : StronglyRational U.V)
    (grid : SplitFusion (U := U) L) : OneCoset (U := U) L :=
  B.one_coset su grid copy (spectrum r copy pos)

#print axioms opposite_offset
#print axioms Factors.ordinary
end MonsterRoute.Reflection.Single.Series
end
