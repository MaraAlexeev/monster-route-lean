import ActualTests
import ThreeExtensions
import TracePieces
import VOA.Modularity.QEvalLinearity
import VOA.Modularity.QEvalShift
import VOA.Modularity.ZhuRecursionProof
import VOA.Modularity.SqModeWeight

/-! One-point traces on the original source. Only a conformal inclusion
and a graded splitting as modules are used. -/
noncomputable section
namespace MonsterRoute.Three
open VOA Canonical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 6144
set_option backward.isDefEq.respectTransparency false
variable {A B M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup M] [Module ℂ M] {U : VertexOperatorAlgebra A} {V : VertexOperatorAlgebra B}

theorem include_square (e : Inclusion U V) {k : ℂ} {v : A} (hv : v ∈ sqWeightSpace U k) :
    e.f v ∈ sqWeightSpace V k := by
  rw [mem_sqWeightSpace_iff,Lsq_zero_eq_nat_finsum]
  rw [mem_sqWeightSpace_iff,Lsq_zero_eq_nat_finsum] at hv
  have t := congrArg e.f hv
  have m := e.f.toAddMonoidHom.map_finsum_of_injective e.inj
    (fun r : ℕ => sqBracketCoeffZ 2 1 ((r+1:ℕ):ℤ) • U.L (r:ℤ) v)
  change e.f _ = ∑ᶠ r : ℕ, e.f (sqBracketCoeffZ 2 1 ((r+1:ℕ):ℤ) • U.L (r:ℤ) v) at m
  rw [m] at t
  simpa only [map_smul,e.hom.map_L e.conformal] using t

theorem whole_zero (N : OrdVModule U M) (v : A) {w : ℂ} (x : N.weight w) :
    oMod N v x ∈ N.weight w := by
  have all : v ∈ ⨆ n, U.grading n := by rw [U.isInternal.submodule_iSup_eq_top]; trivial
  refine Submodule.iSup_induction U.grading (motive := fun v => oMod N v x ∈ N.weight w)
    all (fun _ _ h => oMod_mem_weight N h x.property) (by simp) ?_
  intro a b ha hb
  simpa using (N.weight w).add_mem ha hb

theorem block_val (N : OrdVModule U M) (v : A) (w : ℂ) (x : N.weight w) :
    (weightBlock N (oMod N v) w x : M) = oMod N v x := by
  exact congrArg Subtype.val (internalProjTo_coe N.isInternal w ⟨_,whole_zero N v x⟩)

variable {J : Type} [Fintype J]
structure SourceSum (e : Inclusion U V) (L : J → LWModule U) where
  put : ∀ j, (L j).carrier →ₗ[ℂ] B
  get : ∀ j, B →ₗ[ℂ] (L j).carrier
  same : ∀ j x, get j (put j x) = x
  total : ∀ x, ∑ j, put j (get j x) = x
  up : ∀ j w x, x ∈ (L j).isMod.weight w → put j x ∈ (adjointModule V).weight w
  down : ∀ j w x, x ∈ (adjointModule V).weight w → get j x ∈ (L j).isMod.weight w
  act : ∀ j v n x, put j (mode ((L j).isMod.YM v) n x) =
    mode ((adjointModule V).YM (e.f v)) n (put j x)

variable {e : Inclusion U V} {L : J → LWModule U}

theorem SourceSum.zero (s : SourceSum e L) (j : J) (v : A) (x : (L j).carrier) :
    s.put j (oMod (L j).isMod v x) = oMod (adjointModule V) (e.f v) (s.put j x) := by
  have all : v ∈ ⨆ n, U.grading n := by rw [U.isInternal.submodule_iSup_eq_top]; trivial
  refine Submodule.iSup_induction U.grading
    (motive := fun v => s.put j (oMod (L j).isMod v x) =
      oMod (adjointModule V) (e.f v) (s.put j x)) all ?_ (by simp) ?_
  · intro n a ha
    rw [oMod_homogeneous _ ha,oMod_homogeneous _ (e.grade n ha),s.act]
  · intro a b ha hb
    simp [ha,hb]

def gradeBlock (N : OrdVModule U M) (v : A) (w : ℂ) : Block where
  space := N.weight w
  fd := N.finrank w
  op := weightBlock N (oMod N v) w

theorem SourceSum.formal (s : SourceSum e L) (nz : V.vacuum ≠ 0) (v : A) (r : ℂ) :
    torusOnePoint (adjointModule V) (e.f v) r = ∑ j, torusOnePoint (L j).isMod v r := by
  change (gradeBlock (adjointModule V) (e.f v) (r+V.centralCharge/24)).tr =
    ∑ j, (gradeBlock (L j).isMod v (r+U.centralCharge/24)).tr
  rw [e.charge nz]
  let w := r+U.centralCharge/24
  let b : BlocksAt (gradeBlock (adjointModule V) (e.f v) w)
      (fun j => gradeBlock (L j).isMod v w) := {
    put := fun j => (s.put j).restrict (s.up j w)
    get := fun j => (s.get j).restrict (s.down j w)
    cover := by
      apply LinearMap.ext
      intro x
      change (adjointModule V).weight w at x
      rw [LinearMap.sum_apply,LinearMap.id_apply]
      change (∑ j, ((s.put j).restrict (s.up j w)) (((s.get j).restrict (s.down j w)) x)) = x
      apply Subtype.ext
      rw [Submodule.coe_sum]
      exact s.total x
    diagonal := by
      intro j
      apply LinearMap.ext
      intro x
      change (L j).isMod.weight w at x
      apply Subtype.ext
      change s.get j (weightBlock (adjointModule V) (oMod (adjointModule V) (e.f v)) w
        ⟨s.put j x,s.up j w _ x.property⟩) = (weightBlock (L j).isMod (oMod (L j).isMod v) w x).val
      rw [block_val,block_val]
      exact (congrArg (s.get j) (s.zero j v x).symm).trans (s.same j _) }
  exact b.trace

theorem sum_lower (fin : C2Cofinite U) (N : LWModule U) (n : ℕ) (base : N.h = n)
    (v : A) (z : UpperHalfPlane) :
    QSummableAt (torusOnePoint N.isMod v) (0-U.centralCharge/24) z ∧
    qEvalAt (torusOnePoint N.isMod v) (0-U.centralCharge/24) z =
      qEvalAt (torusOnePoint N.isMod v) (N.h-U.centralCharge/24) z := by
  have cw : HasConformalWeight N.isMod N.h := ⟨N.realized,N.isLow⟩
  have eq : N.h-U.centralCharge/24 = 0-U.centralCharge/24+n := by rw [base]; ring
  have t := qSummableAt_of_subexponential _ _
    (onePointSubexp_of_c2 U N.isMod cw (vacuumGradeZero_holds U) fin v) z
  rw [eq] at t ⊢
  have r := qSummableAt_of_lower _ _ _ _ t
  refine ⟨r,qEvalAt_shift _ _ _ _ r ?_⟩
  intro k hk
  have h := onePointSupported_of_hasConformalWeight N.isMod cw v ((k:ℤ)-n) (by omega)
  rw [show 0-U.centralCharge/24+k = N.h-U.centralCharge/24+(((k:ℤ)-n:ℤ):ℂ) by
    rw [base]; push_cast; ring]
  exact h

theorem SourceSum.read (s : SourceSum e L) (nz : V.vacuum ≠ 0) (fin : C2Cofinite U)
    (low : ∀ j, ∃ n : ℕ, (L j).h = n) (v : A) (z : UpperHalfPlane) :
    (∑ j, qEvalAt (torusOnePoint (L j).isMod v) ((L j).h-U.centralCharge/24) z) =
      insertion V (e.f v) z := by
  have t := fun j => sum_lower fin (L j) _ (low j).choose_spec v z
  unfold insertion
  rw [e.charge nz,show torusOnePoint (adjointModule V) (e.f v) =
      fun r => ∑ j, torusOnePoint (L j).isMod v r from funext (s.formal nz v)]
  have q := qEvalAt_finsetSum Finset.univ (fun j => torusOnePoint (L j).isMod v)
    (fun _ => 1) _ z (fun j _ => (t j).1)
  simp only [one_mul] at q
  rw [q]
  exact Finset.sum_congr rfl fun j _ => (t j).2.symm

open MonsterRoute.Torsion
variable {p : ℕ} [Fact p.Prime] {P : Plane p → LWModule U}

theorem axis_nat (sp : Spectrum P) (j : ZMod p) : ∃ n : ℕ, (P (0,j)).h = n := by
  obtain ⟨k,h⟩ := sp.residue 0 j _ (P (0,j)).realized
  simp only [zero_mul,ZMod.val_zero,Nat.cast_zero,zero_div,zero_add] at h
  have pos : 0 ≤ k := by
    by_contra! lt
    have z := (sp.positive 0 j _ (P (0,j)).realized (by rw [h,Complex.intCast_re]; exact_mod_cast lt.le)).2.2
    rw [h] at z
    exact (ne_of_lt lt) (by exact_mod_cast z)
  exact ⟨k.toNat,h.trans (by exact_mod_cast (Int.toNat_of_nonneg pos).symm)⟩

theorem source_realized (s : SourceSum e (fun j => P (0,j))) (sr : StronglyRational V)
    (hol : Holomorphic V) (fin : C2Cofinite U) (sp : Spectrum P)
    (simple : ∀ x, (P x).isMod.IsIrreducible) (v : Test U) :
    Realized v.k (fun z => ∑ j, actual simple v z 0 j) := by
  refine ⟨pack V,sr,hol,e.f v.v,include_square e v.mem,fun z => ?_⟩
  refine Eq.trans ?_ (s.read sr.toStronglyFinite.vacuum_ne_zero fin (axis_nat sp) v.v z)
  apply Finset.sum_congr rfl
  intro j _
  rw [actual,columnAt,traceBlock_coe]
  rfl

#print axioms include_square
#print axioms SourceSum.formal
#print axioms SourceSum.read
#print axioms source_realized
end MonsterRoute.Three
