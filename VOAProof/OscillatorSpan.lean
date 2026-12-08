import ChargeRecursion

/-! The simultaneous highest lines and their current descendants
span every grade, including possible generalized zero-mode spaces. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
namespace Frame
variable (F : Frame V)

/- Descend to the first nonzero grade, then take a common eigenvector
there. The subspaces need only be stable under nonnegative modes. -/
include F in
theorem descend (K : ∀ n, Submodule ℂ (V.grading n))
    (stable : ∀ (n) (x : V.grading n), x ∈ K n → ∀ (u : V.grading 1) (m : ℤ), 0 ≤ m →
      ∃ y ∈ K (n-m), y.val = V.smul u m x)
    {n} {x : V.grading n} (hx : x ∈ K n) (nz : x.val ≠ 0) :
    ∃ j, ∃ y : V.grading j, y ∈ K j ∧ y.val ≠ 0 ∧ ∃ χ, Highest V χ y.val := by
  let P := fun j => ∃ y ∈ K j, y.val ≠ 0
  obtain ⟨j,⟨y,m,ne⟩,least⟩ := Int.exists_least_of_bdd (P := P) (by
    refine ⟨0,?_⟩
    rintro i ⟨z,_,zn⟩
    by_contra! neg
    exact zn ((V.positivity _ neg).le z.property)) ⟨n,x,hx,nz⟩
  have := V.finrank j
  let : IsLieAbelian (V.grading 1) := ⟨F.comm⟩
  let := LieRingModule.compLieHom (V.grading j) (currentRep V j)
  let := LieModule.compLieHom (V.grading j) (currentRep V j)
  let S : LieSubmodule ℂ (V.grading 1) (V.grading j) :=
    { K j with
      lie_mem := by
        intro u z h
        have t : ∃ w ∈ K j, w.val = V.smul u 0 z := by
          exact Eq.mp (congrArg (fun i => ∃ w ∈ K i, w.val = V.smul u 0 z) (sub_zero j))
            (stable j z h u 0 le_rfl)
        obtain ⟨w,mw,e⟩ := t
        change currentRep V j u z ∈ K j
        exact (show w = currentRep V j u z from Subtype.ext e) ▸ mw }
  have : Nontrivial S := nontrivial_of_ne (⟨y,m⟩ : S) 0 (fun h => ne (congrArg (fun z : S => z.val.val) h))
  obtain ⟨χ,hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable ℂ (V.grading 1) S
  obtain ⟨⟨z,hz⟩,zn⟩ := exists_ne (0 : LieModule.weightSpace S χ)
  refine ⟨j,z.val,z.property,fun e => zn (Subtype.ext (Subtype.ext (Subtype.ext e))),χ,?_,
    fun u => congrArg (fun b : S => b.val.val) ((LieModule.mem_weightSpace χ z).mp hz u)⟩
  intro u i hi
  obtain ⟨w,mw,e⟩ := stable j z.val z.property u i hi.le
  by_contra ne'
  have t := least _ ⟨w,mw,e.symm ▸ ne'⟩
  omega

variable (sr : StronglyRational V) (hol : Holomorphic V) (c : V.centralCharge = 24)

include F sr hol c in
theorem primary {x : A} {χ} (h : Highest V χ x) : V.L 1 x = 0 := by
  let g : A →ₗ[ℂ] A :=
    { toFun := fun a => V.smul a 2 x
      map_add' := fun _ _ => V.smul_add_left _ _ _ _
      map_smul' := fun _ _ => V.smul_smul_left _ _ _ _ }
  have t := congrArg g (F.sugawara sr hol c)
  rw [casimir,map_sum,map_smul] at t
  have zero (u v : V.grading 1) : V.smul (V.smul u (-1) v) 2 x = 0 := by
    rw [VOA.VertexOperatorAlgebra.mode_iterate]
    apply finsum_eq_zero_of_forall_eq_zero
    intro i
    rw [h.kill v _ (by omega),V.smul_zero_right]
    by_cases e : i = 0
    · subst i
      norm_num [h.eig,V.smul_smul_right,h.kill v 1 (by decide)]
    rw [h.kill u _ (by omega),V.smul_zero_right,smul_zero,sub_zero,smul_zero]
  have z : (2:ℂ) • g V.conformalVector = 0 := t.symm.trans
    (Finset.sum_eq_zero fun _ _ => zero _ _)
  exact (smul_eq_zero.mp z).resolve_left (by norm_num)

theorem adj (B : InvariantForm V) (full : B.IsFullyInvariant)
    {n : ℤ} {u : A} (m : u ∈ V.grading n) (p : V.L 1 u = 0) (k : ℤ) (x y : A) :
    B.form (V.smul u k x) y = (-1:ℂ)^n • B.form x (V.smul u (2*n-k-2) y) := by
  rw [full n u m,Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp
  intro i _ ne
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ne
  rw [pow_succ,End.mul_apply,p,map_zero,V.smul_zero_left,map_zero,smul_zero]

/- Nondegeneracy plus the opposite product detects a highest line.
This avoids an assumption of semisimplicity for the current action. -/
include F sr hol c in
theorem total (S : Submodule ℂ A)
    (closed : ∀ (u : V.grading 1) (m : ℤ), m ≤ 0 → ∀ x ∈ S, V.smul u m x ∈ S)
    (lines : ∀ {n : ℤ} {x : A} {χ}, x ∈ V.grading n → Highest V χ x → x ∈ S) :
    S = ⊤ := by
  obtain ⟨B,full,rad⟩ := sr.selfDual
  have vac := form_vacuum_ne_zero_of_leftRadical_eq_bot sr.toStronglyFinite.vacuum_ne_zero rad
  let T (n) := S.comap (V.grading n).subtype
  let test (n) : V.grading n →ₗ[ℂ] Dual ℂ ↥(T n) :=
    B.form.compl₁₂ (V.grading n).subtype ((V.grading n).subtype.comp (T n).subtype)
  let K (n) := LinearMap.ker (test n)
  have stable (n) (x : V.grading n) (hx : x ∈ K n) (u : V.grading 1) (m : ℤ) (hm : 0 ≤ m) :
      ∃ y ∈ K (n-m), y.val = V.smul u m x := by
    have grade := V.smul_mem_grading u.property x.property m
    rw [show 1+n-m-1 = n-m by ring] at grade
    refine ⟨⟨_,grade⟩,LinearMap.mem_ker.mpr (LinearMap.ext fun z => ?_),rfl⟩
    change B.form (V.smul u m x) z.val.val = 0
    rw [adj B full u.property (sr.L_one_grading_one_eq_zero u.property),
      show 2*(1:ℤ)-m-2 = -m by ring]
    have g := V.smul_mem_grading u.property z.val.property (-m)
    rw [show 1+(n-m)- -m-1 = n by ring] at g
    let w : ↥(T n) := ⟨⟨_,g⟩,closed u (-m) (by omega) _ z.property⟩
    have t : B.form x (V.smul u (-m) z.val.val) = 0 :=
      LinearMap.congr_fun (LinearMap.mem_ker.mp hx) w
    rw [t,smul_zero]
  have inj (n) : Function.Injective (test n) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply Subtype.ext
    by_contra nz
    obtain ⟨j,z,hz,zn,χ,h⟩ := F.descend K stable (LinearMap.mem_ker.mpr hx) nz
    obtain ⟨i,y,my,yn,hy⟩ := spectrum_neg F sr (χ := χ) ⟨j,z,z.property,zn,h⟩
    obtain ⟨a,an,prod⟩ := opposite_product F sr hol c my z.property hy h yn zn
    have eq : i = j := by
      have t := F.norm_of_ground sr hol c my yn hy.kill _ hy.eig
      have u := F.norm_of_ground sr hol c z.property zn h.kill _ h.eig
      simp only [normSq,LinearMap.neg_apply,neg_mul_neg] at t
      exact_mod_cast (mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) (t.symm.trans u))
    subst i
    have orth : B.form z.val y = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hz)
      (⟨⟨y,my⟩,lines my hy⟩ : ↥(T j))
    have e := adj B full my (F.primary sr hol c hy) (j+j-1) z.val V.vacuum
    rw [prod,map_smul,LinearMap.smul_apply,show 2*j-(j+j-1)-2 = -1 by ring,
      V.smul_vacuum_neg_one,orth,smul_zero] at e
    exact smul_ne_zero an vac e
  apply top_unique
  rw [← V.isInternal.submodule_iSup_eq_top]
  refine iSup_le fun n x hx => ?_
  have := V.finrank n
  have d := LinearMap.finrank_le_finrank_of_injective (inj n)
  rw [Subspace.dual_finrank_eq] at d
  have eq := Submodule.eq_top_of_finrank_eq ((T n).finrank_le.antisymm d)
  exact (show (⟨x,hx⟩ : V.grading n) ∈ T n by rw [eq]; trivial)

end Frame
#print axioms Frame.total
end MonsterRoute.Canonical
