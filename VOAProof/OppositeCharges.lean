import ChargeProducts
import Mathlib.Algebra.Lie.Weights.Linear

/-! Opposite charges exist even before simultaneous diagonalizability
has been established. Use the invariant form and generalized weights. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra Module LieModule
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem eigen_of_functional {L M : Type} [LieRing L] [LieAlgebra ℂ L] [IsLieAbelian L]
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] [LieRingModule L M] [LieModule ℂ L M]
    (f : M →ₗ[ℂ] ℂ) (nz : f ≠ 0) (a : L → ℂ)
    (eig : ∀ u x, f ⁅u,x⁆ = a u * f x) :
    ∃ y : M, y ≠ 0 ∧ ∀ u, ⁅u,y⁆ = a u • y := by
  by_contra no
  apply nz
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  rw [← LieSubmodule.top_toSubmodule (R := ℂ) (L := L),
    ← iSup_genWeightSpace_eq_top' ℂ L M,LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun χ x hx => ?_
  have diff : ∃ u, a u ≠ χ u := by
    by_contra! eq
    obtain ⟨y,yn,hy⟩ := exists_forall_lie_eq_smul ℂ L M χ
    exact no ⟨y,yn,by simpa only [eq] using hy⟩
  obtain ⟨u,ne⟩ := diff
  obtain ⟨k,hk⟩ := (mem_genWeightSpace M χ x).mp hx u
  let T := toEnd ℂ L M u - χ u • (1 : End ℂ M)
  have pow (n : ℕ) : f ((T^n) x) = (a u - χ u)^n * f x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',End.mul_apply]
      change f (⁅u,(T^n) x⁆ - χ u • (T^n) x) = _
      rw [map_sub,eig,map_smul,smul_eq_mul,ih,pow_succ']
      ring
  have z : (T^k) x = 0 := hk
  exact (mul_eq_zero.mp ((pow k).symm.trans (by rw [z,map_zero]))).resolve_left
    (pow_ne_zero _ (sub_ne_zero.mpr ne))

variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
variable (F : Frame V) {χ : Dual ℂ (V.grading 1)}

private theorem zero_adj (sr : StronglyRational V) (B : InvariantForm V)
    (full : B.IsFullyInvariant) (u : V.grading 1) (x y : A) :
    B.form (V.smul u 0 x) y = - B.form x (V.smul u 0 y) := by
  have t := full 1 u u.property 0 x y
  rw [show (1:ℤ).toNat + 1 = 2 from rfl,Finset.sum_range_succ,Finset.sum_range_one,pow_one,
    sr.L_one_grading_one_eq_zero u.property,PreVertexAlgebra.smul_zero_left,map_zero,smul_zero,
    add_zero,pow_zero,End.one_apply,Nat.factorial_zero,Nat.cast_zero,Nat.cast_one,inv_one,
    one_smul,show 2*(1:ℤ)-0-2-0 = 0 by ring,zpow_one] at t
  simpa using t

include F in
private theorem opposite_eigen (sr : StronglyRational V) {n : ℤ} {x : A}
    (m : x ∈ V.grading n) (xn : x ≠ 0) (g : Highest V χ x) :
    ∃ y : A, y ∈ V.grading n ∧ y ≠ 0 ∧ ∀ u : V.grading 1, V.smul u 0 y = (-χ) u • y := by
  obtain ⟨B,full,rad⟩ := sr.selfDual
  let f := (B.form x).comp (V.grading n).subtype
  have nz : f ≠ 0 := by
    intro e
    apply xn
    rw [← Submodule.mem_bot (R := ℂ),← rad]
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ker_eq_top.mp
    apply top_unique
    rw [← V.isInternal.submodule_iSup_eq_top]
    refine iSup_le fun j y hy => LinearMap.mem_ker.mpr ?_
    by_cases eq : n = j
    · subst j; exact LinearMap.congr_fun e ⟨y,hy⟩
    exact B.orthogonal_of_ne eq m hy
  have := V.finrank n
  let : IsLieAbelian (V.grading 1) := ⟨F.comm⟩
  let := LieRingModule.compLieHom (V.grading n) (currentRep V n)
  let := LieModule.compLieHom (V.grading n) (currentRep V n)
  obtain ⟨y,yn,hy⟩ := eigen_of_functional f nz (fun u => (-χ) u) (by
    intro u z
    change B.form x (V.smul u 0 z) = -χ u * B.form x z
    have t := zero_adj sr B full u x z
    rw [g.eig,map_smul,LinearMap.smul_apply,smul_eq_mul] at t
    linear_combination t)
  exact ⟨y,y.property,fun e => yn (Subtype.ext e),fun u => congrArg Subtype.val (hy u)⟩

include F in
theorem eigen_spectrum {n : ℤ} {x : A} (m : x ∈ V.grading n) (xn : x ≠ 0)
    (g : ∀ u : V.grading 1, V.smul u 0 x = χ u • x) : χ ∈ spectrum V := by
  let P (j : ℤ) := ∃ z : A, z ∈ V.grading j ∧ z ≠ 0 ∧
    ∀ u : V.grading 1, V.smul u 0 z = χ u • z
  obtain ⟨j,⟨z,hz,zn,e⟩,low⟩ := Int.exists_least_of_bdd (P := P) (by
    refine ⟨0,?_⟩
    rintro i ⟨y,hy,yn,_⟩
    by_contra! neg
    rw [V.positivity _ neg,Submodule.mem_bot] at hy
    exact yn hy) ⟨n,x,m,xn,g⟩
  refine ⟨j,z,hz,zn,?_,e⟩
  intro u k pos
  by_contra ne
  have t := low _ ⟨_,V.smul_mem_grading u.property hz k,ne,fun v => by
    have d := F.oscillator v u 0 k z
    rw [ite_eq_right (by omega),sub_eq_zero,e,PreVertexAlgebra.smul_smul_right] at d
    exact d⟩
  omega

include F in
theorem spectrum_neg (sr : StronglyRational V) (h : χ ∈ spectrum V) : -χ ∈ spectrum V := by
  obtain ⟨_,_,m,nz,g⟩ := h
  obtain ⟨_,p,yn,e⟩ := opposite_eigen F sr m nz g
  exact eigen_spectrum F p yn e

#print axioms spectrum_neg

/-! The first coefficient of each vertex product is now determined up
to a nonzero scalar. These statements apply at every grade. -/
variable {ψ : Dual ℂ (V.grading 1)} {x y : A} {n r : ℤ}

theorem Frame.leading_index (sr : StronglyRational V) (hol : Holomorphic V)
    (c : V.centralCharge = 24) (mx : x ∈ V.grading n) (my : y ∈ V.grading r)
    (hx : Highest V χ x) (hy : Highest V ψ y) (xn : x ≠ 0) (yn : y ≠ 0) :
    ∃ k : ℤ, F.innerCharge χ ψ = -(k:ℂ)-1 ∧ V.smul x k y ≠ 0 ∧
      (∀ j, k < j → V.smul x j y = 0) ∧ Highest V (χ+ψ) (V.smul x k y) := by
  obtain ⟨k,z,t,g⟩ := leading_product sr hx hy xn yn
  refine ⟨k,?_,z,t,g⟩
  rw [Frame.innerCharge,F.norm_of_ground sr hol c (V.smul_mem_grading mx my k) z g.kill _ g.eig,
    F.norm_of_ground sr hol c mx xn hx.kill _ hx.eig,F.norm_of_ground sr hol c my yn hy.kill _ hy.eig]
  push_cast
  ring

private theorem Highest.difference (hx : Highest V χ x) (hy : Highest V χ y) (a : ℂ) :
    Highest V χ (y - a • x) := by
  constructor
  · intro u k pos
    change (mode (V.Y u) k) (y-a • x) = 0
    rw [map_sub,map_smul]
    change V.smul u k y - a • V.smul u k x = 0
    rw [hy.kill u k pos,hx.kill u k pos,smul_zero,sub_self]
  · intro u
    change (mode (V.Y u) 0) (y-a • x) = _
    rw [map_sub,map_smul]
    change V.smul u 0 y - a • V.smul u 0 x = _
    rw [hy.eig,hx.eig,smul_sub,smul_comm a]

include F in
/-- For any fixed opposite state, the leading product with a nonzero
highest state is a nonzero scalar vacuum. The mode is forced by grading. -/
private theorem opposite_product (sr : StronglyRational V) (hol : Holomorphic V)
    (c : V.centralCharge = 24) (mx : x ∈ V.grading n) (my : y ∈ V.grading r)
    (hx : Highest V (-χ) x) (hy : Highest V χ y) (xn : x ≠ 0) (yn : y ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ V.smul x (n+r-1) y = a • V.vacuum := by
  obtain ⟨k,nz,_,g⟩ := leading_product sr hx hy xn yn
  have m := V.smul_mem_grading mx my k
  have t := F.norm_of_ground sr hol c m nz g.kill _ g.eig
  have zero : F.normSq (-χ+χ) = 0 := by simp [Frame.normSq]
  rw [zero] at t
  have e : n+r-k-1 = 0 := by
    have z : ((n+r-k-1:ℤ):ℂ) = 0 := by linear_combination -t/2
    exact_mod_cast z
  rw [e] at m
  obtain ⟨a,h⟩ := Submodule.mem_span_singleton.mp (V.vacuum_grade.le m)
  refine ⟨a,fun z => nz (by rw [← h,z,zero_smul]),?_⟩
  rw [show n+r-1 = k by omega,h]

include F in
/-- Multiplicity one for homogeneous highest states of every charge.
The grades are allowed to differ in the hypotheses. -/
theorem highest_line (sr : StronglyRational V) (hol : Holomorphic V)
    (c : V.centralCharge = 24) (mx : x ∈ V.grading n) (my : y ∈ V.grading r)
    (hx : Highest V χ x) (hy : Highest V χ y) (xn : x ≠ 0) (yn : y ≠ 0) :
    n = r ∧ ∃ a : ℂ, a ≠ 0 ∧ y = a • x := by
  have nr : n = r := by
    have t := (F.norm_of_ground sr hol c mx xn hx.kill _ hx.eig).symm.trans
      (F.norm_of_ground sr hol c my yn hy.kill _ hy.eig)
    exact_mod_cast (mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) t)
  subst r
  obtain ⟨s,z,mz,zn,hz⟩ := spectrum_neg F sr (χ := χ) ⟨n,x,mx,xn,hx⟩
  obtain ⟨a,an,ax⟩ := opposite_product F sr hol c mz mx hz hx zn xn
  obtain ⟨b,bn,by'⟩ := opposite_product F sr hol c mz my hz hy zn yn
  refine ⟨rfl,b/a,div_ne_zero bn an,sub_eq_zero.mp ?_⟩
  by_contra ne
  obtain ⟨d,dn,t⟩ := opposite_product F sr hol c mz
    (Submodule.sub_mem _ my (Submodule.smul_mem _ (b/a) mx)) hz (hx.difference hy _) zn ne
  have zero : V.smul z (s+n-1) (y-(b/a) • x) = 0 := by
    change (mode (V.Y z) (s+n-1)) _ = _
    rw [map_sub,map_smul]
    change V.smul z (s+n-1) y - (b/a) • V.smul z (s+n-1) x = _
    rw [ax,by',smul_smul,div_mul_cancel₀ _ an,sub_self]
  rw [zero] at t
  exact (smul_ne_zero dn sr.toStronglyFinite.vacuum_ne_zero) t.symm

#print axioms Frame.leading_index
#print axioms highest_line

/-- Swapping two highest states changes the leading coefficient by
the parity sign of the integral pairing. -/
theorem Frame.leading_sign (sr : StronglyRational V) (hol : Holomorphic V)
    (c : V.centralCharge = 24) (mx : x ∈ V.grading n) (my : y ∈ V.grading r)
    (hx : Highest V χ x) (hy : Highest V ψ y) (xn : x ≠ 0) (yn : y ≠ 0) :
    ∃ k : ℤ, F.innerCharge χ ψ = -(k:ℂ)-1 ∧ V.smul x k y ≠ 0 ∧
      V.smul y k x = (if Even (-k-1) then (1:ℂ) else -1) • V.smul x k y := by
  obtain ⟨k,p,nz,above,_⟩ := F.leading_index sr hol c mx my hx hy xn yn
  refine ⟨k,p,nz,?_⟩
  rw [V.skew_mode,finsum_eq_single _ 0]
  · rw [pow_zero,End.one_apply,Nat.factorial_zero,Nat.cast_one,inv_one,one_smul,
      Nat.cast_zero,sub_zero,Y_apply_eq_smul,show -(-k-1)-1 = k by omega]
    rfl
  intro j ne
  rw [Y_apply_eq_smul,above (-(-k-1-j)-1) (by omega),map_zero,smul_zero,smul_zero]

#print axioms Frame.leading_sign
end MonsterRoute.Canonical
