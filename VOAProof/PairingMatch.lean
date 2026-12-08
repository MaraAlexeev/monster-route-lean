import ParallelStates

/-! The invariant form tests relations among descendants. Its value
on two highest states is determined by the lattice and the vacuum norm.
Move creation operators across the pairing to obtain all other values. -/
noncomputable section
namespace MonsterRoute.Canonical.Model
open VOA VOA.VertexOperatorAlgebra Module VOA.Moonshine Neighbour
open scoped Classical
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
variable (M : Model V) (N : Model W)

theorem degree (x) : ∃ n : ℤ, M.v x ∈ V.grading n ∧ leech.form x x = 2*n := by
  obtain ⟨n,m⟩ := M.l.homogeneous x
  refine ⟨n,m,Int.cast_injective (α := ℂ) ?_⟩
  rw [← M.iso,M.F.gram_self,Int.cast_mul,Int.cast_ofNat]
  exact M.F.norm_of_ground M.sr M.hol M.c m (M.l.nz _) (M.l.high x).kill _ (M.l.high x).eig

variable {M N} {P : InvariantForm V} {Q : InvariantForm W}
    (hp : P.IsFullyInvariant) (hq : Q.IsFullyInvariant)

include hp in
theorem current_adj (M : Model V) (u : V.grading 1) (i : ℤ) (x y) :
    P.form (V.smul u i x) y = -P.form x (V.smul u (-i) y) := by
  rw [Frame.adj P hp u.property (M.sr.L_one_grading_one_eq_zero u.property),
    show 2*(1:ℤ)-i-2 = -i by ring,zpow_one,neg_one_smul]

include hp in
theorem line_pair (M : Model V) (x y) :
    P.form (M.v x) (M.v y) =
      if y = -x then (-1:ℂ) ^ (leech.form x x / 2) * leech.latticeCocycle x y *
        P.form V.vacuum V.vacuum else 0 := by
  split
  · rename_i eq
    subst y
    obtain ⟨n,m,d⟩ := M.degree x
    have t := Frame.adj P hp m (M.F.primary M.sr M.hol M.c (M.l.high x)) (-1)
      V.vacuum (M.v (-x))
    rw [V.smul_vacuum_neg_one,show 2*n-(-1)-2 = -leech.form x (-x)-1 by rw [map_neg,d]; ring] at t
    rw [t,show leech.form x x / 2 = n by omega]
    change (-1:ℂ)^n • P.form V.vacuum (V.smul (M.l.v x) _ (M.l.v (-x))) = _
    rw [M.l.product,add_neg_cancel,show M.l.v 0 = V.vacuum from M.vacuum,map_smul,
      smul_eq_mul,smul_eq_mul,mul_assoc]
  · rename_i ne
    by_contra nz
    apply ne
    apply M.e.injective
    rw [map_neg]
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    have t := current_adj hp M u 0 (M.v x) (M.v y)
    rw [neg_zero,v,(M.l.high _).eig,(M.l.high _).eig,map_smul,LinearMap.smul_apply,
      map_smul,smul_eq_mul,smul_eq_mul,← neg_mul] at t
    change (M.e y).val u = -(M.e x).val u
    rw [mul_right_cancel₀ nz t,neg_neg]

include hp hq in
theorem pairing {x z : A} {y w : B} (p : M.Paired N x y) (q : M.Paired N z w) :
    P.form x z * Q.form W.vacuum W.vacuum = Q.form y w * P.form V.vacuum V.vacuum := by
  induction p generalizing z w with
  | line a =>
    induction q with
    | line b =>
      rw [line_pair hp,line_pair hq]
      split <;> ring
    | zero => simp
    | add _ _ i j => rw [map_add,map_add,add_mul,add_mul,i,j]
    | scale t _ i => rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc,i,← mul_assoc]
    | @raise u k n z w _ _ =>
      have zero {D : Type} [AddCommGroup D] [Module ℂ D] {T : VertexOperatorAlgebra D}
          (R : Model T) {H : InvariantForm T} (h : H.IsFullyInvariant) (b : T.grading 1) (z : D) :
          H.form (R.v a) (T.smul b k z) = 0 := by
        have t := current_adj h R b (-k) (R.v a) z
        rw [neg_neg,v,(R.l.high _).kill _ _ (by omega),map_zero,LinearMap.zero_apply] at t
        exact neg_eq_zero.mp t.symm
      rw [zero M hp,zero N hq,zero_mul,zero_mul]
  | zero => simp
  | add _ _ i j =>
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,add_mul,add_mul,i q,j q]
  | scale t _ i =>
    rw [map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
      mul_assoc,i q,← mul_assoc]
  | raise u k _ _ ih =>
    rw [current_adj hp M,current_adj hq N,neg_mul,neg_mul,ih (q.act u (-k))]

theorem Paired.left_zero {x : A} (p : M.Paired N x 0) : x = 0 := by
  obtain ⟨H,h,r⟩ := M.sr.selfDual
  obtain ⟨J,j,s⟩ := N.sr.selfDual
  have nz := form_vacuum_ne_zero_of_leftRadical_eq_bot N.sr.toStronglyFinite.vacuum_ne_zero s
  rw [← Submodule.mem_bot (R := ℂ),← r]
  refine LinearMap.mem_ker.mpr (LinearMap.ext fun z => ?_)
  obtain ⟨w,q⟩ := M.total_left N z
  have t := pairing h j p q
  rw [map_zero,LinearMap.zero_apply,zero_mul] at t
  exact (mul_eq_zero.mp t).resolve_right nz

theorem Paired.unique {x : A} {y z : B} (p : M.Paired N x y) (q : M.Paired N x z) : y = z := by
  have t := p.add (q.scale (-1))
  rw [neg_one_smul,neg_one_smul,add_neg_cancel] at t
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact t.flip.left_zero)

variable (M N)
def compareMap : A →ₗ[ℂ] B where
  toFun x := (M.total_left N x).choose
  map_add' x y := (M.total_left N _).choose_spec.unique
    ((M.total_left N x).choose_spec.add (M.total_left N y).choose_spec)
  map_smul' a x := (M.total_left N _).choose_spec.unique ((M.total_left N x).choose_spec.scale a)

theorem paired (x) : M.Paired N x (M.compareMap N x) := (M.total_left N x).choose_spec
theorem compare_inj : Function.Injective (M.compareMap N) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  have t := M.paired N x
  rw [h] at t
  exact t.left_zero

theorem compare_v (x) : M.compareMap N (M.v x) = N.v x := (M.paired N _).unique (.line x)
theorem compare_current (u : V.grading 1) (i : ℤ) (x) :
    M.compareMap N (V.smul u i x) = W.smul (M.align N u) i (M.compareMap N x) :=
  (M.paired N _).unique ((M.paired N x).act u i)

#print axioms compare_inj
end MonsterRoute.Canonical.Model
