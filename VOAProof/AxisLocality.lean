import GlueTrace
import GluedReflection
import ChargedSectors
import VOA.Core.InvariantFormFHL2
import FrickeLaw

/-! Recover the cocycle trace from ordinary multiplication on the two
axes. Only one mixed product needs to be known to be nonzero. -/
noncomputable section
namespace MonsterRoute.Gluing
open VOA Module Reflection
set_option maxHeartbeats 1300000
variable {G A : Type} [AddCommGroup G] [Fintype G] [AddCommGroup A] [Module ℂ A]
  {D : Fields G A} (C : Conformal D)

private theorem longer {f : FormalDist₂ A} {m : ℕ} (h : mulBySubPow m f = 0)
    (n : ℕ) (le : m ≤ n) : mulBySubPow n f = 0 := by
  induction n,le using Nat.le_induction with
  | base => exact h
  | succ n _ ih => rw [mulBySubPow_succ,LinearMap.comp_apply,ih,map_zero]

private def ordered (x y : A) : FormalDist₂ A := fun m n => D.Y x m (D.Y y n C.vac)

private theorem leading (x y : A) (k : ℕ) (m n : ℤ) (hn : n ≤ 0) :
    mulBySubPow k (ordered C x y) m n =
      if n = 0 then D.Y x (m-k) y else 0 := by
  induction k generalizing m n with
  | zero =>
    change D.Y x m (D.Y y n C.vac) = _
    split
    · subst n
      have h : D.Y y 0 C.vac = y := by simpa [mode] using (C.create y).1
      simp [h]
    · have h := (C.create y).2 (-n-1) (by omega)
      simp [mode] at h
      rw [h,map_zero]
  | succ k ih =>
    rw [mulBySubPow_succ,LinearMap.comp_apply,mulBySub_apply,ih _ _ hn,
      ih _ _ (by omega),ite_eq_right (by omega : n-1 ≠ 0),sub_zero]
    rw [show m-1-(k:ℤ) = m-((k+1:ℕ):ℤ) by omega]

private def reverseDist (f : FormalDist₂ A) : FormalDist₂ A := fun i j => f j i

private theorem swap_pow (f : FormalDist₂ A) (k : ℕ) (m n : ℤ) :
    mulBySubPow k (reverseDist f) m n =
      ((-1:ℂ)^k) • mulBySubPow k f n m := by
  induction k generalizing m n with
  | zero => rw [pow_zero,one_smul]; rfl
  | succ k ih =>
    simp only [mulBySubPow_succ,LinearMap.comp_apply,mulBySub_apply,ih]
    rw [pow_succ',mul_smul,neg_one_smul,smul_sub,neg_sub]

/-- Exchange only on the vacuum. -/
def vacuumExchange (x y : A) (a : ℂ) : Prop :=
  ∃ k : ℕ, mulBySubPow k (defect D.Y a x y C.vac) = 0

private theorem equation (x y : A) {a : ℂ} {k : ℕ}
    (h : mulBySubPow k (defect D.Y a x y C.vac) = 0) (m n : ℤ) :
    mulBySubPow k (ordered C x y) m n =
      a • ((-1:ℂ)^k • mulBySubPow k (ordered C y x) n m) := by
  have e : defect D.Y a x y C.vac = ordered C x y - a •
      reverseDist (ordered C y x) := rfl
  rw [e,map_sub,map_smul,sub_eq_zero] at h
  rw [h]
  change a • mulBySubPow k (reverseDist (ordered C y x)) m n = _
  rw [swap_pow]

private theorem reciprocal {x y : A} {a b : ℂ} (h : vacuumExchange C x y a)
    (t : vacuumExchange C y x b) (live : ∃ l, D.Y x l y ≠ 0) : a*b = 1 := by
  obtain ⟨l,nz⟩ := live
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := t
  let k := max i j
  have e := equation C x y (longer hi k (le_max_left _ _)) (l+k) 0
  have d := equation C y x (longer hj k (le_max_right _ _)) 0 (l+k)
  rw [d,leading C _ _ _ _ _ le_rfl,ite_eq_left rfl,add_sub_cancel_right] at e
  simp only [smul_smul] at e
  have sign : (-1:ℂ)^k * (-1:ℂ)^k = 1 := by rw [← mul_pow]; simp
  have mul : a*((-1:ℂ)^k*(b*(-1:ℂ)^k)) = a*b := by
    rw [mul_left_comm ((-1:ℂ)^k) b,sign,mul_one]
  rw [mul] at e
  by_contra ne
  exact smul_ne_zero (sub_ne_zero.mpr ne) nz (by rw [sub_smul,one_smul,← e,sub_self])

private theorem exchange_vac {i j : G} {x y : A} (hx : D.proj i x = x) (hy : D.proj j y = y) :
    vacuumExchange C x y (scalar (-D.P.O i j)) := by
  obtain ⟨k,h⟩ := D.braided i j x y hx hy
  exact ⟨k,by simpa [exchange,D.P.last] using h 0 _ C.vac_zero⟩

private theorem scalar_inj {a : Phase} (h : scalar a = 1) : a = 0 := Units.ext h

/-- Ordinary vacuum exchange for one productive pair on this axis.
It suffices to check the reversed order on the vacuum. -/
def ordinaryAt (i : G) : Prop :=
  ∃ x y, D.proj i x = x ∧ D.proj i y = y ∧
    (∃ m, D.Y x m y ≠ 0) ∧ vacuumExchange C y x 1

private theorem diagonal {i : G} (h : ordinaryAt C i) : D.P.O i i = 0 := by
  obtain ⟨x,y,hx,hy,live,t⟩ := h
  have e := reciprocal C (exchange_vac C hx hy) t live
  rw [mul_one] at e
  exact neg_eq_zero.mp (scalar_inj e)

include C in
private theorem cross {i j : G} (x y : A) (hx : D.proj i x = x) (hy : D.proj j y = y)
    (live : ∃ m, D.Y x m y ≠ 0) : D.P.O i j + D.P.O j i = 0 := by
  have e := reciprocal C (exchange_vac C hx hy) (exchange_vac C hy hx) live
  rw [← scalar_add,← neg_add] at e
  exact neg_eq_zero.mp (scalar_inj e)

omit [Fintype G] in
private theorem polar (P : Cocycle G Phase) (x y : G) :
    P.O (x+y) (x+y) = P.O x x + P.O y y + (P.O x y + P.O y x) := by
  rw [P.left,P.right,P.right]
  have h := P.pent x y x y
  rw [add_comm y x] at h
  linear_combination (norm := abel) -h

/-- Use the actual axes of the square of twists. The first generator
is in column zero and the second generator is in row zero. -/
def axes (n : ℕ) : Grid →+ glue n where
  toFun p := toGlue n (p.1,p.1+p.2)
  map_zero' := by
    change toGlue n (0,0+0) = 0
    rw [zero_add]
    exact (toGlue n).map_zero
  map_add' := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    rw [← map_add]
    congr 1
    simp [Prod.ext_iff]
    abel

theorem axes_onto (n : ℕ) : Function.Surjective (axes n) := by
  intro z
  obtain ⟨⟨x,y⟩,h⟩ := (winding n).rangeRestrict_surjective z
  exact ⟨(x,y-x),by change toGlue n (x,x+(y-x)) = z; rw [show x+(y-x) = y by ring]; exact h⟩

variable {n : ℕ} [Fintype (glue n)] {E : Fields (glue n) A} (B : Conformal E)

def AxisTests : Prop :=
  ordinaryAt B (axes n u) ∧ ordinaryAt B (axes n v) ∧
    ∃ x y, E.proj (axes n u) x = x ∧ E.proj (axes n v) y = y ∧ ∃ m, E.Y x m y ≠ 0

theorem axis_trace (h : AxisTests B) (z : glue n) : E.P.O z z = 0 := by
  obtain ⟨a,b,x,y,hx,hy,live⟩ := h
  have s := diagonal B a
  have t := diagonal B b
  have d : E.P.O (axes n (u+v)) (axes n (u+v)) = 0 := by
    rw [map_add,polar,s,t,cross B x y hx hy live]
    simp
  obtain ⟨c,_,_,_,swap⟩ := (E.P.pull (axes n)).normalize s t d
  obtain ⟨p,rfl⟩ := axes_onto n z
  exact (swap p p).symm.trans (sub_self _)

theorem axis_law (h : AxisTests B) (hn : 1 < n) : TraceLaw E.P := by
  intro z
  obtain ⟨⟨x,y⟩,hz⟩ := z.property
  let p := 2*x-y
  let q := (factor n:ℤ)*y
  have e : label n p q x (y-x) = z.val := hz
  obtain ⟨k,hk⟩ := glue_isotropic hn (p := p) (q := q) (i := x) (j := y-x)
    (by rw [e]; exact z.property)
  refine ⟨p,q,x,y-x,1,e,Or.inl rfl,?_⟩
  rw [axis_trace B h,scalar_zero,hk,eq_comm,Complex.exp_eq_one_iff]
  exact ⟨k,by push_cast; ring⟩

#print axioms axis_trace
#print axioms axis_law
end MonsterRoute.Gluing
end

noncomputable section
namespace MonsterRoute.Modular
open VOA VOA.Moonshine AutMonster Canonical Fractional Reflection Gluing
set_option synthInstance.maxSize 4096

/-- A route which makes no assumption about the trace of the cocycle.
The fields, their conformal and summand data, and three tests on the
two generating axes still have to be supplied. -/
def axis_products {g : Aut VnatVOA} (s : Sample g (orderOf g)) : Prop :=
  ∃ (_fin : Fintype (glue (orderOf g))) (A : Type) (_add : AddCommGroup A)
    (_mod : @Module ℂ A _ _add.toAddCommMonoid)
    (D : Fields (glue (orderOf g)) A) (C : Conformal D), AxisTests C ∧ Nonempty (Summands C s)

theorem full_of_axis_products {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (l : Quartic.FrameIdentifications)
    (fields : ∀ g : Aut VnatVOA, 2 ≤ orderOf g → ¬ IsConj g moonSign → has_move g →
      fricke g → ∃ s : Sample g (orderOf g), axis_products s) : Goal G := by
  apply full_of_fricke_products iso l
  intro g p off move F
  obtain ⟨s,fin,A,ad,mo,D,C,t,u⟩ := fields g p off move F
  exact ⟨s,fin,A,ad,mo,D,C,axis_law C t p,u⟩

#print axioms full_of_axis_products
#check full_of_axis_products
end MonsterRoute.Modular
end

/-! Detect a nonzero opposite pole without computing any product
between opposite ground states. It suffices to get back to the vacuum
by successive homogeneous modes. This criterion can use only products
along the two axes, and requires no simplicity of the ambient VOA. -/
noncomputable section
namespace MonsterRoute.Gluing
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
variable {A : Type} [AddCommGroup A] [Module ℂ A] {W : VertexOperatorAlgebra A}

/-- The canonical form may have a radical away from the vector under
consideration. Reaching the vacuum rules out that radical locally. -/
theorem pole_from_vacuum (nz : W.vacuum ≠ 0)
    (primary : ∀ v, v ∈ W.grading 1 → W.L 1 v = 0)
    {e : A} (he : e ∈ W.grading 1)
    (reach : ∀ I : Submodule ℂ A, W.IsIdeal I → e ∈ I → W.vacuum ∈ I)
    (P : A → Prop) (sp : W.grading 1 ≤ Submodule.span ℂ {x | x ∈ W.grading 1 ∧ P x}) :
    ∃ x ∈ W.grading 1, P x ∧ W.smul e 1 x ≠ 0 := by
  let B := canonicalInvariantForm nz primary
  have inv : B.IsFullyInvariant := canonicalInvariantForm_isFullyInvariant nz primary
  have norm : B.Normalized := canonicalInvariantForm_normalized nz primary
  by_contra! no
  have van : W.grading 1 ≤ LinearMap.ker (B.form e) := by
    refine sp.trans (Submodule.span_le.mpr ?_)
    rintro x ⟨hx,p⟩
    apply LinearMap.mem_ker.mpr
    have h := InvariantForm.eval_oneMode_grading1 inv norm he hx
    rw [no x hx p] at h
    exact neg_eq_zero.mp ((smul_eq_zero.mp h.symm).resolve_right nz)
  have rad : e ∈ InvariantForm.leftRadical B := by
    rw [InvariantForm.mem_leftRadical]
    refine LinearMap.ext fun b => ?_
    simp only [LinearMap.zero_apply]
    have all : b ∈ ⨆ i, W.grading i := by rw [W.isInternal.submodule_iSup_eq_top]; trivial
    refine Submodule.iSup_induction W.grading (motive := fun b => B.form e b = 0) all ?_ ?_ ?_
    · intro i x hx
      rcases eq_or_ne (1 : ℤ) i with rfl|ne
      · exact van hx
      exact InvariantForm.orthogonal_of_ne B ne he hx
    · exact map_zero _
    · intro x y a b
      rw [map_add,a,b,add_zero]
  have t := reach _ (InvariantForm.radical_isIdeal inv) rad
  rw [InvariantForm.mem_leftRadical] at t
  have h : B.form W.vacuum W.vacuum = 1 := norm
  rw [t,LinearMap.zero_apply] at h
  exact zero_ne_one h

private theorem charge_cancel {e x : A} (he : e ∈ W.grading 1) (hx : x ∈ W.grading 1)
    (live : W.smul e 1 x ≠ 0) (h : W.grading 1) {a b : ℂ}
    (p : W.smul h 0 e = a • e) (q : W.smul h 0 x = b • x) : b = -a := by
  have hv : W.smul e 1 x ∈ W.grading 0 := W.smul_mem_grading he hx 1
  rw [W.vacuum_grade,Submodule.mem_span_singleton] at hv
  obtain ⟨c,hc⟩ := hv
  have t : W.smul (W.smul h 0 e) 1 x + W.smul e 1 (W.smul h 0 x) = 0 :=
    (zeroMode_one_leibniz (W := W) h 1 e x).symm.trans (by
      rw [← hc,map_smul,zeroMode_one_vacuum,smul_zero])
  rw [p,q,W.smul_smul_left,W.smul_smul_right,← add_smul] at t
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact (smul_eq_zero.mp t).resolve_right live)

variable {G : Type} [AddCommGroup G] [Fintype G] {D : Fields G A} (C : Conformal D)
local notation "Y₀" => (fun (x : A) (m : ℤ) => mode (D.Y x) m)

/-- It is enough to exhibit a sequence of raw homogeneous products
leading to the vacuum. Linear combinations are allowed at each step. -/
def returnsVacuum (e : A) : Prop :=
  ∀ I : Submodule ℂ A, e ∈ I →
    (∀ i j x y, D.proj i x = x → D.proj j y = y → y ∈ I → ∀ l, Y₀ x l y ∈ I) →
    C.vac ∈ I

theorem two_steps {e x y : A} {i j k : G} (he : D.proj i e = e)
    (hx : D.proj j x = x) (hy : D.proj k y = y) (p q : ℤ)
    (back : Y₀ y q (Y₀ x p e) = C.vac) : returnsVacuum C e := by
  intro I hi step
  rw [← back]
  exact step k (j+i) y _ hy (D.shifts _ _ _ _ hx he _) (step j i x e hx he hi p) q

def resolved (h k x : A) : Prop :=
  (∃ i, D.proj i x = x) ∧ (∃ a : ℂ, Y₀ h 0 x = a • x) ∧ (∃ b : ℂ, Y₀ k 0 x = b • x)

theorem raw_partner (S : D.P.Solution) (nz : C.vac ≠ 0)
    (primary : ∀ x ∈ C.grading 1, Y₀ C.ω 2 x = 0)
    (h k : C.grading 1) (h0 : D.proj 0 h = h) (k0 : D.proj 0 k = k)
    {e : A} (he : e ∈ C.grading 1) (hom : ∃ i, D.proj i e = e)
    (p : Y₀ h 0 e = (2:ℂ) • e) (q : Y₀ k 0 e = 0)
    (sp : C.grading 1 ≤ Submodule.span ℂ {x | x ∈ C.grading 1 ∧ resolved (D := D) h k x})
    (reach : returnsVacuum C e) :
    ∃ x : C.grading 1, Y₀ h 0 x = (-2:ℂ) • x.val ∧ Y₀ k 0 x = 0 ∧
      Y₀ e 1 x ≠ 0 ∧ ∃ j, D.proj j x = x := by
  let U := C.build S
  have same (v) (hv : D.proj 0 v = v) (l : ℤ) (x) : U.smul v l x = Y₀ v l x := by
    change mode (D.corrected S v) l x = _
    rw [D.neutral S _ hv]
  have qp : ∀ v, v ∈ U.grading 1 → U.L 1 v = 0 := by
    intro v hv
    change U.smul C.ω 2 v = 0
    rw [same _ C.stress_zero,primary v hv]
  have path : ∀ I : Submodule ℂ A, U.IsIdeal I → e ∈ I → U.vacuum ∈ I := by
    intro I ideal mem
    apply reach I mem
    intro i j x y hx hy my l
    have t := ideal x y l my
    change D.corrected S x (-l-1) y ∈ I at t
    rw [D.product S i j _ _ hx hy] at t
    have d := I.smul_mem (scalar (S.c i j))⁻¹ t
    rwa [inv_smul_smul₀ (scalar_ne _)] at d
  obtain ⟨x,hx,⟨⟨j,hj⟩,⟨a,ha⟩,⟨b,hb⟩⟩,live⟩ :=
    pole_from_vacuum (W := U) nz qp he path (resolved (D := D) h k) sp
  have ta := charge_cancel (W := U) he hx live h ((same _ h0 _ _).trans p) ((same _ h0 _ _).trans ha)
  have tb := charge_cancel (W := U) he hx live k
    ((same _ k0 _ _).trans (q.trans (zero_smul ℂ e).symm)) ((same _ k0 _ _).trans hb)
  obtain ⟨i,hi⟩ := hom
  refine ⟨⟨x,hx⟩,by simpa only [ta] using ha,by simpa only [tb,neg_zero,zero_smul] using hb,?_,j,hj⟩
  change D.corrected S e (-1-1) x ≠ 0 at live
  rw [D.product S i j _ _ hi hj] at live
  exact fun z => live (by rw [show D.Y e (-1-1) x = 0 from z,smul_zero])

#print axioms raw_partner
#print axioms two_steps
end MonsterRoute.Gluing
end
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
local notation "Y₀" => (fun (x : A) (m : ℤ) => mode (D.Y x) m)

/-- The same placements as in Summands, with a path to the vacuum
in place of an opposite current and its nonzero second pole. -/
structure AxisPlacements (C : Conformal D) (s : Sample g (orderOf g)) where
  h : C.grading 1
  k : C.grading 1
  h0 : D.proj 0 h = h
  k0 : D.proj 0 k = k
  commute : Y₀ h 0 k = 0
  cross : Y₀ h 1 k = 0
  hh : Y₀ h 1 h ≠ 0
  kk : Y₀ k 1 k ≠ 0
  put : (orbifold (Subgroup.zpowers g)).carrier →ₗ[ℂ] A
  inj : Function.Injective put
  neutral : ∀ x, D.proj 0 (put x) = put x
  image : ∀ x, rawPeak D h k 0 0 x ↔ x ∈ LinearMap.range put
  unit : put (fixedTheory g).vacuum = C.vac
  action : ∀ x i y, put ((fixedTheory g).smul x i y) = Y₀ (put x) i (put y)
  stress : ∃ b : ℂ, put (fixedTheory g).conformalVector = C.ω -
    (1/(4*(orderOf g:ℂ))) • Y₀ h (-1) h - b • Y₀ k (-1) k
  a : ℂ
  primitive : IsPrimitiveRoot a (orderOf g)
  m : ℂ
  ordinary : B →ₗ[ℂ] A
  faithful : ∀ x ∈ part g a, ordinary x = 0 → x = 0
  onto : ∀ v, rawPeak D h k (-1) m v → ∃ y ∈ part g a, ordinary y = v
  ordinary_action : ∀ u i y, y ∈ part g a →
    ordinary (V.smul ((forgetFixed g).f u) i y) = Y₀ (put u) i (ordinary y)
  twisted : s.carrier →ₗ[ℂ] A
  peak : ∀ x ∈ integral s.twist, rawPeak D h k 1 m (twisted x)
  faithful_twist : ∀ x ∈ integral s.twist, twisted x = 0 → x = 0
  twisted_action : ∀ u i x, x ∈ integral s.twist →
    twisted (firstModes s.twist u i x) = Y₀ (put u) i (twisted x)
  ground : s.carrier →ₗ[ℂ] A
  charge : rawPeak D h k 2 0 (ground s.x)
  energy : ground (s.twist.YM V.conformalVector (orderOf g) s.x) =
    Y₀ (put (fixedTheory g).conformalVector) 1 (ground s.x)
  nz : C.vac ≠ 0
  primary : ∀ x ∈ C.grading 1, Y₀ C.ω 2 x = 0
  split : C.grading 1 ≤ Submodule.span ℂ {x | x ∈ C.grading 1 ∧ resolved (D := D) h k x}
  current : ground s.x ∈ C.grading 1
  homogeneous : ∃ i, D.proj i (ground s.x) = ground s.x
  reach : returnsVacuum C (ground s.x)

theorem AxisPlacements.toSummands (T : AxisPlacements C s) (S : D.P.Solution) :
    Nonempty (Summands C s) := by
  obtain ⟨a,b⟩ := T.charge 0 le_rfl
  simp only [ite_true,zero_smul] at a b
  obtain ⟨f,p,q,nz,j,hj⟩ := raw_partner C S T.nz T.primary T.h T.k T.h0 T.k0
    T.current T.homogeneous a b T.split T.reach
  obtain ⟨i,hi⟩ := T.homogeneous
  exact ⟨⟨T.h,T.k,T.h0,T.k0,T.commute,T.cross,T.hh,T.kk,T.put,T.inj,T.neutral,T.image,
    T.unit,T.action,T.stress,T.a,T.primitive,T.m,T.ordinary,T.faithful,T.onto,T.ordinary_action,
    T.twisted,T.peak,T.faithful_twist,T.twisted_action,T.ground,T.charge,T.energy,
    f,p,q,nz,i,j,hi,hj⟩⟩

#print axioms AxisPlacements.toSummands
end MonsterRoute.Gluing
end

noncomputable section
namespace MonsterRoute.Modular
open VOA VOA.Moonshine AutMonster Canonical Fractional Reflection Gluing
set_option synthInstance.maxSize 4096

def path_products {g : Aut VnatVOA} (s : Sample g (orderOf g)) : Prop :=
  ∃ (_fin : Fintype (glue (orderOf g))) (A : Type) (_add : AddCommGroup A)
    (_mod : @Module ℂ A _ _add.toAddCommMonoid)
    (D : Fields (glue (orderOf g)) A) (C : Conformal D), AxisTests C ∧ Nonempty (AxisPlacements C s)

theorem full_of_path_products {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (l : Quartic.FrameIdentifications)
    (fields : ∀ g : Aut VnatVOA, 2 ≤ orderOf g → ¬ IsConj g moonSign → has_move g →
      fricke g → ∃ s : Sample g (orderOf g), path_products s) : Goal G := by
  apply full_of_axis_products iso l
  intro g p off move F
  obtain ⟨s,fin,A,ad,mo,D,C,t,⟨T⟩⟩ := fields g p off move F
  obtain ⟨S⟩ := normalize_glue p D.P (axis_trace C t)
  exact ⟨s,fin,A,ad,mo,D,C,t,T.toSummands S⟩

#print axioms full_of_path_products
#check full_of_path_products
end MonsterRoute.Modular
end

/-! A path to the vacuum using only the two known multiplications.
The extra oscillator terms in each charged product are triangular.
Descending on the mode index removes them before applying either
single-mode spanning theorem. -/
noncomputable section
namespace MonsterRoute.Gluing
open VOA VOA.VertexOperatorAlgebra Module Products Fractional PowerSectors
set_option maxHeartbeats 1200000
variable {G A : Type} [AddCommGroup G] [Fintype G] [AddCommGroup A] [Module ℂ A]
  {D : Fields G A} (C : Conformal D)

def ClosedUnderModes (D : Fields G A) (I : Submodule ℂ A) : Prop :=
  ∀ i j x y, D.proj i x = x → D.proj j y = y → y ∈ I → ∀ l, mode (D.Y x) l y ∈ I

/-- The coefficient with index k has a nonzero scalar on its bare term.
All other terms come from higher indices by operators preserving every
space closed under homogeneous modes. This allows finite strings of
oscillator creation modes. Unsupported indices may use the zero field. -/
def Triangular (D : Fields G A) (e : A) (f : ℤ → A) : Prop :=
  ∀ k, ∃ (i j : G) (u : A) (l : ℤ) (a : ℂ) (S : Finset ℤ) (L : ℤ → End ℂ A),
    D.proj i u = u ∧ D.proj j e = e ∧ a ≠ 0 ∧
    (∀ t ∈ S, k < t) ∧
    (∀ t ∈ S, ∀ I, ClosedUnderModes D I → ∀ x ∈ I, L t x ∈ I) ∧
    mode (D.Y u) l e = a • f k + ∑ t ∈ S, L t (f t)

theorem strip_oscillators {e : A} {f : ℤ → A} (h : Triangular D e f)
    (cut : ∃ b, ∀ k, b ≤ k → f k = 0) {I} (closed : ClosedUnderModes D I)
    (mem : e ∈ I) (k : ℤ) : f k ∈ I := by
  obtain ⟨b,hb⟩ := cut
  induction k using WellFounded.induction (measure fun t : ℤ => (b-t).toNat).wf with
  | h k ih =>
    by_cases big : b ≤ k
    · rw [hb _ big]; exact I.zero_mem
    obtain ⟨i,j,u,l,a,S,L,hu,he,ne,gt,stable,eq⟩ := h k
    have t := closed _ _ _ _ hu he mem l
    rw [eq] at t
    have tail : (∑ m ∈ S, L m (f m)) ∈ I := I.sum_mem fun m hm =>
      stable m hm I closed _ (ih m (by change (b-m).toNat < (b-k).toNat; have := gt m hm; omega))
    have v := I.sub_mem t tail
    rw [add_sub_cancel_right] at v
    have w := I.smul_mem a⁻¹ v
    rwa [inv_smul_smul₀ ne] at w

variable {B H : Type} [AddCommGroup B] [Module ℂ B] [AddCommGroup H] [Module ℂ H]
  {V : VertexOperatorAlgebra B} {W : VertexOperatorAlgebra H} {g : Aut V} {z : Aut W}
  {n i : ℕ} {s : Sample (g^i) n} {r : End ℂ s.carrier} {a b : ℂ}

/-- Move from a twisted phase to column zero by ordinary states. Then
move from the corresponding destination phase to the vacuum by states
of the destination. Only the charged versions of these two actions
are required. No product of opposite twisted ground vectors occurs. -/
theorem return_by_axes (pos : 0 < n) (per : g^n = 1) (pz : z^n = 1)
    (simple : W.IsSimple) (lift : Lift s r)
    (na : a ≠ 0) (ra : a^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    {x : s.carrier} (hx : r x = a • x) (nx : x ≠ 0)
    (e : A) (column : s.carrier →ₗ[ℂ] A) (neutral : H →ₗ[ℂ] A)
    (unit : neutral W.vacuum = C.vac)
    (horizontal : ∀ u ∈ part g a⁻¹, Triangular D e (fun k => column (s.twist.YM u k x)))
    {y : s.carrier} (hy : r y = y) {w : H} (hw : w ∈ part z b) (nw : w ≠ 0)
    (vertical : ∀ v ∈ part z b⁻¹, Triangular D (column y) (fun l => neutral (W.smul v l w))) :
    returnsVacuum C e := by
  intro I mem closed
  have h : r.eigenspace (a⁻¹*a) ≤ I.comap column := by
    apply phase_modes s r pos per lift.act (inv_ne_zero na) na (by rw [inv_pow,ra,inv_one]) hx nx
    intro u hu k
    apply strip_oscillators (horizontal u hu) _ closed mem k
    obtain ⟨d,hd⟩ := s.twist.truncation u x
    exact ⟨d,fun l hl => by rw [hd l hl,map_zero]⟩
  have middle : column y ∈ I := h (End.mem_eigenspace_iff.mpr (by rw [inv_mul_cancel₀ na,one_smul,hy]))
  have v : part z (b⁻¹*b) ≤ I.comap neutral := by
    apply phase_span simple pos pz (inv_ne_zero nb) nb (by rw [inv_pow,rb,inv_one]) hw nw
    intro u hu k
    apply strip_oscillators (vertical u hu) _ closed middle k
    obtain ⟨d,hd⟩ := W.toPreVertexAlgebra.smul_eventually_zero u w
    exact ⟨d+1,fun l hl => by rw [hd l (by omega),map_zero]⟩
  rw [← unit]
  exact v (by rw [inv_mul_cancel₀ nb]; exact fixed.mpr z.map_vacuum)

#print axioms strip_oscillators
#print axioms return_by_axes
end MonsterRoute.Gluing
end
