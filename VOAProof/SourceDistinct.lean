import SourcePhases
import VOA.Huang.SchurWeylDLMProofDensity

/-! Two columns suffice to distinguish actual horizontal summands.
Interpolation prescribes the same operator on both vectors. -/
noncomputable section
namespace MonsterRoute.SourcePhases
open VOA VOA.VertexOperatorAlgebra Products Canonical
open VOA.Huang.SchurWeyl VOA.Moonshine.SigmaExist
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6144
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {g : Aut V} {n : ℕ} [NeZero n]

/-- Any linear relation on two columns that holds for single modes
holds for all linear endomorphisms of a simple source. -/
theorem two_columns (hv : V.IsSimple) (x y : A) (p q : A →ₗ[ℂ] A)
    (h : ∀ u k, p (V.smul u k x) = q (V.smul u k y))
    (F : A →ₗ[ℂ] A) : p (F x) = q (F y) := by
  let φ : (ℂ × ℂ) →ₗ[ℂ] A :=
    { toFun := fun z => z.1 • x + z.2 • y
      map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
      map_smul' := by intros; simp [smul_add,smul_smul] }
  have a : φ (1,0) = x := by simp [φ]
  have b : φ (0,1) = y := by simp [φ]
  let d := p.comp (LinearMap.applyₗ (R := ℂ) ((1,0) : ℂ × ℂ)) -
    q.comp (LinearMap.applyₗ (R := ℂ) ((0,1) : ℂ × ℂ))
  have inc : modeSpan (homModule V (ℂ × ℂ)) {φ} ≤ LinearMap.ker d := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,k,t,m,rfl⟩
    have et : t = φ := m
    subst t
    change p (V.smul u k (φ (1,0))) - q (V.smul u k (φ (0,1))) = 0
    rw [a,b,h,sub_self]
  obtain ⟨f,m,e⟩ := exists_modeAlgebra_eq hv F {x,y}
  have z := LinearMap.mem_ker.mp (inc (comp_mem_modeSpan {φ} m φ
    (subset_modeSpan (homModule V (ℂ × ℂ)) {φ} rfl)))
  change p (f (φ (1,0))) - q (f (φ (0,1))) = 0 at z
  rwa [a,b,e x (by simp),e y (by simp),sub_eq_zero] at z

private theorem project_mode (i : ZMod n) {x : A} (hx : x ∈ part g (phase i)) (u : A) (k : ℤ) :
    avg g n (phase i) (V.smul u k x) = V.smul (avg g n 1 u) k x := by
  rw [avg_val,avg_val,V.smul_smul_left,VOA.LatGen.smul_sum_left]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [Aut.map_smul,power hx,V.smul_smul_right,inv_smul_smul₀ (pow_ne_zero _ (nz i)),
    one_pow,inv_one,one_smul]

theorem distinct (hv : V.IsSimple) (ord : orderOf g = n) (i j : ZMod n)
    (h : LWModule.Iso (fixedTheory g) (family hv ord i) (family hv ord j)) : i = j := by
  obtain ⟨e⟩ := h
  let f : (space g i).carrier ≃ₗ[ℂ] (space g j).carrier := e.toLinearEquiv
  obtain ⟨v,m,ne⟩ := all_live hv ord i
  let x : (space g i).carrier := ⟨v,m⟩
  let y := f x
  have ny : y.val ≠ 0 := fun z => ne (congrArg Subtype.val
    (f.injective (show f x = f 0 by rw [map_zero]; exact Subtype.ext z)))
  have period : g^n = 1 := by rw [← ord,pow_orderOf_eq_one]
  let P := (avg g n (phase i)).codRestrict (space g i).carrier
    (fun t => avg_mem period (nz i) (per i) t)
  let p := (space g j).carrier.subtype.comp (f.toLinearMap.comp P)
  let q := avg g n (phase j)
  have px : p x.val = y.val := by
    have a : P x.val = x := Subtype.ext (avg_self (NeZero.pos n) (nz i) x.property)
    change (f (P x.val)).val = _
    rw [a]
  have qy : q y.val = y.val := avg_self (NeZero.pos n) (nz j) y.property
  have pair : ∀ u k, p (V.smul u k x.val) = q (V.smul u k y.val) := by
    intro u k
    obtain ⟨w,eq⟩ := ((Reflection.original g).range _).mp
      (fixed.mp (avg_mem period one_ne_zero (one_pow n) u))
    have left : P (V.smul u k x.val) = (moduleAt g i).toWeakModule.act w k x := by
      apply Subtype.ext
      change avg g n (phase i) _ = V.smul ((Reflection.original g).j.f w) k x.val
      rw [project_mode i x.property,eq]
    change (f (P (V.smul u k x.val))).val = avg g n (phase j) _
    rw [left,project_mode j y.property,← eq]
    exact congrArg Subtype.val (e.map_act w k x)
  have z := two_columns hv x.val y.val p q pair g.toLinearEquiv.toLinearMap
  change p (g x.val) = q (g y.val) at z
  rw [Products.mem.mp (show x.val ∈ part g (phase i) from x.property),
    Products.mem.mp (show y.val ∈ part g (phase j) from y.property),
    map_smul,map_smul,px,qy] at z
  exact injective (smul_left_injective ℂ ny z)

#print axioms two_columns
#print axioms distinct
end MonsterRoute.SourcePhases
