import TurnTemperature

/-! A square change of scale respects each mode with its prescribed
power. It preserves ordinary filtration and symmetry phases. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

variable {p q : ℤ} {u v : A}

theorem scale_mode {x : ℝ} (hx : 0 < x)
    (hu : u ∈ gradeLE V p) (hv : v ∈ gradeLE V q) (m : ℤ) :
    dilate V x (sqMode V m u v) =
      scale x ^ (m+1) • sqMode V m (dilate V x u) (dilate V x v) := by
  let B : A →ₗ[ℂ] A →ₗ[ℂ] A := LinearMap.mk₂ ℂ
    (fun a b => dilate V x (sqMode V m a b) -
      scale x ^ (m+1) • sqMode V m (dilate V x a) (dilate V x b))
    (by intros; simp only [map_add,LinearMap.add_apply,smul_add]; abel)
    (by intros; simp only [map_smul,LinearMap.smul_apply,smul_sub]; rw [smul_comm (scale x ^ _)])
    (by intros; simp only [map_add,smul_add]; abel)
    (by intros; simp only [map_smul,smul_sub]; rw [smul_comm (scale x ^ _)])
  suffices B u v = 0 from sub_eq_zero.mp this
  refine square_span V (B.flip v).ker p ?_ hu
  intro i _ _ a ha _
  refine square_span V (B a).ker q ?_ hv
  intro j _ _ b hb _
  change dilate V x (sqMode V m a b) -
      scale x ^ (m+1) • sqMode V m (dilate V x a) (dilate V x b) = 0
  rw [sub_eq_zero,dilate,diag_on V _ (sqMode_mem_sqWeightSpace V ha hb m),
    diag_on V _ ha,diag_on V _ hb,map_smul,map_smul,LinearMap.smul_apply,smul_smul,smul_smul]
  simp only [Complex.intCast_re,Int.floor_intCast,← zpow_add₀ (nonzero hx)]
  congr 2
  ring

theorem scale_filtered (x : ℝ) (hu : u ∈ gradeLE V p) : dilate V x u ∈ gradeLE V p := by
  refine square_span V ((gradeLE V p).comap (dilate V x)) p ?_ hu
  intro i _ le a ha h
  rw [Submodule.mem_comap,dilate,diag_on V _ ha]
  exact Submodule.smul_mem _ _ (gradeLE_mono V le h)

theorem aut_square (g : Aut V) {z} (hu : u ∈ sqWeightSpace V z) : g u ∈ sqWeightSpace V z := by
  rw [mem_sqWeightSpace_iff] at hu ⊢
  have h := congrArg g.toLinearEquiv hu
  rw [map_smul,Lsq_zero_apply] at h
  have e (b : ℤ → A) : g.toLinearEquiv (∑ᶠ i, b i) = ∑ᶠ i, g.toLinearEquiv (b i) :=
    g.toLinearEquiv.toLinearMap.toAddMonoidHom.map_finsum_of_injective g.toLinearEquiv.injective b
  rw [e] at h
  rw [Lsq_zero_apply]
  refine Eq.trans (finsum_congr (fun i => ?_)) h
  rw [map_smul]
  have t : g.toLinearEquiv (V.L i u) = V.L i (g u) := by
    refine (g.map_smul' V.conformalVector (i+1) u).trans ?_
    rw [g.map_omega]
    rfl
  exact congrArg (fun a => sqBracketCoeffZ 2 (0+1) (i+1) • a) t.symm

theorem scale_phase (x : ℝ) (hu : u ∈ gradeLE V p) {j} (ph : u ∈ g.twistedEigenspace N j) :
    dilate V x u ∈ g.twistedEigenspace N j := by
  rw [← phase_eq,mem] at ph ⊢
  let f := g.toLinearEquiv.toLinearMap
  have t : (f.comp (dilate V x) - (dilate V x).comp f) u = 0 := by
    refine square_span V (LinearMap.ker _) p ?_ hu
    intro i _ _ a ha _
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,
      dilate,diag_on V _ ha,map_smul]
    exact sub_eq_zero.mpr (diag_on V (fun z => scale x ^ (-⌊z.re⌋ : ℤ)) (aut_square g ha)).symm
  exact (sub_eq_zero.mp t).trans ((congrArg (dilate V x) ph).trans (map_smul _ _ _))

#print axioms scale_mode
#print axioms scale_phase
end MonsterRoute.Heat.Twining
end

/-! The constant ambiguity of the invariant elliptic kernel is
harmless. The square zero mode is a commutator under the trace. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

theorem vanish_transfer (s : Sample g N) (pos : 0 < N) (per : g^N = 1)
    (sr : StronglyRational V) (hol : Holomorphic V)
    {H : A →ₗ[ℂ] disk N} (sol : wardAt g N (AlgHom.id ℂ (disk N)) H)
    {u} (z : Z s u = 0) : H u = 0 := by
  obtain ⟨d,dn,all⟩ := common pos per sr hol
  obtain ⟨c,h⟩ := (show u ∈ controlled g d by rw [all]; trivial)
  have t := h _ _ _ (formal_ward s per)
  rw [z,mul_zero] at t
  have nz : Z s V.vacuum ≠ 0 := fun e => vacuum_unit s (by rw [e,map_zero])
  have cz : c = 0 := Subtype.ext ((mul_eq_zero.mp t.symm).resolve_right nz)
  have a : d * H u = c * H V.vacuum := h _ _ _ sol
  rw [cz,zero_mul] at a
  exact (mul_eq_zero.mp a).resolve_left dn

theorem invariant_zero (s : Sample g N) (per : g^N = 1)
    {p : ℕ} (hp : 0 < p) {q : ℤ} {u v}
    (hu : u ∈ V.grading p) (hv : v ∈ V.grading q)
    {j} (phase : u ∈ g.twistedEigenspace N j) (r : Fin N) (hr : ((r.val:ℤ)+j)%N = 0)
    (zero : r.val = 0) : Z s (sqMode V 0 u v) = 0 := by
  have coset : (idx N p 0+j)%N = 0 := by
    simpa [idx,zero] using residue r hr ((p:ℤ)-1)
  let K := ((p:ℤ)+q).toNat+1
  have big : 0 < K := Nat.succ_pos _
  rw [sqMode_of_mem_grading V hu,Int.toNat_natCast]
  apply PowerSeries.ext
  intro k
  have h := comm_read s r.pos hp hu hv phase 0 coset K (cut_at V hu hv (by unfold K; omega)) k
  rw [trace_pair s r.pos per hu hv,add_zero,sub_self,Finset.sum_eq_single 0] at h
  · simpa using h.symm
  · intro i _ ne
    simp [zero_pow ne]
  · exact fun b => (b (mem_range.mpr big)).elim

#print axioms invariant_zero
end MonsterRoute.Heat.Twining
end

/-! Pull a row through the change of scale. An equation on ordinary
homogeneous inputs extends to their filtered pieces, with the first
input restricted to a prescribed symmetry phase. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

theorem phase_span (S : Submodule ℂ A) (d : ℤ) (j : ℕ)
    (step : ∀ i : ℤ, 0 ≤ i → i ≤ d → ∀ u ∈ V.grading i, u ∈ g.twistedEigenspace N j → u ∈ S)
    {u} (hu : u ∈ gradeLE V d) (ph : u ∈ g.twistedEigenspace N j) : u ∈ S := by
  suffices ∀ n : ℕ, (n:ℤ)-1 ≤ d →
      ∀ y ∈ gradeLE V ((n:ℤ)-1), y ∈ g.twistedEigenspace N j → y ∈ S by
    by_cases neg : d < 0
    · rw [gradeLE_eq_bot V neg,Submodule.mem_bot] at hu
      rw [hu]; exact S.zero_mem
    specialize this (d+1).toNat (by omega)
    rw [Int.toNat_of_nonneg (by omega),add_sub_cancel_right] at this
    exact this u hu ph
  intro n
  induction n with
  | zero =>
    intro _ y hy _
    rw [gradeLE_eq_bot V (by norm_num),Submodule.mem_bot] at hy
    rw [hy]; exact S.zero_mem
  | succ n ih =>
    rw [show ((n+1:ℕ):ℤ)-1 = n by omega,gradeLE_split]
    intro le y hy h
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
    have z : gradeLE V ((n:ℤ)-1) ≤ (piHom V n).ker := by
      apply round_span V
      intro i _ lt x hx
      exact piHom_of_mem_ne V (by omega) hx
    have t : piHom V n (a+b) ∈ g.twistedEigenspace N j := by
      rw [← phase_eq,mem] at h ⊢
      rw [Aut.map_piHom,h,map_smul]
    rw [map_add,piHom_of_mem V ha,show piHom V n b = 0 from z hb,add_zero] at t
    exact S.add_mem (step _ (by omega) le _ ha t) (ih (by omega) b hb
      (by simpa using (g.twistedEigenspace N j).sub_mem h t))

def row (V : VertexOperatorAlgebra A) (K : ℕ) (c : ℕ → ℂ) : A →ₗ[ℂ] A →ₗ[ℂ] A :=
  sqMode V (-2) + ∑ m ∈ range K, c m • sqMode V m

theorem row_apply (K : ℕ) (c : ℕ → ℂ) (u v : A) :
    row V K c u v = sqMode V (-2) u v + ∑ m ∈ range K, c m • sqMode V m u v := by
  simp only [row,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply]

def pull (x : ℝ) (c : ℕ → ℂ) (m : ℕ) := (scale x)^(m+2) * c m

theorem pull_row {x : ℝ} (hx : 0 < x) (K : ℕ) (c : ℕ → ℂ)
    {p q : ℤ} {u v} (hu : u ∈ gradeLE V p) (hv : v ∈ gradeLE V q) :
    scale x • dilate V x (row V K c u v) =
      row V K (pull x c) (dilate V x u) (dilate V x v) := by
  rw [row_apply,row_apply,map_add,map_sum,smul_add,Finset.smul_sum,scale_mode hx hu hv,
    smul_smul,show (-2:ℤ)+1 = -1 by decide,zpow_neg_one,mul_inv_cancel₀ (nonzero hx),one_smul]
  congr 1
  apply sum_congr rfl
  intro m _
  rw [map_smul,scale_mode hx hu hv,smul_smul,smul_smul,pull,
    show (m:ℤ)+1 = ((m+1:ℕ):ℤ) by omega,zpow_natCast]
  congr 1
  ring

theorem vacuum_row (K : ℕ) (c : ℕ → ℂ) (v : A) : row V K c V.vacuum v = 0 := by
  rw [row_apply,sqMode_of_mem_grading V V.vacuum_mem]
  change vSqZ V V.vacuum 0 (-2) v + _ = 0
  rw [vSqZ_vacuum_scalar,sqBracketCoeffZ_vacuum_of_ne _ (by decide),zero_smul,zero_add]
  apply sum_eq_zero
  intro m _
  rw [sqMode_of_mem_grading V V.vacuum_mem]
  change c m • vSqZ V V.vacuum 0 m v = 0
  rw [vSqZ_vacuum_scalar,sqBracketCoeffZ_of_lt _ (by omega),zero_smul,smul_zero]

theorem pull_filtered (F : A →ₗ[ℂ] ℂ) {x : ℝ} (hx : 0 < x) (c : ℕ → ℂ) (j : ℕ)
    (each : ∀ (p : ℕ) (q : ℤ), 0 < p → 0 ≤ q → (p:ℤ)+q+1 ≤ D →
      ∀ u ∈ V.grading p, ∀ v ∈ V.grading q, u ∈ g.twistedEigenspace N j →
        F (row V (width D) (pull x c) u v) = 0)
    {p : ℕ} {q : ℤ} (le : (p:ℤ)+q+1 ≤ D) {u v}
    (hu : u ∈ V.grading p) (hv : v ∈ V.grading q) (ph : u ∈ g.twistedEigenspace N j) :
    F (dilate V x (row V (width D) c u v)) = 0 := by
  have a := mem_gradeLE_of_mem_grading V le_rfl hu
  have b := mem_gradeLE_of_mem_grading V le_rfl hv
  apply mul_left_cancel₀ (nonzero hx)
  rw [mul_zero,← smul_eq_mul,← map_smul,pull_row hx _ _ a b]
  let R := row V (width D) (pull x c)
  refine phase_span ((F.comp (R.flip (dilate V x v))).ker) _ j ?_
    (scale_filtered x a) (scale_phase x a ph)
  intro i hi il y hy t
  refine round_span V (F.comp (R y)).ker q ?_ (scale_filtered x b)
  intro k hk kl z hz
  change F (R y z) = 0
  rcases hi.eq_or_lt with eq|lt
  · subst i
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp (V.vacuum_grade.le hy)
    rw [map_smul,LinearMap.smul_apply,show R V.vacuum z = 0 from vacuum_row _ _ _,smul_zero,map_zero]
  exact each i.toNat k (by omega) hk (by omega) _ (by rwa [Int.toNat_of_nonneg hi]) _ hz t

#print axioms pull_filtered
end MonsterRoute.Heat.Twining
end
