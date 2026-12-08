import DescendantChange

/-! Apply the two finite changes of input coordinates to the tensors
of an actual twist row. Translation at the output is already included.
The formulas are relative to the scalar on the initial pair of weights. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}

/-- L₁ on a twisted row has numerator 2n. -/
def lower (s : Sample (g^i) n) : End ℂ s.carrier := s.twist.YM V.conformalVector (2*n)

theorem lower_grade (pos : 0 < n) (per : g^n = 1) {h x} (wx : x ∈ s.twist.weight h)
    (j : ℕ) : (lower s ^ j) x ∈ s.twist.weight (h-j) := by
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [pow_succ',End.mul_apply]
    have t := Fractional.shifts s.twist pos (by rw [pow_right_comm,per,one_pow])
      V.conformal_mem ih (2*n)
    have eq : h-(j:ℂ)+((2:ℤ):ℂ)-((2*(n:ℤ):ℤ):ℂ)/n-1 = h-((j+1:ℕ):ℂ) := by
      push_cast
      rw [mul_div_cancel_right₀ _ nn]
      ring
    rwa [eq] at t

theorem lower_cut (pos : 0 < n) (per : g^n = 1) (h : ℂ) :
    ∃ N : ℕ, 0 < N ∧ ∀ x ∈ s.twist.weight h, ∀ j : ℕ, N ≤ j → (lower s ^ j) x = 0 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (h.re-s.w.re)
  refine ⟨N+1,by omega,fun x wx j hj => ?_⟩
  by_contra ne
  have t := s.low _ (fun e => ne (e.le (lower_grade pos per wx j)))
  rw [Complex.sub_re,Complex.natCast_re] at t
  have le : (N:ℝ) ≤ j := by exact_mod_cast (show N ≤ j by omega)
  linarith

theorem lower_phase (row : Row s r) {x} (hx : r x = a • x) (j : ℕ) :
    r ((lower s ^ j) x) = a • (lower s ^ j) x := by
  induction j with
  | zero => simpa
  | succ j ih =>
    unfold lower at ih ⊢
    rw [pow_succ',End.mul_apply,row.lift.act,g.map_omega,ih,map_smul]

theorem L_phase (p : ℤ) {v} (hv : v ∈ part g a) (l : ℕ) :
    (V.L p ^ l) v ∈ part g a := by
  induction l with
  | zero => simpa
  | succ j ih =>
    rw [pow_succ',End.mul_apply]
    apply mem.mpr
    change g (V.smul V.conformalVector (p+1) _) = a • V.smul V.conformalVector (p+1) _
    rw [g.map_smul',g.map_omega,mem.mp ih,PreVertexAlgebra.smul_smul_right]

abbrev Tensor (s : Sample (g^i) n) (B : Type) [AddCommGroup B] [Module ℂ B] :=
  ℤ → ℤ → B →ₗ[ℂ] s.carrier →ₗ[ℂ] A

/-- In descendant position (l,j), the two weights have fallen by l
and j respectively, so the test numerator changes by (l-j)n. -/
def packet (W : VertexOperatorAlgebra B) (s : Sample (g^i) n)
    (T : Tensor s B) (k : ℤ) (y : B) (x : s.carrier) : Table A :=
  fun l j => translatedSeries V (fun d =>
    T (k+((l:ℤ)-j)*n+d*n) d ((W.L 1 ^ l) y) ((lower s ^ j) x))

theorem packet_zero {T : Tensor s B} {k : ℤ} {y x l j}
    (zero : (W.L 1 ^ l) y = 0 ∨ (lower s ^ j) x = 0) (d) :
    packet W s T k y x l j d = 0 := by
  rcases zero with z|z <;> simp [packet,translatedSeries,z]

/-- A common rectangle works for all vectors in the two input weights. -/
theorem packet_cut (pos : 0 < n) (per : g^n = 1) (m : ℤ) (h : ℂ) :
    ∃ M N : ℕ, 0 < M ∧ 0 < N ∧ ∀ y ∈ W.grading m, ∀ x ∈ s.twist.weight h,
      ∀ T k, Bounded M N (packet W s T k y x) := by
  obtain ⟨N,pn,cut⟩ := lower_cut (s := s) pos per h
  refine ⟨m.toNat+1,N,by omega,pn,fun y my x hx T k l j d e => packet_zero ?_ d⟩
  exact e.imp (fun t => W.L_one_pow_eq_zero my (by omega)) (fun t => cut x hx j t)

/-- A bilinear output coefficient, with finite cutoffs uniform on any
two fixed input grades. -/
def coefficient (W : VertexOperatorAlgebra B) (s : Sample (g^i) n)
    (T : Tensor s B) (k : ℤ) (M N d : ℕ) : B →ₗ[ℂ] s.carrier →ₗ[ℂ] A :=
  LinearMap.mk₂ ℂ (fun y x => changeAt M N (packet W s T k y x) 0 0 d)
    (by intros; simp [changeAt,apply_fold,packet,translatedSeries,smul_add,sum_add_distrib])
    (by
      intros
      simp [changeAt,apply_fold,packet,translatedSeries,smul_sum]
      apply sum_congr rfl; intro p _
      apply sum_congr rfl; intro q _
      apply sum_congr rfl; intro j _
      module)
    (by intros; simp [changeAt,apply_fold,packet,translatedSeries,smul_add,sum_add_distrib])
    (by
      intros
      simp [changeAt,apply_fold,packet,translatedSeries,smul_sum]
      apply sum_congr rfl; intro p _
      apply sum_congr rfl; intro q _
      apply sum_congr rfl; intro j _
      module)

/-- All descendants satisfy the transformed lowering rule, including
ones outside the support rectangle. -/
theorem packet_law (data : ThreePoints F Q s r P z b) (pos : 0 < n)
    (row : Row s r) (na : a ≠ 0) (ra : a^n = 1)
    {y x} (hy : y ∈ part z b⁻¹) (hx : r x = a • x)
    {k : ℤ} {m h : ℂ} (base : (k:ℂ)/n = h-m-1) :
    let t := packet W s (Classical.choose (data a na ra)) k y x
    ∀ l j d : ℕ, t l j d ∈ V.grading d ∧ t l j d ∈ part g a ∧
      V.L 1 (t l j (d+1)) = (m-h-l+j+d) • t l j d := by
  intro t l j d
  let T := Classical.choose (data a na ra)
  let f := fun q : ℤ => T (k+((l:ℤ)-j)*n+q*n) q ((W.L 1 ^ l) y) ((lower s ^ j) x)
  obtain ⟨ward,rot,_⟩ := Classical.choose_spec (data a na ra) _
    (L_phase 1 hy l) _ (lower_phase row hx j)
  have wt (q : ℤ) : f q ∈ V.grading q := ((rot _ _ _).mpr rfl).1
  have ph (q : ℤ) : f q ∈ part g a := ((rot _ _ _).mpr rfl).2.1
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have law (q : ℤ) : V.L 1 (f q) = (m-h-l+j-q+1) • f (q-1) := by
    unfold f T
    rw [ward,show k+((l:ℤ)-j)*n+q*n-n = k+((l:ℤ)-j)*n+(q-1)*n by ring]
    push_cast
    rw [add_div,add_div,base,mul_div_cancel_right₀ _ nn,mul_div_cancel_right₀ _ nn]
    congr 1
    ring
  refine ⟨translated_grade wt d,?_,?_⟩
  · change translatedSeries V f d ∈ _
    unfold translatedSeries
    apply Submodule.sum_mem
    intro p _
    exact (part g a).smul_mem ((p.factorial:ℂ)⁻¹) (L_phase (-1) (ph _) p)
  · have u := translated_ward wt (m-h-l+j) 0 (by simpa using law) d
    rw [sub_zero] at u
    exact u


theorem packet_live (data : ThreePoints F Q s r P z b) (pos : 0 < n)
    (na : a ≠ 0) (ra : a^n = 1) {y x} (hy : y ∈ part z b⁻¹) (hx : r x = a • x)
    (ny : y ≠ 0) (nx : x ≠ 0) {m h} (my : y ∈ W.grading m) (wx : x ∈ s.twist.weight h)
    {k : ℤ} (base : (k:ℂ)/n = h-m-1) :
    ∃ d, packet W s (Classical.choose (data a na ra)) k y x 0 0 d ≠ 0 := by
  let T := Classical.choose (data a na ra)
  obtain ⟨_,rot,live,rule⟩ := Classical.choose_spec (data a na ra) y hy x hx
  obtain ⟨l,t,nz⟩ := live nx ny
  have nonneg : 0 ≤ t := by
    by_contra! neg
    have z := ((rot l t _).mpr rfl).1
    rw [V.positivity _ neg,Submodule.mem_bot] at z
    exact nz z
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have eq : k+t*n = l := by
    have e : ((k:ℂ)+t*n)/(n:ℂ) = (l:ℂ)/n := by
      rw [add_div,base,mul_div_cancel_right₀ _ nn]
      linear_combination rule _ _ wx my l t nz
    have q := (div_left_inj' nn).mp e
    exact_mod_cast q
  apply translated_live
  refine ⟨t.toNat,?_⟩
  simpa [Int.toNat_of_nonneg nonneg,eq] using nz

/-- The input weights fix the index offset. At each such offset
the actual bilinear coefficients satisfy the descendant rule. They
are nonzero as a family if either input is quasi-primary. -/
theorem actual_change (data : ThreePoints F Q s r P z b) (pos : 0 < n) (per : g^n = 1)
    (row : Row s r) (na : a ≠ 0) (ra : a^n = 1)
    (m : ℤ) (h : ℂ) (k : ℤ) (base : (k:ℂ)/n = h-m-1) :
    let T := Classical.choose (data a na ra)
    ∃ M N : ℕ, 0 < M ∧ 0 < N ∧
      ∀ y ∈ part z b⁻¹, y ∈ W.grading m → ∀ x, r x = a • x → x ∈ s.twist.weight h →
      let f := packet W s T k y x
      Bounded M N f ∧
      (∀ l j d : ℕ, changeAt M N f l j d ∈ V.grading d ∧ changeAt M N f l j d ∈ part g a ∧
        V.L 1 (changeAt M N f l j (d+1)) =
          ((m:ℂ)-h-l+j+d) • changeAt M N f l j d +
          changeAt M N f (l+1) j d + changeAt M N f l (j+1) d) ∧
      (y ≠ 0 → x ≠ 0 → ∃ l j d, changeAt M N f l j d ≠ 0) ∧
      (y ≠ 0 → x ≠ 0 → W.L 1 y = 0 ∨ lower s x = 0 →
        ∃ d, coefficient W s T k M N d y x ≠ 0) := by
  intro T
  obtain ⟨M,N,pm,pn,bound⟩ := packet_cut (W := W) (s := s) pos per m h
  refine ⟨M,N,pm,pn,fun y hy my x hx wx => ?_⟩
  let f := packet W s T k y x
  have cut := bound y my x wx T k
  have law := packet_law data pos row na ra hy hx base
  have ward := fun l j d => (law l j d).2.2
  refine ⟨cut,fun l j d => ⟨change_mem _ _ _ _ (fun _ _ => (law _ _ d).1),
    change_mem _ _ _ _ (fun _ _ => (law _ _ d).2.1),
    change_ward cut (V.L 1) _ ward l j d⟩,?_,?_⟩
  · intro ny nx
    obtain ⟨d,nd⟩ := packet_live data pos na ra hy hx ny nx my wx base
    by_contra! no
    exact nd (change_injective pm pn cut d (fun l j => no l j d) 0 0)
  · intro ny nx short
    apply change_live pm pn cut (V.L 1) _ ward (packet_live data pos na ra hy hx ny nx my wx base)
    rcases short with sy|sx
    · exact .inl fun l j d => packet_zero (.inl (by rw [pow_succ,End.mul_apply,sy,map_zero])) d
    exact .inr fun l j d => packet_zero (.inr (by rw [pow_succ,End.mul_apply,sx,map_zero])) d

#print axioms actual_change

#print axioms packet_cut
#print axioms packet_law
end MonsterRoute.PowerSectors.Desc
end
