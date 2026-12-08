import DescendantSeries

/-! The change of coordinates cannot kill the series of any nonzero
homogeneous pair. Separate the extreme diagonal by a polynomial in
the operator sending f(d) to L₁ f(d+1) − d f(d). -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}


private theorem separate {ι : Type} (t : Finset ι) (L : End ℂ A)
    (e : ι → ℂ) (v : ι → ℕ → A)
    (law : ∀ i d, L (v i (d+1)) = (e i+d) • v i d)
    (zero : ∀ d, ∑ i ∈ t, v i d = 0) (c : ℂ) (u : Finset ℂ) :
    ∃ w : ℂ → ℂ, w c ≠ 0 ∧ (∀ a ∈ u, a ≠ c → w a = 0) ∧
      ∀ d, ∑ i ∈ t, w (e i) • v i d = 0 := by
  classical
  induction u using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,one_ne_zero,by simp,by simpa⟩
  | @insert a u _ ih =>
    obtain ⟨w,ne,van,eq⟩ := ih
    by_cases ac : a = c
    · subst a
      exact ⟨w,ne,by
        intro b hb bc
        exact van b ((mem_insert.mp hb).resolve_left bc) bc,eq⟩
    refine ⟨fun b => (b-a)*w b,mul_ne_zero (sub_ne_zero.mpr (Ne.symm ac)) ne,?_,?_⟩
    · intro b hb bc
      rcases mem_insert.mp hb with rfl|h
      · simp
      simp [van b h bc]
    · intro d
      have h : L (∑ i ∈ t, w (e i) • v i (d+1)) -
          (a+d) • (∑ i ∈ t, w (e i) • v i d) = 0 := by rw [eq,eq,map_zero,smul_zero,sub_self]
      rw [map_sum,smul_sum,← sum_sub_distrib] at h
      refine Eq.trans (sum_congr rfl ?_) h
      intro i _
      rw [map_smul,law]
      module

theorem extreme {M N p : ℕ} (hp : p < M) (pn : 0 < N)
    (f : Table A) (L : End ℂ A) (c : ℂ)
    (law : ∀ l j d, L (f l j (d+1)) = (c-l+j+d) • f l j d)
    (above : ∀ l, p < l → ∀ j d, f l j d = 0) (live : ∃ d, f p 0 d ≠ 0) :
    ∃ d, changeAt M N f 0 0 d ≠ 0 := by
  classical
  by_contra! no
  let t := range M ×ˢ range N
  let e := fun i : ℕ × ℕ => c-i.1+i.2
  let v := fun (i : ℕ × ℕ) (d : ℕ) => coeff i.1 • coeff i.2 • f i.1 i.2 d
  have zero (d : ℕ) : ∑ i ∈ t, v i d = 0 := by
    simpa [t,v,sum_product,changeAt,apply_fold,smul_sum] using no d
  obtain ⟨w,ne,van,eq⟩ := separate t L e v (by
    intro i d
    dsimp [v,e]
    rw [map_smul,map_smul,law]
    module) zero (e (p,0)) (t.image e)
  obtain ⟨d,nd⟩ := live
  have u := eq d
  rw [sum_eq_single_of_mem (p,0) (mem_product.mpr ⟨mem_range.mpr hp,mem_range.mpr pn⟩)] at u
  · have pos (j : ℕ) : coeff j ≠ 0 := by exact div_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast (Nat.factorial_pos j).ne')
    exact (smul_ne_zero ne (smul_ne_zero (pos p) (smul_ne_zero (pos 0) nd))) u
  · rintro ⟨l,j⟩ hi neq
    by_cases lt : p < l
    · simp [v,above l lt]
    have diff : e (l,j) ≠ e (p,0) := by
      intro h
      simp only [e,Nat.cast_zero,add_zero] at h
      have q : (p:ℂ)+j = l := by linear_combination h
      have r : p+j = l := by exact_mod_cast q
      exact neq (Prod.ext (by dsimp; omega) (by dsimp; omega))
    rw [van _ (mem_image_of_mem e hi) diff,zero_smul]

/-- No quasi-primary restriction. Choose the last surviving descendant
of y. Its pairing with the original x is the unique extreme diagonal. -/
theorem all_pairs (data : ThreePoints F Q s r P z b) (pos : 0 < n)
    (row : Row s r) (na : a ≠ 0) (ra : a^n = 1)
    {y x} (hy : y ∈ part z b⁻¹) (hx : r x = a • x)
    (ny : y ≠ 0) (nx : x ≠ 0) {m h} (my : y ∈ W.grading m) (wx : x ∈ s.twist.weight h)
    {k : ℤ} (base : (k:ℂ)/n = h-m-1)
    {M N : ℕ} (hm : m.toNat < M) (pn : 0 < N) :
    ∃ d, coefficient W s (Classical.choose (data a na ra)) k M N d y x ≠ 0 := by
  classical
  let t := (range M).filter fun l => (W.L 1 ^ l) y ≠ 0
  have nt : t.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa⟩⟩
  let p := t.max' nt
  obtain ⟨inM,np⟩ := mem_filter.mp (t.max'_mem nt)
  have hp : p < M := mem_range.mp inM
  have above (l : ℕ) (lt : p < l) : (W.L 1 ^ l) y = 0 := by
    by_cases hm' : l < M
    · by_contra nz
      exact lt.not_ge (t.le_max' l (mem_filter.mpr ⟨mem_range.mpr hm',nz⟩))
    exact W.L_one_pow_eq_zero my (by omega)
  have law := packet_law data pos row na ra hy hx base
  apply extreme hp pn (packet W s (Classical.choose (data a na ra)) k y x)
    (V.L 1) ((m:ℂ)-h) (fun l j d => (law l j d).2.2)
    (fun l lt _ d => packet_zero (.inl (above l lt)) d)
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have offset : ((k+(p:ℤ)*n:ℤ):ℂ)/n = h-((m-(p:ℤ):ℤ):ℂ)-1 := by
    push_cast
    rw [add_div,base,mul_div_cancel_right₀ _ nn]
    ring
  simpa [packet] using packet_live data pos na ra (L_phase 1 hy p) hx np nx
    (W.L_one_pow_mem my p) wx offset

#print axioms extreme
#print axioms all_pairs
end MonsterRoute.PowerSectors.Desc
end
