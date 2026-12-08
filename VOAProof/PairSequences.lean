import ParityQuotient

/-! Record all products of two homogeneous states as a single sequence,
indexed by output weight. Jacobi reduces either input modulo relative
relations, with coefficients independent of the output weight. -/
noncomputable section
namespace MonsterRoute.Parity
open VOA VOA.VertexOperatorAlgebra Module
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A} {g : Aut V}

abbrev Seq (g : Aut V) := ℤ → (A ⧸ rel g)

def row (g : Aut V) (p q : ℤ) (x y : A) : Seq g :=
  fun n => (rel g).mkQ (V.smul x (p+q-n-1) y)

theorem erase_of_control (P : Control g) {a} (fix : g a = a) (i : ℤ) (lo : i ≤ -2) (x) :
    (rel g).mkQ (V.smul a i x) = 0 := by
  simpa using rel_mode P.sq a fix x i lo

private theorem sum_rows (g : Aut V) (q r : ℤ) (a b x : A) (c : ℤ → ℂ)
    (neg : ∀ j < 0, c j = 0) (S : Submodule ℂ (Seq g))
    (small : ∀ j : ℤ, 0 ≤ j → row g q (r-j-1) b (V.smul a j x) ∈ S) :
    (fun n : ℤ => ∑ᶠ j : ℤ, c j • (rel g).mkQ
      (V.smul b (q+(r-j-1)-n-1) (V.smul a j x))) ∈ S := by
  obtain ⟨N,van⟩ := V.toPreVertexAlgebra.smul_eventually_zero a x
  let s := Finset.Icc 0 N
  have m := S.sum_mem (t := s) (fun j hj => S.smul_mem (c j) (small j (Finset.mem_Icc.mp hj).1))
  refine Eq.mp (congrArg (· ∈ S) ?_) m
  funext n
  rw [Finset.sum_apply,finsum_eq_sum_of_support_subset _ (s := s)]
  · rfl
  intro j hj
  rw [Function.mem_support] at hj
  by_cases e : j < 0
  · exact (hj (by rw [neg j e,zero_smul])).elim
  exact Finset.mem_Icc.mpr ⟨by omega,by
    by_contra bad
    exact hj (by rw [van j (by omega),PreVertexAlgebra.smul_zero_right,map_zero,smul_zero])⟩

theorem reduce_left_of_control (P : Control g) {a} (fix : g a = a) {i : ℤ} (lo : i ≤ -2)
    (p q r : ℤ) (b x : A) (S : Submodule ℂ (Seq g))
    (small : ∀ j : ℤ, 0 ≤ j → row g q (p+r-j-1) b (V.smul a j x) ∈ S) :
    row g (p+q-i-1) r (V.smul a i b) x ∈ S := by
  have m := sum_rows g q (p+r) a b x (fun j => negOnePow j * cbz i j)
    (fun j h => by rw [cbz_apply_neg _ h,mul_zero]) S small
  refine Eq.mp (congrArg (· ∈ S) ?_) (S.smul_mem (-negOnePow i) m)
  funext n
  let k := p+q-i-1+r-n-1
  have t := congrArg (rel g).mkQ (V.borcherds a b x i 0 k)
  unfold BL BR at t
  rw [finsum_eq_single _ (0:ℤ) (fun j ne => by rw [cbz_zero_left,ite_eq_right ne,zero_smul]),
    cbz_zero,one_smul,add_zero,zero_add,sub_zero,map_sub,map_smul] at t
  unfold Puv Pvu at t
  rw [map_finsum _ (V.Puv_fin _ _ _ _ _ _),map_finsum _ (V.Pvu_fin _ _ _ _ _ _),
    finsum_eq_zero_of_forall_eq_zero (fun j => by
      rw [map_smul]
      rcases lt_or_ge j 0 with neg|pos
      · rw [cbz_apply_neg _ neg,mul_zero,zero_smul]
      rw [erase_of_control P fix _ (by omega),smul_zero]),zero_sub] at t
  rw [Pi.smul_apply,neg_smul,row,← t]
  congr 2
  apply finsum_congr
  intro j
  rw [map_smul,zero_add,show i+k-j = q+(p+r-j-1)-n-1 by dsimp [k]; ring]

theorem reduce_right_of_control (P : Control g) {a} (fix : g a = a) {i : ℤ} (lo : i ≤ -2)
    (p q r : ℤ) (b x : A) (S : Submodule ℂ (Seq g))
    (small : ∀ j : ℤ, 0 ≤ j → row g (p+q-j-1) r (V.smul a j b) x ∈ S) :
    row g q (p+r-i-1) b (V.smul a i x) ∈ S := by
  obtain ⟨N,van⟩ := V.toPreVertexAlgebra.smul_eventually_zero a b
  let s := Finset.Icc 0 N
  have m := S.sum_mem (t := s) (fun j hj => S.smul_mem (cbz i j) (small j (Finset.mem_Icc.mp hj).1))
  refine Eq.mp (congrArg (· ∈ S) ?_) (S.neg_mem m)
  funext n
  let k := q+(p+r-i-1)-n-1
  have t := congrArg (rel g).mkQ (V.borcherds a b x 0 i k)
  unfold BL Puv Pvu BR at t
  rw [finsum_eq_single _ (0:ℤ) (fun j ne => by rw [cbz_zero_left,ite_eq_right ne,mul_zero,zero_smul]),
    finsum_eq_single _ (0:ℤ) (fun j ne => by rw [cbz_zero_left,ite_eq_right ne,mul_zero,zero_smul]),
    show negOnePow 0 = 1 by simp [negOnePow],cbz_zero,mul_one,one_smul,one_smul,one_smul,
    zero_add,zero_add,sub_zero,sub_zero,add_zero,add_zero,map_sub,erase_of_control P fix i lo,zero_sub,
    map_finsum _ (V.BR_fin _ _ _ _ _ _),neg_eq_iff_eq_neg] at t
  rw [Pi.neg_apply,Finset.sum_apply,row,t,finsum_eq_sum_of_support_subset _ (s := s)]
  · congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [zero_add,map_smul,show i+k-j = p+q-j-1+r-n-1 by dsimp [k]; ring]
    rfl
  intro j hj
  rw [Function.mem_support] at hj
  by_cases e : j < 0
  · exact (hj (by rw [cbz_apply_neg _ e,zero_smul,map_zero])).elim
  exact Finset.mem_Icc.mpr ⟨by omega,by
    by_contra bad
    exact hj (by rw [zero_add,van j (by omega),PreVertexAlgebra.smul_zero_left,smul_zero,map_zero])⟩

theorem erase (P : Pair g) {a} (fix : g a = a) (i : ℤ) (lo : i ≤ -2) (x) :
    (rel g).mkQ (V.smul a i x) = 0 :=
  erase_of_control P.controls fix i lo x

theorem reduce_left (P : Pair g) {a} (fix : g a = a) {i : ℤ} (lo : i ≤ -2)
    (p q r : ℤ) (b x : A) (S : Submodule ℂ (Seq g))
    (small : ∀ j : ℤ, 0 ≤ j → row g q (p+r-j-1) b (V.smul a j x) ∈ S) :
    row g (p+q-i-1) r (V.smul a i b) x ∈ S :=
  reduce_left_of_control P.controls fix lo p q r b x S small

theorem reduce_right (P : Pair g) {a} (fix : g a = a) {i : ℤ} (lo : i ≤ -2)
    (p q r : ℤ) (b x : A) (S : Submodule ℂ (Seq g))
    (small : ∀ j : ℤ, 0 ≤ j → row g (p+q-j-1) r (V.smul a j b) x ∈ S) :
    row g q (p+r-i-1) b (V.smul a i x) ∈ S :=
  reduce_right_of_control P.controls fix lo p q r b x S small

end MonsterRoute.Parity
