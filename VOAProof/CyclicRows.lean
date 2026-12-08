import OneIntertwiner
import FixedCofinite
import PrimitiveMatch

/-! A version of the sequence argument in PairSequences, FiniteRows
and RowSupport for two specified phases. Only erasure of deep fixed
modes is needed in the two Borcherds reductions. This keeps the
original involution modules available independently. -/
noncomputable section
namespace MonsterRoute.CyclicFinite
open VOA VOA.VertexOperatorAlgebra Module Products Parity
open scoped TensorProduct
set_option maxHeartbeats 1500000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {g : Aut V} {n : ℕ} {a b : ℂ}

def Erase (g : Aut V) : Prop :=
  ∀ {u}, g u = u → ∀ i : ℤ, i ≤ -2 → ∀ x, (rel g).mkQ (V.smul u i x) = 0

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

private theorem left (P : Erase g) {a} (fix : g a = a) {i : ℤ} (lo : i ≤ -2)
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
      rw [P fix _ (by omega),smul_zero]),zero_sub] at t
  rw [Pi.smul_apply,neg_smul,row,← t]
  congr 2
  apply finsum_congr
  intro j
  rw [map_smul,zero_add,show i+k-j = q+(p+r-j-1)-n-1 by dsimp [k]; ring]

private theorem right (P : Erase g) {a} (fix : g a = a) {i : ℤ} (lo : i ≤ -2)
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
    zero_add,zero_add,sub_zero,sub_zero,add_zero,add_zero,map_sub,P fix i lo,zero_sub,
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

private theorem peel (pos : 0 < n) (per : g^n = 1) (pr : IsPrimitiveRoot a n)
    {d : ℤ} {v} (m : v ∈ rel g) (h : v ∈ V.grading d) (o : v ∈ part g a)
    (S : Submodule ℂ A)
    (each : ∀ (p q i : ℤ) (u x : A), u ∈ V.grading p → x ∈ V.grading q →
      g u = u → x ∈ part g a → i ≤ -2 → p+q-i-1 = d → V.smul u i x ∈ S) : v ∈ S := by
  have nz := pr.ne_zero pos.ne'
  have t : ∀ y ∈ rel g, avg g n a (piHom V d y) ∈ S := by
    intro y hy
    induction hy using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ l r => rw [map_add,map_add];exact S.add_mem l r
    | smul c _ _ p => rw [map_smul,map_smul];exact S.smul_mem _ p
    | mem _ e =>
      obtain ⟨u,x,p,q,i,hu,hx,fix,lo,rfl⟩ := e
      have z := V.smul_mem_grading hu hx i
      by_cases eq : p+q-i-1 = d
      · subst d
        rw [piHom_of_mem V z,avg_act _ _ _ fix]
        exact each _ _ _ _ _ hu (avg_grade hx _ _ _) fix (avg_mem per nz pr.pow_eq_one x) lo rfl
      rw [piHom_of_mem_ne V eq z,map_zero]
      exact S.zero_mem
  simpa only [piHom_of_mem V h,avg_self pos nz o] using t v m

private theorem stable {u x} (fix : g u = u) (m : x ∈ part g a) (i) :
    V.smul u i x ∈ part g a := by
  rw [mem,g.map_smul',fix,mem.mp m,V.smul_smul_right]

def pairs (g : Aut V) (a b : ℂ) : Submodule ℂ (Seq g) :=
  Submodule.span ℂ {s | ∃ p q x y, x ∈ V.grading p ∧ y ∈ V.grading q ∧
    x ∈ part g a ∧ y ∈ part g b ∧ s = row g p q x y}

def Cut (g : Aut V) (a : ℂ) (N : ℕ) : Prop :=
  ∀ d : ℤ, N ≤ d → ∀ v ∈ V.grading d, v ∈ part g a → v ∈ rel g

private theorem reduce (P : Erase g) (pos : 0 < n) (per : g^n = 1)
    (pa : IsPrimitiveRoot a n) (pb : IsPrimitiveRoot b n)
    (N : ℕ) (ha : Cut g a N) (hb : Cut g b N)
    (S : Submodule ℂ (Seq g))
    (base : ∀ p q : ℤ, 0 ≤ p → p < N → 0 ≤ q → q < N →
      ∀ x ∈ V.grading p, ∀ y ∈ V.grading q, row g p q x y ∈ S) :
    pairs g a b ≤ S := by
  rw [pairs,Submodule.span_le]
  rintro _ ⟨p,q,x,y,hx,hy,ox,oy,rfl⟩
  change row g p q x y ∈ S
  suffices ∀ d : ℕ, ∀ (p q : ℤ) (x y : A), p+q ≤ d →
      x ∈ V.grading p → y ∈ V.grading q → x ∈ part g a → y ∈ part g b → row g p q x y ∈ S from
    this (p+q).toNat p q x y (by omega) hx hy ox oy
  clear p q x y hx hy ox oy
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro p q x y le hx hy ox oy
    rcases lt_or_ge p 0 with neg|px
    · rw [V.positivity p neg,Submodule.mem_bot] at hx
      rw [hx]
      exact show bil g p q 0 y ∈ S by simp
    rcases lt_or_ge q 0 with neg|py
    · rw [V.positivity q neg,Submodule.mem_bot] at hy
      rw [hy]
      exact show bil g p q x 0 ∈ S by simp
    by_cases dx : x = 0
    · rw [dx]; exact show bil g p q 0 y ∈ S by simp
    by_cases dy : y = 0
    · rw [dy]; exact show bil g p q x 0 ∈ S by simp
    rcases lt_or_ge p N with low|big
    · rcases lt_or_ge q N with l|b
      · exact base p q px low py l x hx y hy
      refine peel pos per pb (hb q b y hy oy) hy oy (S.comap (bil g p q x)) ?_
      intro r t i a u ha hu fix odd lo eq
      subst q
      apply right P fix lo r p t x u S
      intro j hj
      have nn : 0 ≤ r+t-i-1 := by omega
      by_cases z : u = 0
      · rw [z]; exact show bil g _ _ _ 0 ∈ S by simp
      have nt : 0 ≤ t := le_of_not_gt fun e => z (by rwa [V.positivity _ e,Submodule.mem_bot] at hu)
      have nr : 0 ≤ r ∨ a = 0 := by
        rcases le_or_gt 0 r with e|e
        · exact .inl e
        · exact .inr (by rwa [V.positivity _ e,Submodule.mem_bot] at ha)
      rcases nr with nr|rfl
      · exact ih (d-1) (by omega) _ _ _ _ (by omega) (V.smul_mem_grading ha hx j) hu (stable fix ox j) odd
      · rw [PreVertexAlgebra.smul_zero_left]; exact show bil g _ _ 0 u ∈ S by simp
    · refine peel pos per pa (ha p big x hx ox) hx ox (S.comap ((bil g p q).flip y)) ?_
      intro r t i a u ha hu fix odd lo eq
      subst p
      apply left P fix lo r t q u y S
      intro j hj
      by_cases z : u = 0
      · rw [z]; exact show bil g _ _ 0 _ ∈ S by simp
      by_cases w : a = 0
      · rw [w,PreVertexAlgebra.smul_zero_left]; exact show bil g _ _ u 0 ∈ S by simp
      have nt : 0 ≤ t := le_of_not_gt fun e => z (by rwa [V.positivity _ e,Submodule.mem_bot] at hu)
      have nr : 0 ≤ r := le_of_not_gt fun e => w (by rwa [V.positivity _ e,Submodule.mem_bot] at ha)
      exact ih (d-1) (by omega) _ _ _ _ (by omega) hu (V.smul_mem_grading ha hy j) odd (stable fix oy j)

theorem finite_pairs (P : Erase g) (pos : 0 < n) (per : g^n = 1)
    (pa : IsPrimitiveRoot a n) (pb : IsPrimitiveRoot b n)
    (N : ℕ) (ha : Cut g a N) (hb : Cut g b N) : FiniteDimensional ℂ (pairs g a b) := by
  let S := ⨆ i : Fin N, ⨆ j : Fin N, LinearMap.range (block g i.val j.val)
  let _ : ∀ n, FiniteDimensional ℂ (V.grading n) := V.finrank
  have : FiniteDimensional ℂ S := by unfold S; infer_instance
  have sub : pairs g a b ≤ S := by
    apply reduce P pos per pa pb N ha hb
    intro p q np lp nq lq x hx y hy
    obtain ⟨a,rfl⟩ : ∃ a : Fin N, p = (a.val : ℤ) := ⟨⟨p.toNat,by omega⟩,by simp [np]⟩
    obtain ⟨b,rfl⟩ : ∃ b : Fin N, q = (b.val : ℤ) := ⟨⟨q.toNat,by omega⟩,by simp [nq]⟩
    apply (le_iSup₂_of_le a b le_rfl : LinearMap.range (block g a.val b.val) ≤ S)
    exact ⟨(⟨x,hx⟩ : V.grading _) ⊗ₜ[ℂ] (⟨y,hy⟩ : V.grading _),by simp [block]; rfl⟩
  exact FiniteDimensional.of_injective (Submodule.inclusion sub) (Submodule.inclusion_injective sub)

theorem invariant (g : Aut V) (a b : ℂ) : ∀ f ∈ pairs g a b, countWeight g f ∈ pairs g a b := by
  change pairs g a b ≤ (pairs g a b).comap (countWeight g)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨p,q,x,y,hx,hy,ox,oy,rfl⟩
  change countWeight g (row g p q x y) ∈ pairs g a b
  rw [count_row]
  exact (pairs g a b).add_mem (Submodule.subset_span ⟨p+1,q,V.toPreVertexAlgebra.T x,y,V.T_mem_grading hx,hy,
    by rw [mem,aut_D,mem.mp ox,map_smul],oy,rfl⟩) ((pairs g a b).smul_mem _ (Submodule.subset_span
      ⟨p,q,x,y,hx,hy,ox,oy,rfl⟩))

theorem row_bound (P : Erase g) (pos : 0 < n) (per : g^n = 1)
    (pa : IsPrimitiveRoot a n) (pb : IsPrimitiveRoot b n)
    (N : ℕ) (ha : Cut g a N) (hb : Cut g b N) :
    ∃ N : ℤ, ∀ n > N, ∀ f ∈ pairs g a b, f n = 0 := by
  have := finite_pairs P pos per pa pb N ha hb
  let T := (countWeight g).restrict (invariant g a b)
  have fin := (End.finite_hasEigenvalue T.dualMap).preimage
    (Set.injOn_of_injective (Int.cast_injective (α := ℂ)))
  obtain ⟨N,hN⟩ := fin.bddAbove
  refine ⟨N,fun n big f hf => ?_⟩
  by_contra bad
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ bad
  let e : Module.Dual ℂ (pairs g a b) :=
    l ∘ₗ (LinearMap.proj n) ∘ₗ (pairs g a b).subtype
  apply (not_le_of_gt big)
  apply hN
  apply End.hasEigenvalue_of_hasEigenvector (x := e)
  refine ⟨End.mem_eigenspace_iff.mpr ?_,?_⟩
  · ext u
    exact map_smul l (n : ℂ) (u.val n)
  · intro z
    have t := LinearMap.congr_fun z ⟨f,hf⟩
    change l (f n) = 0 at t
    exact one_ne_zero (hl.symm.trans t)

#print axioms row_bound
end MonsterRoute.CyclicFinite
