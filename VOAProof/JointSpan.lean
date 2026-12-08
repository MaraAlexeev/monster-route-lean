import TwistIterate

/-! Single modes span the joint cyclic submodule of a finite tuple,
including when its components come from different twisted modules.
The proof uses the same finite Jacobi identity in every coordinate. -/
noncomputable section
namespace MonsterRoute.Twist
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 800000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} (T : TwistedModule g 2 M)
variable {N I : Type} [AddCommGroup N] [Module ℂ N] [Fintype I]
    (S : TwistedModule g 2 N)
local notation "P" => (I → M) × N

def op (u : A) (k : ℤ) : End ℂ P where
  toFun x := (fun i => T.YM u k (x.1 i), S.YM u k x.2)
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

def cyclic (x : P) : Submodule ℂ P :=
  Submodule.span ℂ {y | ∃ u k, y = op T S u k x}

omit [Fintype I] in
theorem single (x : P) (u k) : op T S u k x ∈ cyclic T S x :=
  Submodule.subset_span ⟨_,_,rfl⟩

omit [Fintype I] in
theorem seed (x : P) : x ∈ cyclic T S x := by
  have e : op T S V.vacuum (-2) x = x := by
    ext <;> simp [op,T.vacuum_YM,S.vacuum_YM]
  simpa only [e] using single T S x V.vacuum (-2)

theorem trunc (x : P) (u) : ∃ K, ∀ k, K ≤ k → op T S u k x = 0 := by
  classical
  choose b hb using fun i => T.truncation u (x.1 i)
  obtain ⟨d,hd⟩ := S.truncation u x.2
  refine ⟨d + (Finset.univ.sup fun i => (b i-d).toNat : ℕ),fun k hk => Prod.ext
    (funext fun i => hb i k ?_) (hd k (by omega))⟩
  have := Finset.le_sup (f := fun j => (b j-d).toNat) (Finset.mem_univ i)
  omega

omit [Fintype I] in
theorem iterate_joint {j u} (hu : u ∈ g.twistedEigenspace 2 j) (v : A) (x : P)
    (l k q : ℤ) (hk : (k+j)%2 = 0) (D : ℕ)
    (cutU : ∀ n, k ≤ n → op T S u n x = 0)
    (cutV : ∀ i : ℕ, D+1 ≤ i → op T S v (q+i*2) x = 0)
    (cutP : ∀ i : ℕ, D+1 ≤ i → V.smul u (l+i) v = 0) :
    op T S u (l*2+k) (op T S v q x) =
      (∑ i ∈ Finset.range (D+1), cbinom ((k:ℂ)/2) i •
        op T S (V.smul u (l+i) v) (k+q-i*2) x) -
      ∑ i ∈ Finset.range D, coeff l (i+1) •
        op T S u (l*2+k-(↑(i+1:ℕ):ℤ)*2) (op T S v (q+(↑(i+1:ℕ):ℤ)*2) x) := by
  apply Prod.ext
  · funext a
    have t := finite_iterate T hu v (x.1 a) l k q hk D
      (fun n h => congrArg (fun y : P => y.1 a) (cutU n h))
      (fun i h => congrArg (fun y : P => y.1 a) (cutV i h)) cutP
    simp only [Prod.fst_sub,Prod.fst_sum,Prod.smul_fst,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply]
    exact t
  · have t := finite_iterate S hu v x.2 l k q hk D
      (fun n h => congrArg Prod.snd (cutU n h)) (fun i h => congrArg Prod.snd (cutV i h)) cutP
    simp only [Prod.snd_sub,Prod.snd_sum,Prod.smul_snd]
    exact t

theorem double_eigen {j u} (hu : u ∈ g.twistedEigenspace 2 j) (v : A) (x : P) (p q : ℤ) :
    op T S u p (op T S v q x) ∈ cyclic T S x := by
  obtain ⟨b,hb⟩ := trunc T S x u
  obtain ⟨d,hd⟩ := trunc T S x v
  induction q using WellFounded.induction (measure fun n => (d-n).toNat).wf generalizing p with
  | h q ih =>
    by_cases high : d ≤ q
    · rw [hd _ high,map_zero]; exact Submodule.zero_mem _
    by_cases ok : (p+j)%2 = 0
    · let l := min (p-b) 0
      let k := p-l*2
      have big : b ≤ k := by dsimp [k,l]; omega
      have hk : (k+j)%2 = 0 := by dsimp [k]; omega
      obtain ⟨r,hr⟩ := V.toPreVertexAlgebra.smul_eventually_zero u v
      let D := (d-q).toNat + (r-l).toNat
      have eq : p = l*2+k := by dsimp [k]; ring
      rw [eq,iterate_joint T S hu v x l k q hk D (fun n hn => hb n (big.trans hn))
        (fun i hi => hd _ (by dsimp [D] at hi; omega))
        (fun i hi => hr _ (by dsimp [D] at hi; omega))]
      apply Submodule.sub_mem
      · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (single T S x _ _)
      · refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ih _
          (show (d-(q+(↑(i+1:ℕ):ℤ)*2)).toNat < (d-q).toNat by omega) _)
    · have z (y : P) : op T S u p y = 0 := by
        ext <;> simp [op,T.support j u hu p (by simpa using ok),S.support j u hu p (by simpa using ok)]
      rw [z]; exact Submodule.zero_mem _

theorem stable_span (hg : g^2 = 1) (x : P) (u k) {y} (hy : y ∈ cyclic T S x) :
    op T S u k y ∈ cyclic T S x := by
  unfold cyclic at hy
  induction hy using Submodule.span_induction with
  | mem y m =>
    obtain ⟨v,q,rfl⟩ := m
    have add (a b) (t : P) : op T S (a+b) k t = op T S a k t + op T S b k t := by
      ext <;> simp [op]
    rw [← DoubleCover.split g u,add]
    exact Submodule.add_mem _ (double_eigen T S (fixed_eigen (DoubleCover.fixed hg u)) _ _ _ _)
      (double_eigen T S (odd_eigen (DoubleCover.anti hg u)) _ _ _ _)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul c _ _ a => rw [map_smul]; exact Submodule.smul_mem _ _ a

#print axioms stable_span
end MonsterRoute.Twist
