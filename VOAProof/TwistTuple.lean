import FractionalIterate

/-! A finite tuple can belong to different twisted modules. Jacobi
still makes the span of the single modes stable in every coordinate. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products
set_option maxHeartbeats 900000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N : ℕ} (T : TwistedModule g N M)

structure Sample (g : Aut V) (N : ℕ) where
  carrier : Type
  [add : AddCommGroup carrier]
  [modC : Module ℂ carrier]
  twist : TwistedModule g N carrier
  simple : ∀ S : Submodule ℂ carrier, (∀ u k x, x ∈ S → twist.YM u k x ∈ S) → S = ⊥ ∨ S = ⊤
  w : ℂ
  low : Bottom twist w
  x : carrier
  mem : x ∈ twist.weight w
  ne : x ≠ 0

attribute [instance] Sample.add Sample.modC
variable {I : Type} [Fintype I] (D : I → Sample g N)
abbrev Tuple (D : I → Sample g N) := ∀ i, (D i).carrier
local notation "P" => Tuple D

def op (u : A) (k : ℤ) : End ℂ P where
  toFun y i := (D i).twist.YM u k (y i)
  map_add' := by intros; funext i; simp
  map_smul' := by intros; funext i; simp

def span (x : P) := Submodule.span ℂ {y | ∃ u k, y = op D u k x}

omit [Fintype I] in
theorem single (x : P) (u k) : op D u k x ∈ span D x := Submodule.subset_span ⟨u,k,rfl⟩

omit [Fintype I] in
theorem initial (x : P) : x ∈ span D x := by
  have t : op D V.vacuum (-N) x = x := by
    funext i
    simp [op,(D i).twist.vacuum_YM]
  simpa only [t] using single D x V.vacuum (-N)

theorem cut (x : P) (u : A) : ∃ K, ∀ k ≥ K, op D u k x = 0 := by
  choose b hb using fun i => (D i).twist.truncation u (x i)
  obtain ⟨K,h⟩ := (Set.finite_range b).bddAbove
  exact ⟨K,fun k e => funext fun i => hb i k ((h (Set.mem_range_self i)).trans e)⟩

theorem double_phase (pos : 0 < N) {j u} (hu : u ∈ g.twistedEigenspace N j)
    (x : P) (v : A) (p q : ℤ) : op D u p (op D v q x) ∈ span D x := by
  have pn : (1:ℤ) ≤ N := by omega
  obtain ⟨b,hb⟩ := cut D x u
  obtain ⟨d,hd⟩ := cut D x v
  induction q using WellFounded.induction (measure fun n => (d-n).toNat).wf generalizing p with
  | h q ih =>
    by_cases high : d ≤ q
    · rw [hd _ high,map_zero]; exact Submodule.zero_mem _
    by_cases ok : (p+j)%(N:ℤ) = 0
    · let l := min (p-b) 0
      let k := p-l*N
      have big : b ≤ k := by
        have t := mul_le_mul_of_nonpos_left pn (show l ≤ 0 from min_le_right _ _)
        rw [mul_one] at t
        dsimp [k,l] at *
        omega
      have hk : (k+j)%(N:ℤ) = 0 := by
        rw [show k+j = p+j-l*N by unfold k; ring,Int.sub_emod,Int.mul_emod_left,sub_zero,Int.emod_emod,ok]
      obtain ⟨r,hr⟩ := V.toPreVertexAlgebra.smul_eventually_zero u v
      let K := (d-q).toNat + (r-l).toNat
      have ge (i : ℕ) : (i:ℤ) ≤ i*(N:ℤ) := by simpa using mul_le_mul_of_nonneg_left pn (Int.natCast_nonneg i)
      have t : op D u (l*N+k) (op D v q x) =
          (∑ i ∈ Finset.range (K+1), cbinom ((k:ℂ)/N) i •
            op D (V.smul u (l+i) v) (k+q-i*N) x) -
          ∑ i ∈ Finset.range K, coeff l (i+1) •
            op D u (l*N+k-(↑(i+1:ℕ):ℤ)*N) (op D v (q+(↑(i+1:ℕ):ℤ)*N) x) := by
        funext a
        simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply]
        exact finite_iterate (D a).twist hu v (x a) l k q hk K
          (fun n hn => congrFun (hb n (big.trans hn)) a)
          (fun i hi => congrFun (hd _ (by have := ge i; dsimp [K] at hi; omega)) a)
          (fun i hi => hr _ (by dsimp [K] at hi; omega))
      rw [show p = l*N+k by unfold k; ring,t]
      exact Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (single D x _ _))
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ih _
          (show (d-(q+(↑(i+1:ℕ):ℤ)*N)).toNat < (d-q).toNat by have := ge (i+1); omega) _))
    · have zero (y : P) : op D u p y = 0 := by
        funext i
        simp [op,(D i).twist.support _ _ hu p ok]
      rw [zero]; exact Submodule.zero_mem _

def stateMap (D : I → Sample g N) (k : ℤ) (y : ∀ i, (D i).carrier) :
    A →ₗ[ℂ] (∀ i, (D i).carrier) where
  toFun u := op D u k y
  map_add' := by intros; funext i; simp [op]
  map_smul' := by intros; funext i; simp [op]

theorem stable (pos : 0 < N) (per : g^N = 1) (x : P) (u k) {y} (hy : y ∈ span D x) :
    op D u k y ∈ span D x := by
  unfold span at hy
  induction hy using Submodule.span_induction with
  | mem y m =>
    obtain ⟨v,q,rfl⟩ := m
    let S := (span D x).comap (stateMap D k (op D v q x))
    have top := split pos per S (fun _ _ h => double_phase D pos h x v k q)
    exact (show u ∈ S by rw [top]; trivial)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul c _ _ a => rw [map_smul]; exact Submodule.smul_mem _ _ a

#print axioms stable
end MonsterRoute.Fractional
