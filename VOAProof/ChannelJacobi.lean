import ChannelTerms
import ChannelShift

/-! A denominator-independent bridge from analytic association to
the exact twisted Jacobi identity in VOA.Modularity.Twisted. -/
noncomputable section
namespace MonsterRoute.Channels
open VOA VOA.VertexOperatorAlgebra Module VOA.Classification.COne.McRaeO5b
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    (V : VertexOperatorAlgebra A) (Y : A →ₗ[ℂ] ℤ → End ℂ M)
    (N : ℕ) (u v : A) (x : M) (f : M →ₗ[ℂ] ℂ)

def MatchAt (k t : ℤ) : Prop :=
  Matches ((k:ℂ)/N) (outer Y N u v x f k t) (inner Y N u v x f k t)
    (iterated V Y N u v x f t)

theorem change_index (pos : 0 < N) (k t a : ℤ) (h : MatchAt V Y N u v x f k t) :
    MatchAt V Y N u v x f (k+a*N) t := by
  unfold MatchAt at *
  have n : (N:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [show ((↑(k+a*(N:ℤ)):ℂ)/N) = (k:ℂ)/N + (a:ℂ) by push_cast;field_simp]
  have s : outer Y N u v x f (k+a*N) t = fun i => outer Y N u v x f k t (i-a) := by
    funext i;unfold outer
    rw [show k+a*(N:ℤ)-(i+1)*N = k-(i-a+1)*N by ring,
      show t-(k+a*(N:ℤ))+(i+1)*N = t-k+(i-a+1)*N by ring]
  have r : inner Y N u v x f (k+a*N) t = fun i => inner Y N u v x f k t (i-a) := by
    funext i;unfold inner
    rw [show k+a*(N:ℤ)-(i+1)*N = k-(i-a+1)*N by ring,
      show t-(k+a*(N:ℤ))+(i+1)*N = t-k+(i-a+1)*N by ring]
  rw [s,r]
  exact h.translate_by a

theorem evaluated (pos : 0 < N) (cut : Truncated Y) (l k m : ℤ)
    (h : MatchAt V Y N u v x f k (k+m+l*N)) :
    f ((∑ᶠ i, direct Y N u v x l k m i) - negOnePow l •
      (∑ᶠ i, direct Y N v u x l m k i)) = f (∑ᶠ i, back V Y N u v x l k m i) := by
  obtain ⟨⟨_,a⟩,⟨_,b⟩,⟨_,c⟩⟩ := bounds V Y N u v x f pos cut k (k+m+l*N)
  have e := residue a b c h l
  rw [map_sub,map_smul,smul_eq_mul,map_finsum f (direct_fin Y N u v x pos cut l k m),
      map_finsum f (direct_fin Y N v u x pos cut l m k),map_finsum f (back_fin V Y N u v x l k m)]
  unfold resInf resZero shift at e
  refine Eq.trans ?_ (e.trans ?_)
  · congr 1
    · refine finsum_congr fun i => ?_
      rw [direct,map_smul,smul_eq_mul,outer]
      ring_nf
    · congr 1
      refine finsum_congr fun i => ?_
      rw [direct,map_smul,smul_eq_mul,inner]
      ring_nf
  · refine finsum_congr fun i => ?_
    rw [back,map_smul,smul_eq_mul,iterated]
    ring_nf

def Separates (L : Set (M →ₗ[ℂ] ℂ)) : Prop :=
  ∀ a b : M, (∀ f ∈ L, f a = f b) → a = b

theorem jacobi (pos : 0 < N) (cut : Truncated Y) {L : Set (M →ₗ[ℂ] ℂ)} (sep : Separates L)
    (j : ℕ) (h : ∀ t, ∀ f ∈ L, MatchAt V Y N u v x f (-(j:ℤ)) t)
    (l k m : ℤ) (hk : (k+j)%(N:ℤ)=0) : Identity V Y N u v x l k m := by
  obtain ⟨a,e⟩ := Int.dvd_of_emod_eq_zero hk
  have t : k = -(j:ℤ)+a*N := by linarith
  rw [t,identity_iff V Y N u v x pos cut]
  apply sep
  intro f hf
  exact evaluated V Y N u v x f pos cut _ _ _ (change_index V Y N u v x f pos _ _ a (h _ f hf))

#print axioms jacobi
end MonsterRoute.Channels
