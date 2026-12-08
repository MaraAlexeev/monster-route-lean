import ResidueBounds
import FlipJets

/-! Take the first residue of an ordered triple. Move u through w
and expand the remaining power at their collision. -/
noncomputable section
namespace MonsterRoute.Fractional.Residue
open VOA VOA.VertexOperatorAlgebra VOA.TwistedReduction Module Jet
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M N : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {V : VertexOperatorAlgebra A} {g : Aut V} {n : ℕ} [NeZero n]
    {Y : A →ₗ[ℂ] ℤ → End ℂ M} {f : M →ₗ[ℂ] N}


def Cold (Y : A →ₗ[ℂ] ℤ → End ℂ M) (f : M →ₗ[ℂ] N) (u : A) (t : ℤ) :=
  ∀ q ≤ t, ∀ x, f (Y u q x) = 0

def pair (n : ℕ) (V : VertexOperatorAlgebra A) (Y : A →ₗ[ℂ] ℤ → End ℂ M)
    (f : M →ₗ[ℂ] N) (u v w : A) (x : M) (a l h k m : ℤ) (d r : ℕ) :=
  f (Y (V.smul u (a+r) w) (k+h+(l-a-d-r)*n) (Y v (m+d*n) x))

theorem pair_cut (H : Reads n g Y f) (u v w : A) (x : M) (a l h k m : ℤ) :
    ∃ D, Boxed D (pair n V Y f u v w x a l h k m) := by
  obtain ⟨s,hs⟩ := above H v x m
  obtain ⟨t,ht⟩ := high V u w a
  refine ⟨max s t,fun d r e => ?_⟩
  rcases e with le|le
  · simp [pair,hs d (by omega)]
  · simp [pair,ht r (by omega)]

theorem first (H : Reads n g Y f) {u k} (ok : Allowed g n u k)
    (v w : A) (x : M) (a b l h m : ℤ)
    (low : Cold Y f u ((a+l)*n+k)) :
    wrap n a b h k m (fun t i j => P n Y (view Y f w t) u v x l i j) =
    (-negOnePow a) • J l 1 (fun p => J ((k:ℂ)/n) 1 (fun r =>
      J ((l:ℂ)-p+b) (-1) (fun d => pair n V Y f u v w x a l h k m d (p+r)))) := by
  obtain ⟨D,cut⟩ := pair_cut H u v w x a l h k m
  obtain ⟨s,hs⟩ := below H w h
  obtain ⟨t,ht⟩ := above H v x m
  let G := fun i j d : ℕ =>
    f (Y w (h-((i+j:ℕ):ℤ)*n) (Y u (l*n+(k+i*n)-d*n) (Y v (m+j*n+d*n) x)))
  have gc : ∀ i j d, max s t ≤ i ∨ max s t ≤ j ∨ max s t ≤ d → G i j d = 0 := by
    intro i j d e
    by_cases z : s ≤ i+j
    · exact hs _ z _
    unfold G
    rw [show m+(j:ℤ)*n+d*n = m+((j+d:ℕ):ℤ)*n by push_cast;ring,ht _ (by omega)]
    simp
  change J a (-1) (fun i => J b (-1) (fun j => J l (-1) (G i j))) = _
  rw [flip_three a b l G gc,← Jet.outer _ _ _ _ cut,← scale]
  refine Jet.congr fun d => ?_
  simp_rw [← scale]
  rw [swap ((l:ℂ)-d+(k:ℂ)/n) 1 b (-1)
    (F := fun r j => (-negOnePow a) • pair n V Y f u v w x a l h k m (d+j) r)
    (d := D) (fun r j z => by dsimp only; rw [cut (d+j) r (by omega),smul_zero])]
  refine Jet.congr fun j => ?_
  rw [scale]
  have eq := slide H (ok.shift (l-d)) w (Y v (m+j*n+d*n) x) a (h-j*n)
    (fun q le => low q (le.trans (by
      have z : 0 ≤ (d:ℤ)*n := by positivity
      linarith)))
  refine Eq.trans ?_ (eq.trans ?_)
  · refine Jet.congr fun i => ?_
    unfold G
    rw [show h-((i+j:ℕ):ℤ)*n = h-j*n-i*n by push_cast;ring,
      show l*n+(k+(i:ℤ)*n)-d*n = k+(l-d)*n+i*n by ring]
  rw [shift_ratio,Int.cast_sub,Int.cast_natCast,add_comm ((k:ℂ)/n)]
  apply congrArg ((-negOnePow a) • ·)
  refine Jet.congr fun r => ?_
  unfold pair
  rw [Nat.cast_add,show k+(l-(d:ℤ))*n+(h-j*n)-a*n-r*n = k+h+(l-a-(d+j)-r)*n by ring,
    show m+(j:ℤ)*n+d*n = m+(d+j)*n by ring]

#print axioms first
end MonsterRoute.Fractional.Residue
end
