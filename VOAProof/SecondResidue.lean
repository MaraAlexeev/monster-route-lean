import FirstResidue
import ResidueWords

/-! At the second collision the order is reversed. Both fractional
powers survive and the same observation is used at each total degree. -/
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


theorem parity (a b : ℤ) (p : ℕ) :
    negOnePow (a-p+b) = negOnePow a * negOnePow b * (-1:ℂ)^p := by
  rw [sub_eq_add_neg,negOnePow_add,negOnePow_add,negOnePow_neg',negOnePow_natCast]
  ring

theorem second (H : Reads n g Y f) {u v k m} (ok : Allowed g n u k) (ov : Allowed g n v m)
    (w : A) (x : M) (a b l h : ℤ)
    (la : Cold Y f u ((a+l)*n+k)) (lb : Cold Y f v ((b+l)*n+m)) :
    wrap n a b h k m (fun t i j => P n Y (view Y f w t) u v x l i j) =
      (negOnePow a * negOnePow b * negOnePow l) •
      mean ((m:ℂ)/n) ((k:ℂ)/n) (word V (last n Y f x h k m a b) v u w b a l) := by
  let L := last n Y f x h k m a b
  let F := fun i j : ℕ => L j (V.smul v (l+b+j-i) (V.smul u (a+i) w))
  obtain ⟨D,c⟩ := nested V v u w a (l+b)
  have cut : Boxed D F := fun i j z => by simp [F,c i j z]
  obtain ⟨d,wd⟩ := word_box V L v u w b a l
  have e : mean ((m:ℂ)/n) ((k:ℂ)/n) (word V L v u w b a l) =
      J l (-1) (fun p => J ((k:ℂ)/n) 1 (fun r => J ((m:ℂ)/n) 1 (fun q => F (p+r) (r+q)))) := by
    rw [Jet.finish_outer _ _ _ _ cut]
    refine (Jet.swap _ _ _ _ wd).trans (Jet.congr fun r => Jet.congr fun q => Jet.congr fun p => ?_)
    unfold F
    rw [add_comm q r,show l+b+((r+q:ℕ):ℤ)-((p+r:ℕ):ℤ) = l+(b+q)-p by omega,
      show a+((p+r:ℕ):ℤ) = a+r+p by omega]
  rw [first H ok v w x a b l h m la,e,← Jet.sign]
  rw [← Jet.scale,← Jet.scale]
  refine Jet.congr fun p => ?_
  rw [smul_smul,← Jet.scale,← Jet.scale]
  refine Jet.congr fun r => ?_
  have step := slide H ov (V.smul u (a+((p+r:ℕ):ℤ)) w) x (l-p+b)
    (k+h+(l-a-((p+r:ℕ):ℤ))*n)
    (fun t le => lb t (le.trans (by
      have z : 0 ≤ (p:ℤ)*n := by positivity
      linarith)))
  rw [Int.cast_add,Int.cast_sub,Int.cast_natCast,parity] at step
  have eq : J ((l:ℂ)-p+b) (-1) (fun d => pair n V Y f u v w x a l h k m d (p+r)) =
      (- (negOnePow l * negOnePow b * (-1:ℂ)^p)) •
      J ((m:ℂ)/n) 1 (fun q => F (p+r) (r+q)) := by
    refine Eq.trans ?_ (step.trans ?_)
    · refine Jet.congr fun d => ?_
      unfold pair
      rw [show k+h+(l-a-(d:ℤ)-((p+r:ℕ):ℤ))*n = k+h+(l-a-((p+r:ℕ):ℤ))*n-d*n by ring]
    apply congrArg ((- (negOnePow l * negOnePow b * (-1:ℂ)^p)) • ·)
    refine Jet.congr fun q => ?_
    simp only [F,L,last,LinearMap.coe_mk,AddHom.coe_mk,Nat.cast_add]
    rw [show l-(p:ℤ)+b+q = l+b+(r+q)-(p+r) by ring,
      show m+(k+h+(l-a-((p:ℤ)+r))*n)-(l-p+b)*n-q*n = h+k+m-(a+b+(r+q))*n by ring]
  rw [eq]
  module

#print axioms second
end MonsterRoute.Fractional.Residue
end
