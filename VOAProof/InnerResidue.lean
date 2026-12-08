import SecondResidue

/-! For the iterate, first expand at u=v and slide the resulting
state through the observer. This gives the third term of Borcherds. -/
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


def collision (n : ℕ) (V : VertexOperatorAlgebra A) (Y : A →ₗ[ℂ] ℤ → End ℂ M)
    (f : M →ₗ[ℂ] N) (u v w : A) (x : M) (l h k m : ℤ) (d r : ℕ) :=
  f (Y w (h-d*n) (Y (V.smul u (l+r) v) (k+m+((d:ℤ)-r)*n) x))

private theorem sign_back (a : ℂ) (F : ℕ → N) :
    J a 1 F = J a (-1) (fun p => (-1:ℂ)^p • F p) := by
  rw [← Jet.sign]
  refine Jet.congr fun p => ?_
  rw [smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]

theorem inner_slide (H : Reads n g Y f) {u v k m} (ok : Allowed g n u k) (ov : Allowed g n v m)
    (w : A) (x : M) (a b l h : ℤ)
    (low : ∀ t : ℕ, Cold Y f (V.smul u (l+t) v) ((a+b)*n+(k+m))) :
    wrap n a b h k m (fun t i j => I n V Y (view Y f w t) u v x l i j) =
      (-(negOnePow a * negOnePow b)) •
      mean ((k:ℂ)/n) ((m:ℂ)/n) (tree V (last n Y f x h k m a b) u v w a b l) := by
  let L := last n Y f x h k m a b
  let F := fun i j : ℕ => L j (V.smul (V.smul u (l+i) v) (a+b+j-i) w)
  obtain ⟨D,c⟩ := iterated V u v w l (a+b)
  have cut : Boxed D F := fun i j z => by simp [F,c i j z]
  have e : mean ((k:ℂ)/n) ((m:ℂ)/n) (tree V L u v w a b l) =
      J a 1 (fun p => J ((k:ℂ)/n) 1 (fun r =>
        J ((k:ℂ)/n+(m:ℂ)/n-r) 1 (fun q => F (p+r) (r+q)))) := by
    rw [Jet.finish_inner _ _ _ _ cut]
    refine Jet.congr fun i => Jet.congr fun j => Jet.congr fun t => ?_
    unfold F
    rw [show a+b+((i+j:ℕ):ℤ)-t = a+i+(b+j)-t by omega]
  obtain ⟨s,hs⟩ := below H w h
  obtain ⟨t,ht⟩ := high V u v l
  have cc : Boxed (max s t) (collision n V Y f u v w x l h k m) := by
    intro d r z
    rcases z with le|le
    · exact hs d (by omega) _
    · simp [collision,ht r (by omega)]
  trans J a (-1) (fun i => J b (-1) (fun j => J ((k:ℂ)/n+i) 1
    (fun r => collision n V Y f u v w x l h k m (i+j) r)))
  · refine Jet.congr fun i => Jet.congr fun j => ?_
    dsimp only [I]
    rw [shift_ratio]
    refine Jet.congr fun r => ?_
    dsimp only [collision]
    rw [show k+(i:ℤ)*n+(m+j*n)-r*n = k+m+(((i+j:ℕ):ℤ)-r)*n by push_cast;ring]
    rfl
  rw [Jet.inner _ _ _ _ cc,e,sign_back,← Jet.scale]
  refine Jet.congr fun p => ?_
  rw [smul_smul,← Jet.scale]
  refine Jet.congr fun r => ?_
  have step := slide H ((ok.product ov (l+((p+r:ℕ):ℤ))).shift (-(r:ℤ))) w x (a-p+b) (h-p*n)
    (fun q le => low (p+r) q (le.trans (by
      have z : 0 ≤ (p:ℤ)*n := by positivity
      have y : 0 ≤ (r:ℤ)*n := by positivity
      linarith)))
  rw [Int.cast_add,Int.cast_sub,Int.cast_natCast,parity,shift_ratio,Int.cast_add,
    Int.cast_neg,Int.cast_natCast,add_div,← sub_eq_add_neg] at step
  refine Eq.trans ?_ (step.trans ?_)
  · refine Jet.congr fun d => ?_
    dsimp only [collision]
    rw [show h-((p+d:ℕ):ℤ)*n = h-p*n-d*n by push_cast;ring,
      show k+m+(((p+d:ℕ):ℤ)-((p+r:ℕ):ℤ))*n = k+m+(-(r:ℤ))*n+d*n by push_cast;ring]
  rw [neg_mul (negOnePow a * negOnePow b) ((-1:ℂ)^p)]
  apply congrArg ((-(negOnePow a * negOnePow b * (-1:ℂ)^p)) • ·)
  refine Jet.congr fun q => ?_
  simp only [F,L,last,LinearMap.coe_mk,AddHom.coe_mk,Nat.cast_add]
  rw [show a-(p:ℤ)+b+q = a+b+(r+q)-(p+r) by ring,
    show k+m+(-(r:ℤ))*n+(h-p*n)-(a-p+b)*n-q*n = h+k+m-(a+b+(r+q))*n by ring]

#print axioms inner_slide
end MonsterRoute.Fractional.Residue
end
