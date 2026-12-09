import MirrorState

/-! Dilation covariance follows from the already available
projective identity with the neutral stress insertion. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Analytic.Line
open VOA Module Gluing Crossing
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {A : Type} [AddCommGroup A] [Module ℂ A] (D : Line n A)

theorem bracket (ω : A) (m : D.blocks.In 0 ω) (x y : A) (k : ℤ) :
    D.stress ω 0 (mode (D.Y x) k y) - mode (D.Y x) k (D.stress ω 0 y) =
      mode (D.Y (mode (D.Y ω) 0 x)) (1+k) y + mode (D.Y (D.stress ω 0 x)) k y := by
  let T := D.fields.P
  have z (i) : T.O 0 i = 0 := by
    have t := T.left 0 0 i
    simp only [T.first,T.middle,add_zero,sub_zero] at t
    linear_combination (norm := abel) -t
  let Y := modes D.Y
  change Y ω 1 (Y x k y) - Y x k (Y ω 1 y) =
    Y (Y ω 0 x) (1+k) y + Y (Y ω 1 x) k y
  refine D.blocks.total_of_add x (fun u =>
    Y ω 1 (Y u k y) - Y u k (Y ω 1 y) =
      Y (Y ω 0 u) (1+k) y + Y (Y ω 1 u) k y)
    (fun _ _ a b => by
      simp only [map_add,Pi.add_apply,LinearMap.add_apply]
      linear_combination (norm := module) a+b) (fun i => ?_)
  let u := D.blocks.p i x
  refine D.blocks.total_of_add y (fun v =>
    Y ω 1 (Y u k v) - Y u k (Y ω 1 v) =
      Y (Y ω 0 u) (1+k) v + Y (Y ω 1 u) k v)
    (fun _ _ a b => by
      simp only [map_add]
      linear_combination (norm := module) a+b) (fun j => ?_)
  let v := D.blocks.p j y
  have h : Duality Y Y ω u v (scalar (-T.F 0 i j)) (scalar (-T.O 0 i - T.F i 0 j)) :=
    D.compare 0 i j ω u v m (D.blocks.same i x) (D.blocks.same j y)
  rw [T.first,T.middle,z,neg_zero,sub_zero,scalar_zero] at h
  have e := Crossing.identity Y Y ω u v 1 1 (D.cut ω u) D.cut h 0 1 k
  rw [finsum_eq_single _ (0:ℤ) (fun i ne => by simp [front,cbz_zero_left,ne]),
    finsum_eq_sum_of_support_subset _ (s := ({0,1}:Finset ℤ))] at e
  · have a : cbz 1 1 = 1 := by simpa using! cbz_natCast_eq_choose (show 1 ≤ 1 by omega)
    simp only [Finset.sum_insert (by decide : (0:ℤ) ∉ ({1}:Finset ℤ)),Finset.sum_singleton,
      front,rear,cbz_zero,a,show negOnePow 0 = 1 by simp [negOnePow],zero_add,add_zero,
      sub_zero,one_mul,one_smul,show 1+k-1 = k by ring] at e
    exact e
  intro i hi
  by_contra no
  change i ∉ ({0,1}:Finset ℤ) at no
  simp only [Finset.mem_insert,Finset.mem_singleton] at no
  rcases lt_or_ge i 0 with l|l
  · exact hi (by simp [rear,cbz_apply_neg _ l])
  exact hi (by simp [rear,cbz_lt (by decide : (0:ℤ) ≤ 1) (by omega : 1 < i)])

theorem degree (ω : A) (m : D.blocks.In 0 ω)
    (translate : ∀ x, D.Y (mode (D.Y ω) 0 x) = deriv (D.Y x))
    (a b : ℤ) (x y : A) (u : D.stress ω 0 x = (a:ℂ) • x)
    (v : D.stress ω 0 y = (b:ℂ) • y) (k : ℤ) :
    D.stress ω 0 (mode (D.Y x) k y) = (((a+b-k-1:ℤ):ℂ)) • mode (D.Y x) k y := by
  have h := D.bracket ω m x y k
  rw [translate,u,v,map_smul,map_smul] at h
  have t : mode (deriv (D.Y x)) (1+k) y = (-1-(k:ℂ)) • mode (D.Y x) k y := by
    unfold mode
    rw [deriv_apply,LinearMap.smul_apply,← Int.cast_smul_eq_zsmul ℂ]
    push_cast
    ring_nf
  rw [t] at h
  change _ - _ = _ + (a:ℂ) • mode (D.Y x) k y at h
  push_cast
  linear_combination (norm := module) h

#print axioms degree
end MonsterRoute.Reflection.Single.Analytic.Line
end
