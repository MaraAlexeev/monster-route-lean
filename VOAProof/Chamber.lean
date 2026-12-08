import SimpleRoots

/-! An integral E₈ isometry preserving a regular linear functional is trivial.
The Weyl vector singles out the simple roots, then distinguishes all eight
by its distinct coefficients. No classification of Lie automorphisms enters. -/
noncomputable section
namespace MonsterRoute.Periodic
open VOA VOA.CartanLattices Alcove
set_option maxHeartbeats 1000000

theorem positive_coords {v x : E} (dom : ∀ i, 0 < B v (simple i))
    (hx : B x x = 2) (pos : 0 < B v x) : ∀ i, 0 ≤ x i := by
  let p : E := fun i => max (x i) 0
  let q : E := fun i => max (-x i) 0
  have eq : x = p - q := by funext i; simp [p,q]
  have np : p ≠ 0 := by
    intro z
    have h : B v x ≤ 0 := by
      conv_lhs => rhs; rw [← basis_sum x]
      simp only [map_sum,map_smul,smul_eq_mul]
      exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg
        (le_trans (le_max_left _ _) (congrFun z i).le) (dom i).le
    omega
  have z : q = 0 := by
    by_contra nq
    rw [eq] at hx
    simp only [map_sub,LinearMap.sub_apply,Alcove.sym q p] at hx
    have m : B p q ≤ 0 := mixed x
    linarith [norm_two_le np,norm_two_le nq]
  rw [eq,z,sub_zero]
  exact fun _ => le_max_right _ _

theorem height_one {x : E} (nn : ∀ i, 0 ≤ x i) (h : B rho x = 1) :
    ∃ i, x = simple i := by
  rw [height] at h
  obtain ⟨i,hi⟩ : ∃ i, 0 < x i := by
    by_contra! no
    have := Finset.sum_nonpos (s := Finset.univ) (fun j _ => no j)
    omega
  have diff (j) : 0 ≤ x j - simple i j := by
    unfold simple
    split
    · subst j; omega
    · simpa using nn j
  have z : ∑ j, (x j - simple i j) = 0 := by
    rw [Finset.sum_sub_distrib,h,← height,(data_simple i).2,sub_self]
  exact ⟨i,funext fun j => sub_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => diff k)).mp z j (Finset.mem_univ _))⟩

theorem dominant_rigid (v : E) (dom : ∀ i, 0 < B v (simple i))
    (f : E →ₗ[ℤ] E) (iso : ∀ x y, B (f x) (f y) = B x y)
    (fix : ∀ x, B v (f x) = B v x) : ∀ x, f x = x := by
  have nn (i) := positive_coords dom ((iso (simple i) _).trans (data_simple i).1)
    ((fix _).symm ▸ dom i : 0 < B v (f (simple i)))
  have one (i) : 1 ≤ B rho (f (simple i)) := by
    have ne := nonzero_height ((iso (simple i) _).trans (data_simple i).1)
    have h : 0 ≤ B rho (f (simple i)) := by
      rw [height]; exact Finset.sum_nonneg fun j _ => nn i j
    omega
  have ge : B rho rho ≤ B rho (f rho) := by
    conv_lhs => rhs; rw [← basis_sum rho]
    conv_rhs => rhs; arg 2; rw [← basis_sum rho]
    simp only [map_sum,map_smul,smul_eq_mul,fun i => (data_simple i).2]
    have nr : ∀ i, 0 ≤ rho i := by decide
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (one i) (nr i)
  have fr : f rho = rho := by
    by_contra ne
    have t := norm_two_le (sub_ne_zero.mpr ne)
    simp only [map_sub,LinearMap.sub_apply,iso,Alcove.sym (f rho) rho] at t
    omega
  choose k hk using fun i => height_one (nn i)
    (show B rho (f (simple i)) = 1 by rw [← fr,iso,(data_simple i).2])
  have inj : Function.Injective k := by
    intro i j e
    have eq : f (simple i - simple j) = 0 := by rw [map_sub,hk,hk,e,sub_self]
    by_contra ne
    have t := norm_two_le (sub_ne_zero.mpr (show simple i ≠ simple j from
      fun h => by have := congrFun h i; simp [simple,ne] at this))
    rw [← iso,eq,map_zero] at t
    exact (by decide : ¬ (2:ℤ) ≤ 0) t
  have rk (i) : rho (k i) = rho i := by
    have t : ∑ j, rho j • simple (k j) = rho := by
      simpa only [map_sum,map_smul,hk] using
        ((congrArg f (basis_sum rho)).trans fr)
    have z := congrFun t (k i)
    rw [Finset.sum_apply,Finset.sum_eq_single i] at z
    · simpa [simple] using z.symm
    · intro j _ ne; simp [simple,inj.ne ne.symm]
    · simp
  have distinct : ∀ i j, rho i = rho j → i = j := by decide
  intro x
  conv_lhs => arg 2; rw [← basis_sum x]
  simp only [map_sum,map_smul,hk,fun i => distinct _ _ (rk i)]
  exact basis_sum x


def mirror (a : E) : E →ₗ[ℤ] E where
  toFun x := x - B x a • a
  map_add' x y := by simp only [map_add,LinearMap.add_apply,add_smul]; abel
  map_smul' t x := by
    change t • x - B (t • x) a • a = t • (x - B x a • a)
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul,smul_sub,smul_smul]

theorem mirror_sq {a : E} (ha : B a a = 2) (x : E) : mirror a (mirror a x) = x := by
  change x - B x a • a - B (x - B x a • a) a • a = x
  have eq : B (x - B x a • a) a = -B x a := by
    simp only [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,ha]
    ring
  rw [eq,neg_smul]; abel

theorem mirror_iso {a : E} (ha : B a a = 2) (x y : E) :
    B (mirror a x) (mirror a y) = B x y := by
  change B (x - B x a • a) (y - B y a • a) = _
  simp only [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,ha,Alcove.sym a y]
  ring

theorem chamber_rigid (v : E) (reg : ∀ x, B x x = 2 → B v x ≠ 0)
    (f : E →ₗ[ℤ] E) (iso : ∀ x y, B (f x) (f y) = B x y)
    (fix : ∀ x, B v (f x) = B v x) : ∀ x, f x = x := by
  induction v using WellFounded.induction (measure fun x => (cost x).toNat).wf generalizing f with
  | h v ih =>
    by_cases dom : ∀ i, 0 < B v (simple i)
    · exact dominant_rigid v dom f iso fix
    push Not at dom
    obtain ⟨i,hi⟩ := dom
    obtain ⟨ha,hr⟩ := data_simple i
    let r := mirror (simple i)
    have smaller : (cost (r v)).toNat < (cost v).toNat := by
      have nz := reg _ ha
      have nn : 0 ≤ cost (r v) := nonneg_E8 _
      have eq : cost (r v) = cost v + 60 * B v (simple i) := by
        change cost (v - B v (simple i) • simple i) = _
        rw [diff _ _ _ ha,hr]; ring
      omega
    have rr (x) : r (r x) = x := mirror_sq ha _
    have ri (x y) : B (r x) (r y) = B x y := mirror_iso ha _ _
    have move (x) : B (r v) x = B v (r x) := by
      simpa only [rr] using ri v (r x)
    have t := ih (r v) smaller
      (fun x hx => (move x).symm ▸ reg _ ((ri x x).trans hx))
      (r.comp (f.comp r))
      (fun x y => (ri _ _).trans ((iso _ _).trans (ri x y)))
      (fun x => (ri _ _).trans ((fix _).trans (move x).symm))
    intro x
    simpa only [LinearMap.comp_apply,rr] using congrArg r (t (r x))

#print axioms chamber_rigid
end MonsterRoute.Periodic
