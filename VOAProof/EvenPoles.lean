import SimplePoles
import HalfPhase

noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}


theorem primitive_ratio (x y : ℤ) (ny : y ≠ 0) :
    ∃ (σ : SL(2,ℤ)) (v : ℕ), 0 < v ∧ σ 1 0 = v ∧ x*(v:ℤ) = y*σ 0 0 := by
  let q := (x:ℚ)/y
  have c : IsCoprime q.num (q.den:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact q.reduced
  obtain ⟨σ,a,b⟩ := primitive_column c
  refine ⟨σ,q.den,q.den_pos,b,?_⟩
  rw [a]
  have e : (x:ℚ)/y = (q.num:ℚ)/q.den := (Rat.num_div_den q).symm
  have t := (div_eq_div_iff (by exact_mod_cast ny : (y:ℚ) ≠ 0)
    (by exact_mod_cast q.den_ne_zero : (q.den:ℚ) ≠ 0)).mp e
  rw [mul_comm y]
  exact_mod_cast t

theorem twice_odd_denominator (x y : ℤ) (ox : Odd x) (oy : Odd y)
    (σ : SL(2,ℤ)) (v : ℕ) (d : σ 1 0 = v)
    (eq : x*(v:ℤ) = 2*y*σ 0 0) : 2 ∣ v ∧ ¬ 4 ∣ v := by
  obtain ⟨a,ha⟩ := ox
  obtain ⟨b,hb⟩ := oy
  have e : (v:ℤ) = 2*(y*σ 0 0 - a*v) := by
    rw [ha] at eq
    linear_combination eq
  refine ⟨by omega,?_⟩
  rintro ⟨u,rfl⟩
  push_cast at eq
  have t : σ 0 0 = 2*(x*u-b*σ 0 0) := by
    rw [hb] at eq
    have h : 2 * (σ 0 0 - 2*(x*u-b*σ 0 0)) = 0 := by linear_combination -eq
    omega
  obtain ⟨i,j,h⟩ := coprime_column σ
  rw [d] at h
  push_cast at h
  have bad : 2*(i*(x*u-b*σ 0 0)+j*2*u) = 1 := by
    linear_combination h - i*t
  omega

theorem not_exact_twice (n v : ℕ) (n4 : 4 ∣ n) (v2 : 2 ∣ v) (v4 : ¬ 4 ∣ v)
    (cop : Nat.Coprime (n.gcd v) (n / n.gcd v)) : False := by
  let d := n.gcd v
  have dn : d ∣ n := Nat.gcd_dvd_left _ _
  have dv : d ∣ v := Nat.gcd_dvd_right _ _
  have two : 2 ∣ d := Nat.dvd_gcd (by omega) v2
  have four : ¬ 4 ∣ d := fun h => v4 (h.trans dv)
  have prod : d * (n/d) = n := Nat.mul_div_cancel' dn
  have even : 2 ∣ n/d := by
    have p := congrArg (fun x : ℕ => x % 4) prod
    change (d*(n/d)) % 4 = n % 4 at p
    rw [Nat.mul_mod,show d % 4 = 2 by omega] at p
    omega
  have t : 2 ∣ d.gcd (n/d) := Nat.dvd_gcd two even
  rw [show d.gcd (n/d) = 1 from cop] at t
  norm_num at t

#print axioms twice_odd_denominator
end MonsterRoute.Modular
end

noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}

open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Canonical

theorem forbid_column (g : Aut VnatVOA) (move : has_move g) (bad : ¬ nonvanishing_cusp g)
    (four : 4 ∣ orderOf g) (B : GL (Fin 2) ℝ) (det : 0 < B.det.val)
    {r : ℝ} (pos : 0 < r) (h : Rate (fun z : ℍ => mckayThompsonFun g (B • z)) r)
    (x y : ℤ) (ox : Odd x) (oy : Odd y)
    (eq : B 0 0 * (2*y:ℝ) = B 1 0 * x) : False := by
  have ny : (2*y:ℤ) ≠ 0 := by obtain ⟨_,_⟩ := oy; omega
  obtain ⟨σ,v,pv,d,e⟩ := primitive_ratio x (2*y) ny
  obtain ⟨two,no⟩ := twice_odd_denominator x y ox oy σ v d e
  obtain ⟨t,w⟩ := moon_rate g σ
  have col (i) : B i 0 = (B 1 0/v) * (mapGL ℝ σ) i 0 := by
    change B i 0 = _ * ((σ i 0:ℤ):ℝ)
    have nv : (v:ℝ) ≠ 0 := by positivity
    fin_cases i
    · change B 0 0 = (B 1 0/v)*((σ 0 0:ℤ):ℝ)
      have q : (x:ℝ)*v = 2*y*(σ 0 0:ℝ) := by exact_mod_cast e
      have n : 2*(y:ℝ) ≠ 0 := by exact_mod_cast ny
      field_simp
      apply mul_left_cancel₀ n
      linear_combination (v:ℝ)*eq + B 1 0*q
    · simp [d,nv]
  have rate := h.unique (column_rate σ w B det _ col)
  have pt : 0 < t := pos_of_mul_pos_right (rate ▸ pos) (div_nonneg (sq_nonneg _) det.le)
  exact not_exact_twice _ _ four two no (simple_poles g move bad σ v d w pt).1

theorem even_poles (g : Aut VnatVOA) (move : has_move g) (bad : ¬ nonvanishing_cusp g)
    {s w : ℕ} (ps : 0 < s) (pw : 0 < w) (ord : orderOf g = s*w) (cop : Nat.Coprime s w)
    (δ : SL(2,ℤ)) (a : δ 1 0 = s) (b : δ 1 1 = w) (k : ℤ) (odd : Odd k)
    (phase : ∀ z : ℍ, mckayThompsonFun g (δ • z) =
      mckayThompsonFun g (affine (w:ℝ)⁻¹ ((k:ℝ)/2) (by positivity) z))
    (τ : SL(2,ℤ)) {r : ℝ} (pos : 0 < r)
    (h : Rate (fun z : ℍ => mckayThompsonFun g (τ • z)) r) : (2:ℤ) ∣ τ 1 0 := by
  have fs := four_dvd g move bad ps pw ord δ a b k odd phase
  have ow : Odd (w:ℤ) := by
    have n : ¬ 2 ∣ w := fun e => by
      have t := Nat.dvd_gcd (show 2 ∣ s by omega) e
      rw [cop.gcd_eq_one] at t
      norm_num at t
    exact ⟨(w:ℤ)/2,by omega⟩
  by_contra no
  have ot : Odd (τ 1 0) := ⟨τ 1 0 / 2,by omega⟩
  let c := -(s:ℤ)*τ 0 0 + δ 0 0*τ 1 0
  let u := (w:ℤ)*τ 0 0 - δ 0 1*τ 1 0
  have oa : Odd (δ 0 0) := by
    have det := δ.property
    rw [Matrix.det_fin_two,a] at det
    obtain ⟨l,sl⟩ := (show (2:ℤ) ∣ s by omega)
    by_contra h'
    have nz : ¬ (∃ n, δ 0 0 = 2*n+1) := h'
    obtain ⟨j,hj⟩ := (show (2:ℤ) ∣ δ 0 0 by
      by_contra z; exact nz ⟨δ 0 0/2,by omega⟩)
    have t : 2*(j*δ 1 1 - δ 0 1*l) = 1 := by rw [hj,sl] at det; linear_combination det
    omega
  have oc : Odd c := by
    obtain ⟨l,sl⟩ := (show (2:ℤ) ∣ s by omega)
    obtain ⟨j,hj⟩ := oa.mul ot
    exact ⟨j-l*τ 0 0,by unfold c; rw [sl,hj]; ring⟩
  let B := returnMatrix δ w pw k * mapGL ℝ τ
  have det : 0 < B.det.val := by
    unfold B
    rw [map_mul,Units.val_mul,return_det,det_val_mapGL]
    positivity
  have rate : Rate (fun z : ℍ => mckayThompsonFun g (B • z)) r := by
    unfold B
    simp only [mul_smul,return_fix g δ w pw k phase]
    exact h
  have ox : Odd (2*u + k*w*c) := by
    obtain ⟨j,hj⟩ := (odd.mul ow).mul oc
    exact ⟨u+j,by rw [hj]; ring⟩
  apply forbid_column g move bad (ord.symm ▸ dvd_mul_of_dvd_left fs w) B det pos rate
    (2*u+k*w*c) (w*c) ox (ow.mul oc)
  have m (i j) : (mapGL ℝ δ⁻¹) i j = (((δ⁻¹) i j:ℤ):ℝ) := rfl
  have n (i j) : (mapGL ℝ τ) i j = ((τ i j:ℤ):ℝ) := rfl
  unfold B returnMatrix
  rw [← map_inv]
  simp only [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,glUpperTri_val,m,n]
  simp [Matrix.adjugate_fin_two,a,b,c,u]
  have nw : (w:ℝ) ≠ 0 := by positivity
  field_simp
  ring

#print axioms even_poles
end MonsterRoute.Modular
end
