import Neighbour

/-! Construct the shifted lattice as a submodule of integer numerators
with the bilinear form divided by 30². -/
noncomputable section
namespace MonsterRoute.Neighbour
open VOA VOA.CartanLattices

theorem fsym (x y : triple.carrier) : F x y = F y x := triple.isSymm.eq _ _

def N : Submodule ℤ triple.carrier where
  carrier := {v | ∃ x k, glue x k ∧ num x k = v}
  zero_mem' := ⟨0,0,by simp [glue],by simp [num]⟩
  add_mem' := by
    rintro _ _ ⟨x,k,h,rfl⟩ ⟨y,l,g,rfl⟩
    refine ⟨x+y,k+l,?_,?_⟩
    · unfold glue at *
      rw [map_add]; omega
    · unfold num
      rw [smul_add,add_smul]; abel
  smul_mem' := by
    rintro t _ ⟨x,k,h,rfl⟩
    refine ⟨t • x,t*k,?_,?_⟩
    · unfold glue at *
      rw [map_smul,smul_eq_mul,show t * F diagonal x + 31*(t*k) =
        t * (F diagonal x + 31*k) by ring]
      exact dvd_mul_of_dvd_right h _
    · unfold num
      rw [smul_add,smul_smul,smul_smul,smul_smul,mul_comm (30:ℤ) t]

theorem even_num (v : N) : 1800 ∣ F v v := by
  obtain ⟨v,x,k,h,rfl⟩ := v
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := copies_even e8_even 3 x
  change F x x = 2*b at hb
  change 1800 ∣ F (num x k) (num x k)
  refine ⟨b+k*a,?_⟩
  simp only [num,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    fsym x diagonal,show F diagonal diagonal = 1860 from diagonal_norm,hb]
  linear_combination 60*k*ha

theorem integral (u v : N) : 900 ∣ F u v := by
  obtain ⟨a,ha⟩ := even_num u
  obtain ⟨b,hb⟩ := even_num v
  obtain ⟨c,hc⟩ := even_num (u+v)
  change F (u.val+v.val) (u.val+v.val) = _ at hc
  simp only [map_add,LinearMap.add_apply,fsym v.val u.val] at hc
  exact ⟨c-a-b,by linarith⟩

def pair (u v : N) := F u v / 900

theorem scale (u v : N) : pair u v * 900 = F u v :=
  Int.ediv_mul_cancel (integral u v)

def form : LinearMap.BilinForm ℤ N :=
  LinearMap.mk₂ ℤ pair
    (by intro x y z; apply mul_right_cancel₀ (show (900:ℤ) ≠ 0 by decide)
        rw [add_mul,scale,scale,scale,Submodule.coe_add,map_add,LinearMap.add_apply])
    (by intro t x y; rw [smul_eq_mul]; apply mul_right_cancel₀ (show (900:ℤ) ≠ 0 by decide)
        rw [mul_assoc,scale,scale,Submodule.coe_smul_of_tower,map_smul,LinearMap.smul_apply,smul_eq_mul])
    (by intro x y z; apply mul_right_cancel₀ (show (900:ℤ) ≠ 0 by decide)
        rw [add_mul,scale,scale,scale,Submodule.coe_add,map_add])
    (by intro t x y; rw [smul_eq_mul]; apply mul_right_cancel₀ (show (900:ℤ) ≠ 0 by decide)
        rw [mul_assoc,scale,scale,Submodule.coe_smul_of_tower,map_smul,smul_eq_mul])

def lattice : VOA.IntegralLattice where
  carrier := N
  form := form
  isSymm := by
    rw [LinearMap.BilinForm.isSymm_def]
    intro x y
    change pair x y = pair y x
    unfold pair
    rw [fsym]

theorem even : lattice.Even := by
  intro v
  change 2 ∣ pair v v
  have := scale v v
  have := even_num v
  omega

theorem pos : lattice.PosDef := by
  intro v ne
  change 0 < pair v v
  have nz : (v : N).val ≠ 0 := fun h => ne (Subtype.ext h)
  have p : 0 < F (v : N).val (v : N).val := copies_pos e8_posDef 3 _ nz
  have := scale v v
  omega

theorem no_roots (v : lattice.carrier) : lattice.form v v ≠ 2 := by
  change pair v v ≠ 2
  have t := scale v v
  obtain ⟨x,k,g,e⟩ := (v : N).property
  have h := rootless x k g
  rw [e] at h
  omega

def lift900 : triple.carrier →ₗ[ℤ] N :=
  (LinearMap.lsmul ℤ triple.carrier 900).codRestrict N (by
    intro x
    refine ⟨(30:ℤ) • x,0,?_,?_⟩
    · unfold glue
      rw [map_smul,smul_eq_mul]; omega
    · change num _ _ = (900:ℤ) • x
      rw [num,smul_smul,zero_smul,add_zero]; rfl)

theorem rank : lattice.rank = 24 := by
  have inj : Function.Injective lift900 := by
    intro x y h
    have eq : (900:ℤ) • x = (900:ℤ) • y := congrArg Subtype.val h
    exact smul_right_injective _ (by decide : (900:ℤ) ≠ 0) eq
  have lo := LinearMap.finrank_le_finrank_of_injective inj
  have hi := LinearMap.finrank_le_finrank_of_injective N.subtype_injective
  have t : Module.finrank ℤ triple.carrier = 24 := e8_power_rank 3
  change Module.finrank ℤ N = 24
  exact (le_antisymm hi lo).trans t

def shiftedVOA := LatGen.latticeVOAGen lattice even pos

#print axioms even
#print axioms pos
#print axioms no_roots
#print axioms rank
end MonsterRoute.Neighbour
