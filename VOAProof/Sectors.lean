import Identify

/-! Arithmetic of the twisted charge cosets. This file proves uniqueness of
the even lattice gluing, without invoking a classification of VOAs. -/
noncomputable section
namespace MonsterRoute.Neighbour
open VOA VOA.LatGen VOA.CartanLattices

/-- On the shifted lattice this is the sector number modulo 30. -/
def degree : N →ₗ[ℤ] ZMod 30 where
  toFun v := (F v.val testRoot : ZMod 30)
  map_add' := by intro a b; simp
  map_smul' := by
    intro t a
    change ((F (t • a.val) testRoot : ℤ) : ZMod 30) = t • (F a.val testRoot : ZMod 30)
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul,Int.cast_mul,zsmul_eq_mul]

theorem degree_num (x : triple.carrier) (k : ℤ) (v : N) (eq : v.val = num x k) :
    degree v = (k : ZMod 30) := by
  change (F v.val testRoot : ZMod 30) = _
  rw [eq,num,map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,show F diagonal testRoot = 1 from test_pair]
  simp only [smul_eq_mul,mul_one,Int.cast_add,Int.cast_mul,show ((30:ℤ) : ZMod 30) = 0 by decide,
    zero_mul,zero_add]

theorem all_sectors : Function.Surjective degree := by
  intro i
  have q : degree Q = 1 := by
    rw [degree_num ((-31:ℤ) • testRoot) 1 Q rfl,Int.cast_one]
  exact ⟨i.val • Q,by rw [map_nsmul,q,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]⟩

theorem kernel : LinearMap.ker degree = LinearMap.range intoShift := by
  ext v
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  constructor
  · intro h
    obtain ⟨x,k,g,eq⟩ := v.property
    rw [degree_num x k v eq.symm,ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    change (30:ℤ) ∣ k at h
    obtain ⟨t,rfl⟩ := h
    have m : x + t • diagonal ∈ K := by
      change 30 ∣ F diagonal (x + t • diagonal)
      rw [map_add,map_smul,smul_eq_mul,show F diagonal diagonal = 1860 from diagonal_norm]
      unfold glue at g
      omega
    refine ⟨⟨_,m⟩,Subtype.ext ?_⟩
    change (30:ℤ) • (x + t • diagonal) = v.val
    rw [smul_add,smul_smul,← eq]; rfl
  · rintro ⟨x,rfl⟩
    rw [degree_num x.val 0 _ (by rw [num,zero_smul,add_zero]; rfl),Int.cast_zero]

/-- The integer-weight requirement already forces the glue in sector one. -/
theorem first_glue (a : triple.carrier) (h : 1800 ∣ F (num a 1) (num a 1)) : glue a 1 := by
  have e : 2 ∣ F a a := copies_even e8_even 3 a
  simp only [num,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    fsym a diagonal,show F diagonal diagonal = 1860 from diagonal_norm] at h
  unfold glue
  omega

theorem forced_glue (a x : triple.carrier) (k : ℤ) (g : glue a 1)
    (h : 900 ∣ F (num a 1) (num x k)) : glue x k := by
  obtain ⟨t,ht⟩ := g
  have eq : F a diagonal = 30*t-31 := by rw [fsym]; omega
  have q : F (num a 1) (num x k) =
      900*(F a x+t*k)+30*(F diagonal x+31*k) := by
    simp only [num,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      eq,show F diagonal diagonal = 1860 from diagonal_norm]
    ring
  obtain ⟨b,hb⟩ := h
  unfold glue
  refine ⟨b-F a x-t*k,?_⟩
  linarith only [hb,q]

theorem unique_gluing (U : Submodule ℤ triple.carrier)
    (base : ∀ x : K, (30:ℤ) • x.val ∈ U)
    (sectors : ∀ v ∈ U, ∃ x k, num x k = v)
    (first : ∃ a, num a 1 ∈ U)
    (ev : ∀ v ∈ U, 1800 ∣ F v v) : U = N := by
  obtain ⟨a,ha⟩ := first
  have ga := first_glue a (ev _ ha)
  apply le_antisymm
  · intro v hv
    obtain ⟨x,k,rfl⟩ := sectors v hv
    refine ⟨x,k,forced_glue a x k ga ?_,rfl⟩
    have h := ev _ (U.add_mem ha hv)
    simp only [map_add,LinearMap.add_apply,fsym (num x k) (num a 1)] at h
    have := ev _ ha
    have := ev _ hv
    omega
  · rintro v ⟨x,k,g,rfl⟩
    have m : x - k • a ∈ K := by
      change 30 ∣ F diagonal (x - k • a)
      rw [map_sub,map_smul,smul_eq_mul]
      obtain ⟨s,hs⟩ := ga
      obtain ⟨t,ht⟩ := g
      exact ⟨t-k*s,by linear_combination ht - k*hs⟩
    have eq : num x k = (30:ℤ) • (x - k • a) + k • num a 1 := by
      unfold num
      rw [one_smul]; module
    rw [eq]
    exact U.add_mem (base ⟨_,m⟩) (U.smul_mem k ha)

#print axioms all_sectors
#print axioms kernel
#print axioms unique_gluing
end MonsterRoute.Neighbour
