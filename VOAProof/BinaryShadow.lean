import IntegralCoordinates

/-! Read a binary code from the even coordinates. Self-duality of
the lattice supplies the converse membership test for the code. -/
noncomputable section
namespace MonsterRoute.Canonical.Kissing.Axes
open scoped Matrix
variable {L : Lat} (a : Axes L) (geo : Frame.Geometry L) (normal : a.Normal)
abbrev red := reduceMod 2 24

def binary : Code 2 24 where
  carrier := {c | ∃ z : ZV, a.Contains ((2:ℤ) • z) ∧ red z = c}
  zero_mem' := ⟨0,⟨0,by simp⟩,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨u,⟨x,hx⟩,rfl⟩ ⟨v,⟨y,hy⟩,rfl⟩
    exact ⟨u+v,⟨x+y,by rw [map_add,hx,hy,smul_add]⟩,map_add _ _ _⟩
  smul_mem' := by
    rintro k _ ⟨u,h,rfl⟩
    have e : k = 0 ∨ k = 1 := by revert k; decide
    rcases e with rfl|rfl
    · exact ⟨0,⟨0,by simp⟩,by simp⟩
    · exact ⟨u,h,by simp⟩

include geo in
theorem doubly_even : a.binary.IsDoublyEven := by
  rintro _ ⟨z,⟨x,h⟩,rfl⟩
  obtain ⟨n,hn⟩ := geo.2.1 x
  have e : a.coord x ⬝ᵥ a.coord x = 8 * L.form x x := a.dot geo x x
  rw [h,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,hn] at e
  have t := four_dvd_dotProduct_self_sub_weight z
  change 4 ∣ Code.weight (reduceMod 2 24 z)
  omega

include normal in
theorem split_cosets (x : L.carrier) :
    ∃ z : ZV, a.Contains ((2:ℤ) • z) ∧
      (a.coord x = (2:ℤ) • z ∨ a.coord x = Leech.uVec + (2:ℤ) • z) := by
  obtain ⟨u,hu⟩ := normal
  have even (y : L.carrier) (h : 2 ∣ a.coord y 0) : ∃ z : ZV, a.coord y = (2:ℤ) • z := by
    refine ⟨fun i => a.coord y i / 2,funext fun i => ?_⟩
    have t := a.parity y i
    unfold Int.ModEq at t
    change a.coord y i = 2 * (a.coord y i / 2)
    omega
  by_cases h : 2 ∣ a.coord x 0
  · obtain ⟨z,e⟩ := even x h
    exact ⟨z,⟨x,e⟩,Or.inl e⟩
  obtain ⟨z,e⟩ := even (x-u) (by rw [map_sub,hu,Pi.sub_apply]; simp [Leech.uVec]; omega)
  refine ⟨z,⟨x-u,e⟩,Or.inr ?_⟩
  rw [map_sub,hu] at e
  rw [← e]; abel

include geo normal in
theorem even_of_dual (z : ZV) (dual : red z ∈ a.binary.dual) (sum : (4:ℤ) ∣ ∑ i, z i) :
    a.Contains ((2:ℤ) • z) := by
  apply (a.criterion geo _).mpr
  intro x
  obtain ⟨v,hv,h⟩ := a.split_cosets normal x
  have t : (2:ℤ) ∣ z ⬝ᵥ v := by
    have k := Code.mem_dual'.mp dual (red v) ⟨v,hv,rfl⟩
    have e := (intCast_dotProduct 2 24 z v).trans k
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
  have u := Leech.dot_uVec z
  rcases h with e|e
  · rw [e,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    omega
  · rw [e,smul_dotProduct,dotProduct_add,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    obtain ⟨b,hb⟩ := sum
    obtain ⟨d,hd⟩ := t
    refine ⟨b + z 0 + d,?_⟩
    rw [u,hd]
    change 2 * ((∑ i : E, z i) + 4*z 0 + 2*(2*d)) = _
    rw [hb]; ring

include geo normal in
theorem even_iff (z : ZV) :
    a.Contains ((2:ℤ) • z) ↔ red z ∈ a.binary ∧ (4:ℤ) ∣ ∑ i, z i := by
  constructor
  · intro h
    refine ⟨⟨z,h,rfl⟩,?_⟩
    obtain ⟨x,hx⟩ := h
    obtain ⟨u,hu⟩ := normal
    have t : a.coord x ⬝ᵥ a.coord u = 8 * L.form x u := a.dot geo x u
    rw [hx,hu,smul_dotProduct,smul_eq_mul,Leech.dot_uVec] at t
    refine ⟨L.form x u - z 0,?_⟩
    change 2 * ((∑ i : E, z i) + 4*z 0) = _ at t
    omega
  · exact fun h => a.even_of_dual geo normal z ((a.doubly_even geo).isSelfOrthogonal h.1) h.2

include geo normal in
theorem self_dual : a.binary.IsSelfDual := by
  refine le_antisymm ?_ (a.doubly_even geo).isSelfOrthogonal
  intro c hc
  obtain ⟨z,rfl⟩ := reduceMod_surjective 2 24 c
  have nn := normal
  obtain ⟨u,hu⟩ := normal
  have ones : red Leech.uVec ∈ a.binary :=
    ⟨_,⟨(2:ℤ) • u,by rw [map_smul,hu]⟩,rfl⟩
  have t := Code.mem_dual'.mp hc _ ones
  have e := (intCast_dotProduct 2 24 z Leech.uVec).trans t
  have even : (2:ℤ) ∣ z ⬝ᵥ Leech.uVec := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
  rw [Leech.dot_uVec] at even
  let k := -(∑ i, z i) / 2
  let w := z + (2:ℤ) • (fun i : E => if i = 0 then k else 0)
  have eq : red w = red z := by
    unfold w
    rw [map_add,map_smul]
    funext i
    simp [zsmul_eq_mul,show (2 : ZMod 2) = 0 by decide]
  have sum : (4:ℤ) ∣ ∑ i, w i := by
    simp only [w,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,k]
    omega
  exact ⟨w,a.even_of_dual geo nn w (by rw [eq]; exact hc) sum,eq⟩

#print axioms doubly_even
#print axioms even_iff
#print axioms self_dual
end MonsterRoute.Canonical.Kissing.Axes
