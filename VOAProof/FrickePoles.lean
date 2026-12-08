import OppositePole
import LeadingReturn
import ChargedSectors


/-! The two singular coefficients of the charged product. Each
oscillator series is allowed. The first creation operator supplies
the entire simple pole because the original theory has no currents. -/
noncomputable section
namespace MonsterRoute.Opposite
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
open PowerSectors PowerSectors.Desc VOA.LogTensor
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {V : VertexOperatorAlgebra A} {g : Aut V} {n i j : ℕ} [NeZero n]
    (s : Sample (g^i) n) (t : Sample (g^j) n)
local notation "pos" => (NeZero.pos n)
local notation "U" => (orbifoldVOA (Subgroup.zpowers g))
local notation "X" => (fixedRow s pos)
local notation "Y" => (fixedRow t pos)


abbrev RowIO := IntertwiningOperator X Y (fixedSource g)

def shifted (n : ℕ) {M : Type} (a : ℂ → M) (k : ℤ) := a ((k:ℂ)-2/n)

theorem bare (J : IntertwiningOperator X Y (fixedSource g))
    (w : s.w = 1-1/(n:ℂ)) {y} (hy : y ∈ t.twist.weight s.w) (k : ℤ) :
    shifted n (fun q => J.val q s.x y) k ∈ V.grading (1-k) := by
  have m := VOA.Huang.FusionTop.mem_weight J.property
    (show s.x ∈ (X).weight s.w from s.mem) (show y ∈ (Y).weight s.w from hy) ((k:ℂ)-2/n)
  change J.val _ _ _ ∈ adjWeight V _ at m
  rwa [show s.w+s.w-((k:ℂ)-2/n)-1 = (((1-k):ℤ):ℂ) by rw [w];push_cast;ring,
    adjWeight_cast] at m

variable {B : Type} [AddCommGroup B] [Module ℂ B]

theorem singular (quiet : V.grading 1 = ⊥) {a : ℤ → A}
    (m : ∀ k, a k ∈ V.grading (1-k)) (one : a 1 = V.vacuum)
    (h : ℕ → End ℂ B) (put : A →ₗ[ℂ] B) (k : ℤ) (hk : 0 ≤ k) :
    dressed 1 h put a k =
      if k = 0 then h 1 (put V.vacuum) else if k = 1 then put V.vacuum else 0 := by
  have vanish (l : ℤ) (ge : 0 ≤ l) (ne : l ≠ 1) : a l = 0 := by
    have t := m l
    by_cases z : l = 0
    · subst l
      rwa [sub_zero,quiet,Submodule.mem_bot] at t
    rwa [V.positivity _ (by omega),Submodule.mem_bot] at t
  have high (j : ℕ) (ne : k+(j:ℤ) ≠ 1) :
      creationSeries h j (put (a (k+(1:ℕ)*j))) = 0 := by
    rw [Nat.cast_one,one_mul,vanish _ (by omega) ne,map_zero,map_zero]
  unfold dressed
  by_cases z : k = 0
  · rw [ite_eq_left z,finsum_eq_single _ 1 (fun j hj => high j (by omega))]
    subst k
    simp [one,creationSeries]
  rw [ite_eq_right z]
  by_cases o : k = 1
  · rw [ite_eq_left o,finsum_eq_single _ 0 (fun j hj => high j (by omega))]
    subst k
    simp [one,creationSeries]
  rw [ite_eq_right o]
  exact finsum_eq_zero_of_forall_eq_zero (fun j => high j (by omega))

theorem normalized_pole (sv : Good (pack V)) (per : g^n = 1) (inv : g^j = (g^i)⁻¹)
    (w : s.w = 1-1/(n:ℂ)) :
    ∃ (J : IntertwiningOperator X Y (fixedSource g)) (y : t.carrier),
      y ∈ t.twist.weight s.w ∧ y ≠ 0 ∧
      shifted n (fun q => J.val q s.x y) 1 = V.vacuum := by
  obtain ⟨D⟩ := identify s t sv per inv
  have sr : StronglyRational V := sv.2.1
  obtain ⟨F,iv,rd,_⟩ := DoubleCover.normalized sr
  let Q := sourceForm g iv rd
  obtain ⟨y,hy,ny,c,nc,eq⟩ := pole s t D per Q
  refine ⟨oppositeIO s t D per Q,c⁻¹ • y,(t.twist.weight _).smul_mem _ hy,
    smul_ne_zero (inv_ne_zero nc) ny,?_⟩
  unfold shifted
  rw [show ((1:ℤ):ℂ)-2/n = 2*s.w-1 by rw [w];push_cast;ring]
  dsimp only
  rw [map_smul,eq,inv_smul_smul₀ nc]

#print axioms singular
#print axioms normalized_pole
end MonsterRoute.Opposite
end


/-! Actual opposite-row products on the two charged Fricke ground
states. The formula determines the singular part before the other
products have been assembled into a common charged algebra. -/
noncomputable section
namespace MonsterRoute.Opposite
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Module Fractional Canonical
open PowerSectors PowerSectors.Desc
set_option maxHeartbeats 2700000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {g : Aut VnatVOA} {Y : Obj} {e : ExtendsFixed g Y.V}

theorem fricke_poles (hy : Good Y) (cy : Cyclic n e) (F : Modular.fricke g)
    (s : Sample (g^1) n) (t : Sample (g^(n-1)) n)
    (r : End ℂ s.carrier) (a : End ℂ t.carrier) (rs : Row s r) (rt : Row t a) :
    s.x ∈ r.eigenspace (Fractional.root n)⁻¹ ∧
    ∃ (J : RowIO s t)
      (y : t.carrier), y ∈ t.twist.weight t.w ∧ y ≠ 0 ∧
      y ∈ a.eigenspace (Fractional.root n) ∧
      shifted n (fun q => J.val q s.x y) 1 = VnatVOA.vacuum ∧
      ∀ (B : Type) [AddCommGroup B] [Module ℂ B] (h : ℕ → End ℂ B)
        (put : Vnat →ₗ[ℂ] B) (k : ℤ), 0 ≤ k →
        dressed (M := Vnat) 1 h put (shifted n (fun q => J.val q s.x y)) k =
          if k = 0 then h 1 (put VnatVOA.vacuum) else if k = 1 then put VnatVOA.vacuum else 0 := by
  have hn := cy.1
  have per : g^n = 1 := by rw [← cy.2.1,pow_orderOf_eq_one]
  have inv : g^(n-1) = (g^1)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add,Nat.sub_add_cancel (by omega),per]
  have cop : (n-1).Coprime n := (Nat.coprime_self_sub_left (show 1 ≤ n by omega)).mpr
    (Nat.coprime_one_left n)
  have w := generator_weight hy cy F (Nat.coprime_one_left n) s
  have b := generator_weight hy cy F cop t
  obtain ⟨J,y,dy,ny,hit⟩ := normalized_pole s t moon_good per inv w
  refine ⟨End.mem_eigenspace_iff.mpr ?_,J,y,by rwa [b,← w],ny,End.mem_eigenspace_iff.mpr ?_,hit,
    fun _ _ _ h put k hk => singular VnatVOA_grading_one (bare s t J w dy) hit h put k hk⟩
  · have z := rs.lift.spin _ s.x s.mem
    rwa [w,ground_turn,pow_one r] at z
  have z := congrArg a (rt.lift.spin _ y dy)
  rw [w,ground_turn,← End.mul_apply,← pow_succ',Nat.sub_add_cancel (by omega),
    rt.lift.period,End.one_apply,map_smul] at z
  symm
  conv_lhs => rhs;rw [z]
  rw [smul_smul,mul_inv_cancel₀ ((Fractional.primitive (NeZero.pos n)).ne_zero (NeZero.ne n)),one_smul]

#print axioms fricke_poles
end MonsterRoute.Opposite
end
