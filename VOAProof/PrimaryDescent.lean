import MoonPrimary

/-! The first and second Virasoro modes on products of weight-two
primaries. Expand only the first four terms of the commutator. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.VertexOperatorAlgebra Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {B : Type} [AddCommGroup B] [Module ℂ B] {V : VertexOperatorAlgebra B}
  {u v : B}

private theorem second_comm (k : ℤ) :
    ⁅V.L 2,mode (V.Y u) k⁆ =
      mode (V.Y (V.L (-1) u)) (k+3) + (3 : ℂ) • mode (V.Y (V.L 0 u)) (k+2) +
        (3 : ℂ) • mode (V.Y (V.L 1 u)) (k+1) + mode (V.Y (V.L 2 u)) k := by
  obtain ⟨N,z,e⟩ := commBound V V.conformalVector u 3 k
  rw [show V.L 2 = mode (V.Y V.conformalVector) 3 from rfl,e,
    show gBinom (3 : ℤ) = gBinom ((3 : ℕ) : ℤ) from rfl,
    finN_gBinom_collapse 3 N
      (fun i => mode (V.Y (V.smul V.conformalVector (i : ℤ) u)) (3+k-(i : ℤ)))
      (fun i hi => by simp only [z i hi,map_zero,mode_zero])]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  rw [gBinom_natCast_eq_choose (show 0 ≤ 3 by decide : (0 : ℕ) ≤ 3),
    gBinom_natCast_eq_choose (show (1 : ℕ) ≤ 3 by decide),
    gBinom_natCast_eq_choose (show 2 ≤ 3 by decide : (2 : ℕ) ≤ 3),
    gBinom_natCast_eq_choose (show 3 ≤ 3 by decide : (3 : ℕ) ≤ 3)]
  norm_num [Nat.choose,show 3+k=k+3 by ring,show k+3-1=k+2 by ring,
    show k+3-2=k+1 by ring]
  rfl

private theorem deriv (k : ℤ) :
    mode (V.Y (V.L (-1) u)) k v = (-(k : ℂ)) • mode (V.Y u) (k-1) v := by
  rw [← T_eq_Lneg1,mode_Y_T,LinearMap.smul_apply,← Int.cast_neg,Int.cast_smul_eq_zsmul ℂ]

theorem pair_one (p : PrimaryPair V u v) (n : ℕ) (hn : 2 ≤ n) :
    V.L 1 (V.smul u (3-n) v) = ((n : ℂ)-1) • V.smul u (3-((n-1 : ℕ) : ℤ)) v := by
  obtain ⟨a,_,b,c,_⟩ := p
  have e := LinearMap.congr_fun (V.L1_mode_comm u (3-n)) v
  rw [LieRing.of_associative_ring_bracket,LinearMap.sub_apply,End.mul_apply,End.mul_apply,
    c,map_zero,sub_zero,LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,
    deriv,V.L_zero_grading _ a,map_smul,mode_smul,LinearMap.smul_apply,b,map_zero,mode_zero,
    LinearMap.zero_apply] at e
  rw [PreVertexAlgebra.smul_def,PreVertexAlgebra.smul_def,e,
    show 3-(n : ℤ)+2-1 = 3-n+1 by ring,show 3-((n-1 : ℕ) : ℤ) = 3-n+1 by omega]
  push_cast
  module

theorem pair_two (p : PrimaryPair V u v) (n : ℕ) (hn : 2 ≤ n) :
    V.L 2 (V.smul u (3-n) v) = (n : ℂ) • V.smul u (3-((n-2 : ℕ) : ℤ)) v := by
  obtain ⟨a,_,b,_,c,d,_⟩ := p
  have e := LinearMap.congr_fun (second_comm (V := V) (u := u) (3-n)) v
  rw [LieRing.of_associative_ring_bracket,LinearMap.sub_apply,End.mul_apply,End.mul_apply,
    d,map_zero,sub_zero,LinearMap.add_apply,LinearMap.add_apply,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,deriv,V.L_zero_grading _ a,map_smul,
    mode_smul,LinearMap.smul_apply,b,c,map_zero,mode_zero,LinearMap.zero_apply,mode_zero,LinearMap.zero_apply] at e
  rw [PreVertexAlgebra.smul_def,PreVertexAlgebra.smul_def,e,
    show 3-(n : ℤ)+3-1 = 3-n+2 by ring,show 3-((n-2 : ℕ) : ℤ) = 3-n+2 by omega]
  push_cast
  module

#print axioms pair_one
#print axioms pair_two
end MonsterRoute.Canonical.ZhuTest
