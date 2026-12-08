import ZhuDimension
import MoonSummand
import VOA.Moonshine.ZhuGenerated

/-! If Moonshine's weight-two classes vanish, so do all nonconstant
classes from any conformal copy of the frame subalgebra V₀⁺. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.Moonshine VOA.Moonshine.AutMonster

variable {B C : Type} [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
  {V : VertexOperatorAlgebra B} {W : VertexOperatorAlgebra C}

def asInclusion (g : Aut V) : Inclusion V V where
  f := g.toLinearEquiv.toLinearMap
  inj := g.toLinearEquiv.injective
  hom := ⟨g.map_vacuum,g.map_smul'⟩
  conformal := g.map_omega

theorem zhu_map (j : Inclusion V W) (u v : B) :
    j.f (zhuMul V u v) = zhuMul W (j.f u) (j.f v) := by
  refine Parity.by_grade V (fun a => j.f (zhuMul V a v) = zhuMul W (j.f a) (j.f v))
    ?_ (by simp) ?_ u
  · intro n a ha
    rw [zhuMul_homogeneous V ha,zhuMul_homogeneous W (j.grade n ha),map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,j.hom.map_smul]
  · intro a b ha hb
    rw [zhuMul_add_left,map_add,ha,hb,map_add,zhuMul_add_left]

theorem map_O (j : Inclusion V W) : O V ≤ (O W).comap j.f := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,b,rfl⟩
  change j.f _ ∈ O W
  rw [zhu_map,map_add,j.hom.map_L j.conformal,j.hom.map_L j.conformal]
  exact gen_mem_O W _ _

def scalar (V : VertexOperatorAlgebra B) : Submodule ℂ B :=
  (Submodule.span ℂ {mk V V.vacuum}).comap (mk V)

theorem scalar_iff (v : B) : v ∈ scalar V ↔ ∃ c : ℂ, c • mk V V.vacuum = mk V v :=
  Submodule.mem_span_singleton

theorem scalar_of_O {x} (hx : x ∈ O V) : x ∈ scalar V :=
  (scalar_iff _).mpr ⟨0,by rw [zero_smul,(mk_eq_zero_iff V).mpr hx]⟩

theorem scalar_mul {a b} (ha : a ∈ scalar V) (hb : b ∈ scalar V) :
    zhuMul V a b ∈ scalar V := by
  obtain ⟨c,hc⟩ := (scalar_iff _).mp ha
  obtain ⟨d,hd⟩ := (scalar_iff _).mp hb
  refine (scalar_iff _).mpr ⟨c*d,?_⟩
  rw [← Amul_mk (zhuRingData_holds V),← hc,← hd,map_smul,map_smul,LinearMap.smul_apply,
    Amul_one_left,mul_smul,smul_comm c d]

set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 16

def Two : Prop := VnatVOA.grading 2 ≤ O VnatVOA

theorem frame_scalar (h : Two) (j : Inclusion V0P VnatVOA) (x : V0Sub.carrier) :
    j.f x ∈ scalar VnatVOA := by
  let S := (scalar VnatVOA).comap j.f
  have top : S = ⊤ := by
    apply zhuGenerated_weightTwo
    · change j.f V0P.vacuum ∈ scalar VnatVOA
      rw [j.hom.map_vacuum]
      exact (scalar_iff _).mpr ⟨1,one_smul _ _⟩
    · exact fun _ m => scalar_of_O (map_O j m)
    · intro a ha b hb
      change j.f _ ∈ scalar VnatVOA
      rw [zhu_map]
      exact scalar_mul ha hb
    · exact fun _ m => scalar_of_O (h (j.grade 2 m))
  exact show x ∈ S by rw [top]; trivial

def frameIn : Inclusion V0P leechVOAPlus where
  f := V0Sub.carrier.subtype
  inj := Subtype.val_injective
  hom := ⟨rfl,fun _ _ _ => rfl⟩
  conformal := rfl

#print axioms frame_scalar
end MonsterRoute.Canonical.ZhuTest
