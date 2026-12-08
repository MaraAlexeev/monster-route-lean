import MatchedCurrents
import OscillatorSpan

/-! Generate pairs of descendants by applying corresponding creation
operators in the same order. The oscillator relations allow all other
current modes to act on these pairs as well. -/
noncomputable section
namespace MonsterRoute.Canonical.Model
open VOA VOA.VertexOperatorAlgebra Module VOA.Moonshine Neighbour
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
variable (M : Model V) (N : Model W)

theorem scalar {n} {x : A} {χ} (m : x ∈ V.grading n) (nz : x ≠ 0) (h : Highest V χ x) :
    ∃ y a, x = (a : ℂ) • M.v y := by
  obtain ⟨y,hy⟩ := M.e.surjective ⟨χ,n,x,m,nz,h⟩
  have e : (M.e y).val = χ := congrArg Subtype.val hy
  obtain ⟨_,my⟩ := M.l.homogeneous y
  obtain ⟨a,_,eq⟩ := (highest_line M.F M.sr M.hol M.c my m
    (M.l.high y) (e.symm ▸ h) (M.l.nz y) nz).2
  exact ⟨y,a,eq⟩

theorem vacuum : M.v 0 = V.vacuum := by
  have h : Highest V (M.e 0).val V.vacuum := by
    rw [map_zero]
    refine ⟨fun u _ pos => V.smul_vacuum_nonneg u pos.le,fun u => ?_⟩
    change V.smul u 0 V.vacuum = (0:ℂ) • V.vacuum
    rw [V.smul_vacuum_nonneg _ le_rfl,zero_smul]
  obtain ⟨_,m⟩ := M.l.homogeneous 0
  obtain ⟨a,_,eq⟩ := (highest_line M.F M.sr M.hol M.c V.vacuum_mem m h
    (M.l.high 0) M.sr.toStronglyFinite.vacuum_ne_zero (M.l.nz 0)).2
  have t := M.l.product 0 0
  rw [map_zero,neg_zero,zero_sub,leech.latticeCocycle_zero_left,one_smul,
    add_zero] at t
  nth_rw 2 [eq] at t
  rw [V.smul_smul_right,V.smul_vacuum_neg_one] at t
  have a1 : a = 1 := smul_left_injective ℂ (M.l.nz 0)
    (by dsimp only; rw [one_smul]; exact t)
  rw [v,eq,a1,one_smul]

theorem align_back (u) : N.align M (M.align N u) = u :=
  M.separates fun x => by rw [N.align_eval,M.align_eval]

inductive Paired : A → B → Prop
  | line (x) : Paired (M.v x) (N.v x)
  | zero : Paired 0 0
  | add {x y z w} : Paired x y → Paired z w → Paired (x+z) (y+w)
  | scale (a : ℂ) {x y} : Paired x y → Paired (a • x) (a • y)
  | raise (u : V.grading 1) (i : ℤ) (neg : i < 0) {x y} : Paired x y →
      Paired (V.smul u i x) (W.smul (M.align N u) i y)

namespace Paired
variable {M N} {x : A} {y : B}
theorem flip (p : M.Paired N x y) : N.Paired M y x := by
  induction p with
  | line => exact .line _
  | zero => exact .zero
  | add _ _ a b => exact .add a b
  | scale t _ a => exact .scale t a
  | raise u i n _ a => simpa only [M.align_back] using raise (M.align N u) i n a

theorem act (p : M.Paired N x y) (u : V.grading 1) (i : ℤ) :
    M.Paired N (V.smul u i x) (W.smul (M.align N u) i y) := by
  by_cases neg : i < 0
  · exact .raise u i neg p
  induction p with
  | line t =>
    by_cases z : i = 0
    · subst i
      change M.Paired N (V.smul u 0 (M.l.v t)) (W.smul (M.align N u) 0 (N.l.v t))
      rw [(M.l.high t).eig,(N.l.high t).eig,M.align_eval]
      exact .scale _ (.line t)
    have pos : 0 < i := by omega
    rw [v,v,(M.l.high t).kill _ _ pos,(N.l.high t).kill _ _ pos]
    exact .zero
  | zero => rw [V.smul_zero_right,W.smul_zero_right]; exact .zero
  | add _ _ a b => rw [V.smul_add_right,W.smul_add_right]; exact .add a b
  | scale t _ a => rw [V.smul_smul_right,W.smul_smul_right]; exact .scale t a
  | @raise w j n a b q ih =>
    rw [sub_eq_iff_eq_add.mp (M.F.oscillator u w i j a),
      sub_eq_iff_eq_add.mp (N.F.oscillator (M.align N u) (M.align N w) i j b),M.align_pair]
    refine .add ?_ (.raise w j n ih)
    split
    · exact .scale _ q
    · exact .zero
end Paired

theorem total_left (x : A) : ∃ y, M.Paired N x y := by
  let S : Submodule ℂ A :=
    { carrier := {a | ∃ b, M.Paired N a b}
      zero_mem' := ⟨0,.zero⟩
      add_mem' := by rintro _ _ ⟨_,p⟩ ⟨_,q⟩; exact ⟨_,.add p q⟩
      smul_mem' := by rintro a _ ⟨_,p⟩; exact ⟨_,.scale a p⟩ }
  have eq : S = ⊤ := M.F.total M.sr M.hol M.c S
    (by rintro u i _ _ ⟨_,p⟩; exact ⟨_,p.act u i⟩)
    (by
      intro n a χ m h
      by_cases z : a = 0
      · rw [z]; exact S.zero_mem
      obtain ⟨y,b,rfl⟩ := M.scalar m z h
      exact ⟨_,.scale b (.line y)⟩)
  exact (show x ∈ S by rw [eq]; trivial)

#print axioms total_left
end MonsterRoute.Canonical.Model
