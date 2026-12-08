import Sectors
import Mathlib.Data.Fintype.EquivFin

/-! Finite part of the cyclic orbifold recognition argument.
All sector-theoretic hypotheses are explicit. In the intended application,
D labels the simple fixed-algebra modules, q is the conformal phase,
π records the twist and H is the support of the holomorphic extension. -/
namespace MonsterRoute
variable {n : ℕ} [NeZero n] {D : Type} [AddCommGroup D]

/-- Only the phase law over twist one is needed. Nondegeneracy means
that an untwisted label pairing trivially with twist one is the vacuum. -/
structure SectorData (n : ℕ) (D : Type) [AddCommGroup D] where
  π : D →+ ZMod n
  q : D → ℂˣ
  pairing : D → ℂˣ
  anomaly : ℂˣ
  H : AddSubgroup D
  size : Nat.card H = n
  integral : ∀ x ∈ H, q x = 1
  twist : ∀ x, π x = 1 → q x ^ n = anomaly
  translate : ∀ x b, π x = 1 → π b = 0 → q (x+b) = q x * pairing b
  perfect : ∀ b, π b = 0 → pairing b = 1 → b = 0

namespace SectorData
variable (s : SectorData n D)

def Canonical : Prop :=
  s.anomaly = 1 ∧ ∃ x, s.π x = 1 ∧ s.q x = 1 ∧
    (∀ y, s.π y = 1 → s.q y = 1 → y = x) ∧
    ∀ y, y ∈ s.H ↔ ∃ k : ℕ, y = k • x

theorem canonical_of_disjoint (h : ∀ x ∈ s.H, s.π x = 0 → x = 0) : s.Canonical := by
  classical
  letI : Finite s.H := Nat.finite_of_card_ne_zero (by rw [s.size]; exact NeZero.ne n)
  letI := Fintype.ofFinite s.H
  let f : s.H → ZMod n := fun a => s.π a.val
  have inj : Function.Injective f := by
    intro a b e
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact h _ (s.H.sub_mem a.property b.property) (by rw [map_sub]; exact sub_eq_zero.mpr e)
  have card : Fintype.card s.H = Fintype.card (ZMod n) := by
    rw [← Nat.card_eq_fintype_card,s.size,ZMod.card]
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,card⟩).2
  obtain ⟨⟨x,hx⟩,ex⟩ := onto 1
  change s.π x = 1 at ex
  have qx := s.integral x hx
  refine ⟨(s.twist x ex).symm.trans (by rw [qx,one_pow]),x,ex,qx,?_,?_⟩
  · intro y ey qy
    have z : s.π (y-x) = 0 := by rw [map_sub,ex,ey,sub_self]
    apply sub_eq_zero.mp
    apply s.perfect _ z
    have t := s.translate x (y-x) ex z
    rw [add_sub_cancel, qy,qx,one_mul] at t
    exact t.symm
  · intro y
    constructor
    · intro hy
      let k := (s.π y).val
      have z : s.π (k • x) = s.π y := by
        rw [map_nsmul,ex,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
      exact ⟨k,congrArg Subtype.val (inj (a₁ := ⟨y,hy⟩)
        (a₂ := ⟨k • x,s.H.nsmul_mem hx k⟩) z.symm)⟩
    · rintro ⟨k,rfl⟩
      exact s.H.nsmul_mem hx k

#print axioms canonical_of_disjoint
end SectorData
end MonsterRoute
