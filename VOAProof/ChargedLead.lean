import ChargedSupport

/-! Nonvanishing survives the integral charge shift and the entire
creation series on two oscillator ground states. The row vectors can
be arbitrary descendants or sums in their indicated phases. -/
noncomputable section
namespace MonsterRoute.Opposite
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
open PowerSectors PowerSectors.Desc VOA.LogTensor
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {V : VertexOperatorAlgebra A} {g : Aut V} {n i j : ℕ} [NeZero n]
    {s : Sample (g^i) n} {r : End ℂ s.carrier}
local notation "pos" => (NeZero.pos n)
variable {B : Type} [AddCommGroup B] [Module ℂ B] {W : VertexOperatorAlgebra B}
    {t : Sample (g^j) n} {a : End ℂ t.carrier}
    {z : Aut W} {b : ℂ} {e : ExtendsFixed g W}
    {F : InvariantForm V} {Q : InvariantForm W}
local notation "X" => (fixedRow s pos)
local notation "Y" => (fixedRow t pos)
local notation "U" => (orbifoldVOA (Subgroup.zpowers g))
local notation "R" => (along e)

open Reflection

theorem dress_leads {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (f : ℤ → M) (h : ℕ → End ℂ N) (put : M →ₗ[ℂ] N) (inj : Function.Injective put)
    {k} (lead : Leads f k) : Leads (dressed 1 h put f) k := by
  refine ⟨?_,?_⟩
  · rw [dressed_lead (by decide) h put lead]
    exact fun e => lead.1 (inj (e.trans (map_zero put).symm))
  intro l hl
  refine finsum_eq_zero_of_forall_eq_zero fun j => ?_
  rw [lead.2 _ (by push_cast;omega),map_zero,map_zero]

theorem integer_lead (D : Identification s t) (per : g^n = 1) (G : ModuleForm (fixedSource g))
    {x y} (nx : x ≠ 0) (ny : y ≠ 0) (d : ℂ)
    (grid : ∀ b, (oppositeIO s t D per G).val b x y ≠ 0 → ∃ k : ℤ, b = d + k) :
    ∃ k, Leads (fun l : ℤ => (oppositeIO s t D per G).val (d+l) x y) k := by
  classical
  let J := oppositeIO s t D per G
  obtain ⟨b,hb⟩ := every_pair s t D per G nx ny
  obtain ⟨k,rfl⟩ := grid b hb
  obtain ⟨a,ha⟩ := J.property.truncation x y d
  obtain ⟨l,nz,top⟩ := Int.exists_greatest_of_bdd (P := fun l => J.val (d+l) x y ≠ 0)
    ⟨a+1,fun l ne => by by_contra! gt;exact ne (ha l (by omega))⟩ ⟨k,hb⟩
  refine ⟨l,nz,fun m hm => ?_⟩
  exact Classical.byContradiction fun ne => (not_le.mpr hm) (top m ne)

theorem charged_lead (hn : 1 < n) (zero : (i : ZMod n) + (j : ZMod n) = 0)
    (rs : Row s r) (rt : Row t a) {p q u v : ℤ} {l m : ℕ}
    (first : label n p q i l ∈ glue n) (second : label n u v j m ∈ glue n)
    (D : Identification s t) (per : g^n = 1) (G : ModuleForm (fixedSource g))
    {x y} (hx : r x = Fractional.root n ^ l • x) (hy : a y = Fractional.root n ^ m • y)
    (nx : x ≠ 0) (ny : y ≠ 0) :
    let f := fun k : ℤ => (oppositeIO s t D per G).val (dot n p q u v+k) x y
    ∃ k, Leads f k ∧ ∀ (B : Type) [AddCommGroup B] [Module ℂ B] (h : ℕ → End ℂ B)
      (put : A →ₗ[ℂ] B), Function.Injective put →
      Leads (dressed 1 h put f) k ∧ dressed 1 h put f k = put (f k) := by
  intro f
  obtain ⟨k,hk⟩ := integer_lead D per G nx ny (dot n p q u v)
    (fun _ ne => charged_support hn zero rs rt first second _ hx hy ne)
  exact ⟨k,hk,fun _ _ _ h put inj =>
    ⟨dress_leads f h put inj hk,dressed_lead (by decide) h put hk⟩⟩

#print axioms charged_lead
end MonsterRoute.Opposite
end
