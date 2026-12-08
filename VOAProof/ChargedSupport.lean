import FrickePoles
import OppositeLive
import ByColumn

/-! For all allowed charges on inverse rows, the charge shift sends
every occupied mode to an integer. No lowest-weight restriction. -/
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
def dot (n : ℕ) (p q u v : ℤ) : ℂ :=
  PowerSectors.total n (p+u) (q+v) 0 - PowerSectors.total n p q 0 - PowerSectors.total n u v 0

theorem dot_eq (n : ℕ) (p q u v : ℤ) :
    dot n p q u v = (p:ℂ)*u/(2*n) + (q:ℂ)*v/(2*n*factor n) := by
  unfold dot PowerSectors.total
  push_cast
  simp only [div_eq_mul_inv,mul_inv]
  norm_num
  ring

omit [NeZero n] in
theorem sum_charge (hn : 1 < n) (zero : ((i:ℕ) : ZMod n) + (j : ZMod n) = 0)
    {p q u v : ℤ} {l m : ℕ} (first : label n p q i l ∈ glue n)
    (second : label n u v j m ∈ glue n) :
    ∃ d : ℤ, PowerSectors.total n (p+u) (q+v) 0 = d := by
  have both : label n (p+u) (q+v) 0 (l+m) ∈ glue n := by
    have h : label n (p+u) (q+v) 0 (l+m) = label n p q i l + label n u v j m := by
      simp [label,zero]
    rw [h]
    exact (glue n).add_mem first second
  obtain ⟨d,h⟩ := glue_isotropic hn both
  have e := congrArg (fun x : ℚ => (x:ℂ)) h
  push_cast at e
  exact ⟨d,by simpa [PowerSectors.total] using e⟩

variable {p q u v : ℤ} {l m : ℕ}

theorem charged_support (hn : 1 < n) (zero : (i : ZMod n) + (j : ZMod n) = 0)
    (rs : Row s r) (rt : Row t a) (first : label n p q i l ∈ glue n)
    (second : label n u v j m ∈ glue n)
    (J : RowIO s t) {x y} (hx : r x = Fractional.root n ^ l • x)
    (hy : a y = Fractional.root n ^ m • y) {b : ℂ} (live : J.val b x y ≠ 0) :
    ∃ k : ℤ, b = dot n p q u v + k := by
  by_contra off
  apply live
  have pr := Fractional.primitive pos
  have nz := pr.ne_zero (NeZero.ne n)
  refine by_column pos rs (pow_ne_zero l nz) (by rw [pow_right_comm,pr.pow_eq_one,one_pow])
    (fun x => J.val b x y = 0) ?_ (by intro _ _ h e;rw [map_add,LinearMap.add_apply,h,e,add_zero]) hx
  intro h x wx ex
  refine by_column pos rt (pow_ne_zero m nz) (by rw [pow_right_comm,pr.pow_eq_one,one_pow])
    (fun y => J.val b x y = 0) ?_ (by intro _ _ h e;rw [map_add,h,e,add_zero]) hy
  intro d y wy ey
  by_contra ne
  have nx : x ≠ 0 := fun z => ne (by rw [z,map_zero,LinearMap.zero_apply])
  have ny : y ≠ 0 := fun z => ne (by rw [z,map_zero])
  obtain ⟨c,hc⟩ := integral_charge rs.lift hn first wx (End.mem_eigenspace_iff.mpr ex) nx
  obtain ⟨f,hf⟩ := integral_charge rt.lift hn second wy (End.mem_eigenspace_iff.mpr ey) ny
  obtain ⟨g₀,hg⟩ := sum_charge hn zero first second
  have gmem := VOA.Huang.FusionTop.mem_weight J.property
    (show x ∈ (X).weight h from wx) (show y ∈ (Y).weight d from wy) b
  change J.val b x y ∈ adjWeight V (h+d-b-1) at gmem
  have int : ∃ z : ℤ, (z:ℂ) = h+d-b-1 := by
    by_contra no
    rw [adjWeight_eq_bot V (not_exists.mp no),Submodule.mem_bot] at gmem
    exact ne gmem
  obtain ⟨z,hz⟩ := int
  apply off
  refine ⟨c+f-g₀-z-1,?_⟩
  unfold dot
  unfold PowerSectors.total at *
  push_cast at hc hf hg ⊢
  linear_combination hc + hf - hg + hz

#print axioms dot_eq
#print axioms charged_support
end MonsterRoute.Opposite
end
