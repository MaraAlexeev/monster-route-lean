import ColumnGrading

/-! Joint Jacobi holds in all columns when both states come from the
common algebra. Projection through the two sums uses truncation. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}


open Fractional.Recovery
variable {e : ExtendsFixed g W} {j : Fin n}
namespace ReturnGrid
variable (T : ReturnGrid e n)

def read (j i : Fin n) : T.space j →ₗ[ℂ] (T.rows i).X.carrier :=
  (T.cell j i).subtype.comp (LinearMap.proj i)

namespace Column
variable {T} (C : T.Column j)

def lhs (u v : B) (x : T.space j) (p k m i : ℤ) :=
  (negOnePow i * cbz p i) •
    (C.field u (p*n+k-i*n) (C.field v (m+i*n) x) -
      negOnePow p • C.field v (p*n+m-i*n) (C.field u (k+i*n) x))

def rhs (u v : B) (x : T.space j) (p k m : ℤ) (i : ℕ) :=
  cbinom ((k:ℂ)/n) i • C.field (W.smul u (p+i) v) (k+m-i*n) x

theorem lhs_finite (u v : B) (x : T.space j) (p k m : ℤ) :
    (Function.support (C.lhs u v x p k m)).Finite := by
  obtain ⟨a,ha⟩ := C.truncation u x
  obtain ⟨b,hb⟩ := C.truncation v x
  apply (Set.finite_Icc (0:ℤ) (max (a-k) (b-m))).subset
  intro i hi
  by_contra out
  apply hi
  unfold lhs
  rcases lt_or_ge i 0 with neg|pos
  · rw [cbz_apply_neg _ neg,mul_zero,zero_smul]
  · have pn := T.pos
    have ge : i ≤ i*n := le_mul_of_one_le_right pos (by omega)
    simp only [Set.mem_Icc] at out
    rw [hb _ (by omega),ha _ (by omega),map_zero,map_zero,smul_zero,sub_zero,smul_zero]

theorem rhs_finite (u v : B) (x : T.space j) (p k m : ℤ) :
    (Function.support (C.rhs u v x p k m)).Finite := by
  obtain ⟨b,hb⟩ := W.toPreVertexAlgebra.smul_eventually_zero u v
  apply (Set.finite_Iic (b-p).toNat).subset
  intro i hi
  by_contra out
  apply hi
  simp only [Set.mem_Iic] at out
  simp [rhs,hb (p+i) (by omega)]

theorem read_fixed (r : Fin n) (u : (orbifold (Subgroup.zpowers g)).carrier)
    (k : ℤ) (x : T.space j) :
    T.read j r (C.field (e.f u) k x) = (T.rows r).X.twist.YM u.val k (T.read j r x) :=
  C.fixed_field u k x r

theorem fixed_jacobi (u v : (orbifold (Subgroup.zpowers g)).carrier)
    (x : T.space j) (p k m : ℤ) (ok : (n:ℤ) ∣ k) :
    (∑ᶠ i, C.lhs (e.f u) (e.f v) x p k m i) =
      ∑ᶠ i, C.rhs (e.f u) (e.f v) x p k m i := by
  funext r
  apply Subtype.ext
  change T.read j r (∑ᶠ i, C.lhs (e.f u) (e.f v) x p k m i) =
    T.read j r (∑ᶠ i, C.rhs (e.f u) (e.f v) x p k m i)
  rw [map_finsum _ (C.lhs_finite _ _ _ _ _ _),map_finsum _ (C.rhs_finite _ _ _ _ _ _)]
  have ph : u.val ∈ (g^r.val).twistedEigenspace n 0 := by
    have hu : u.val ∈ part g 1 := fixed.mpr (u.property g (Subgroup.mem_zpowers g))
    rw [← Fractional.phase_eq,pow_zero,mem,power hu,one_pow]
  have h := (T.rows r).X.twist.jacobi 0 u.val ph v.val (T.read j r x) p k m
    (by simpa using Int.emod_eq_zero_of_dvd ok)
  refine Eq.trans ?_ (h.trans ?_)
  · apply finsum_congr
    intro i
    rw [lhs,map_smul,map_sub,map_smul,C.read_fixed,C.read_fixed,C.read_fixed,C.read_fixed]
  · apply finsum_congr
    intro i
    rw [rhs,map_smul,← e.hom.map_smul,C.read_fixed]
    rfl

#print axioms fixed_jacobi
end Column
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
