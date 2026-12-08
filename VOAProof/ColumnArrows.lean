import AllRows

/-! Assemble all the arrows in one column. The branch is chosen so
that the horizontal and vertical charge conventions agree. -/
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

theorem nz (i : Fin n) : T.a^i.val ≠ 0 := pow_ne_zero _ (T.pr.ne_zero T.pos.ne')

theorem root_eq (i : Fin n) : (T.a^i.val)^n = 1 := by
  rw [pow_right_comm,T.pr.pow_eq_one,one_pow]

theorem period : T.z^n = 1 :=
  (congrArg (fun k : ℕ => T.z ^ k) T.oz.symm).trans (pow_orderOf_eq_one _)

theorem fixed_image (v) : T.z (e.f v) = e.f v := (T.fx _).mpr ⟨v,rfl⟩

abbrev cell (j i : Fin n) := piece (T.rows i).X (T.rows i).R j
abbrev space (j : Fin n) := ∀ i, T.cell j i

structure Column (j : Fin n) where
  c : ℕ
  align : T.a^c = Fractional.root n ^ j.val
  probe : ∀ i, Reader T.z (T.a^i.val) (T.rows i).Z (T.rows i).R j

def columnOf (j : Fin n) (c : ℕ) (align : T.a^c = Fractional.root n ^ j.val) : T.Column j :=
  ⟨c,align,fun i => Classical.choice ((T.rows i).law.reader T.sw T.oz (T.root_eq i) j)⟩

theorem columns (j : Fin n) : Nonempty (T.Column j) := by
  let _ : NeZero n := ⟨T.pos.ne'⟩
  obtain ⟨c,_,eq⟩ := T.pr.eq_pow_of_pow_eq_one
    (show (Fractional.root n ^ j.val)^n = 1 by
      rw [pow_right_comm,(Fractional.primitive T.pos).pow_eq_one,one_pow])
  exact ⟨T.columnOf j c eq⟩

def first : T.Column ⟨0,T.pos⟩ := T.columnOf _ 0 (by simp)

namespace Column
variable {T} (C : T.Column j)

def arrow (i k : Fin n) (q : ℤ) : B →ₗ[ℂ] T.cell j k →ₗ[ℂ] T.cell j i :=
  (C.probe i).charged C.c 0 (singles (T.rows k).Z T.z (T.a^k.val)) T.a q

theorem arrow_support (i k : Fin n) {l : ℕ} {v : B}
    (hv : v ∈ (T.z^C.c).twistedEigenspace n l) (q : ℤ)
    (off : (q+l)%n ≠ 0) : C.arrow i k q v = 0 :=
  (C.probe i).charged_support (T.rows k).law.row (T.rows i).law.row C.c 0 _
    T.pr C.align T.period hv q off

theorem arrow_cut (i k : Fin n) (v : B) (x : T.cell j k) :
    ∃ K : ℤ, ∀ q ≥ K, C.arrow i k q v x = 0 :=
  (C.probe i).interior_cut (T.rows k).X C.c 0 _
    (avg T.z n (T.a^i.val/T.a^k.val) v) x.val

theorem arrow_weight (i k : Fin n) {m h v} {x : T.cell j k}
    (mv : v ∈ W.grading m) (hx : x.val ∈ (T.rows k).X.twist.weight h) (q : ℤ) :
    (C.arrow i k q v x).val ∈ (T.rows i).X.twist.weight (h+m-q/n-1) :=
  (C.probe i).interior_grade (T.rows k).X C.c 0 _
    (avg_grade mv T.z n (T.a^i.val/T.a^k.val)) hx q

theorem fixed_off {i k : Fin n} (ne : i ≠ k)
    (v : (orbifold (Subgroup.zpowers g)).carrier) (q : ℤ) :
    C.arrow i k q (e.f v) = 0 := by
  have nz := div_ne_zero (T.nz i) (T.nz k)
  have rt : (T.a^i.val/T.a^k.val)^n = 1 := by
    rw [div_pow,T.root_eq,T.root_eq,div_one]
  have diff : (1:ℂ) ≠ T.a^i.val/T.a^k.val := fun h =>
    ne (Fin.ext (T.pr.pow_inj i.isLt k.isLt ((div_eq_one_iff_eq (T.nz k)).mp h.symm)))
  unfold arrow Reader.charged
  rw [LinearMap.comp_apply,avg_other rt nz (one_pow n) diff (fixed.mpr (T.fixed_image v)),map_zero]

theorem fixed_diag (i : Fin n) (v : (orbifold (Subgroup.zpowers g)).carrier)
    (q : ℤ) (x : T.cell j i) :
    (C.arrow i i q (e.f v) x).val = (T.rows i).X.twist.YM v.val q x.val := by
  let X := T.rows i
  change ((C.probe i).interior X.X C.c 0 (singles X.Z T.z (T.a^i.val)) q
    (avg T.z n (T.a^i.val/T.a^i.val) (e.f v)) x.val).val = X.X.twist.YM v.val q x.val
  rw [div_self (T.nz i),avg_self T.pos one_ne_zero (fixed.mpr (T.fixed_image v))]
  by_cases h : (n:ℤ) ∣ q
  · obtain ⟨p,rfl⟩ := h
    rw [mul_comm (n:ℤ)]
    refine Eq.trans ((C.probe i).fixed_action X.law.row T.period (T.nz i) (T.root_eq i)
      T.fixed_image C.c (by rw [pow_right_comm,C.align]) 0 le_rfl X.low T.per v x.property p) ?_
    exact LinearMap.congr_fun (restricted_mode (s := X.X) v p) x.val
  · have ph : v.val ∈ (g^i.val).twistedEigenspace n 0 := by
      have hv : v.val ∈ part g 1 := fixed.mpr (v.property g (Subgroup.mem_zpowers g))
      rw [← Fractional.phase_eq,pow_zero,mem,power hv,one_pow]
    rw [(C.probe i).residue X.law.row X.law.row C.c 0 _ _ x.property q (by simpa using h),
      X.X.twist.support 0 _ ph q (by simpa using mt Int.dvd_of_emod_eq_zero h)]
    rfl

#print axioms fixed_diag
#print axioms arrow_weight
end Column
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
