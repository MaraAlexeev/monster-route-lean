import VacuumPhase

/-! Every nontrivial column has positive lowest weight on the native
grid. In the original row, weight zero belongs only to the vacuum phase. -/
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

theorem native_grid (j : Fin n) (h : ℂ) (live : T.grade j h ≠ ⊥) :
    ∃ d : ℕ, h = (d:ℂ)/n := by
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
  obtain ⟨i,ni⟩ : ∃ i, x i ≠ 0 := by
    by_contra! no
    exact nx (funext no)
  obtain ⟨l,hl⟩ := (T.rows i).law.row.weight j h _ (hx i) (x i).property
    (fun eq => ni (Subtype.ext eq))
  let d : ℤ := i.val*j.val+l*n
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast T.pos.ne'
  have eq : h = (d:ℂ)/n := by
    rw [hl]
    unfold d
    push_cast
    field_simp
  have nd : 0 ≤ d := by
    have a := T.nonnegative j h live
    rw [eq,show (d:ℂ)/n = ((d:ℝ)/n : ℝ) by push_cast; rfl,Complex.ofReal_re] at a
    have p : (0:ℝ) < n := by exact_mod_cast T.pos
    have nd := (le_div_iff₀ p).mp a
    rw [zero_mul] at nd
    exact_mod_cast nd
  exact ⟨d.toNat,by rw [← Int.cast_natCast,Int.toNat_of_nonneg nd,eq]⟩

theorem no_vacuum (positive : PositiveRows T) (ne : j.val ≠ 0) : T.grade j 0 = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  rw [Submodule.mem_bot]
  funext i
  by_cases eq : i = T.baseIndex
  · subst i
    apply T.output_injective j
    rw [Pi.zero_apply,map_zero]
    by_contra nz
    have m := T.output_weight (x T.baseIndex) (hx T.baseIndex)
    rw [← Int.cast_zero,adjWeight_cast,V.vacuum_grade,Submodule.mem_span_singleton] at m
    obtain ⟨c,hc⟩ := m
    have fix : g (T.output j (x T.baseIndex)) = T.output j (x T.baseIndex) := by
      rw [← hc,map_smul,g.map_vacuum]
    have one : Fractional.root n ^ j.val = 1 := smul_left_injective ℂ nz
      ((mem.mp (T.output_phase (x T.baseIndex))).symm.trans (fix.trans (one_smul ℂ _).symm))
    exact ne ((Fractional.primitive T.pos).pow_inj j.isLt T.pos (one.trans (pow_zero _).symm))
  · apply Subtype.ext
    by_contra nz
    have low := (T.rows i).X.low 0 (fun e => nz (e.le (hx i)))
    exact (not_lt_of_ge low) (positive i (fun h => eq (Fin.ext h)))

theorem lowest (positive : PositiveRows T) (ne : j.val ≠ 0) :
    ∃ a : ℕ, 0 < a ∧ T.grade j ((a:ℂ)/n) ≠ ⊥ ∧
      ∀ w, T.grade j w ≠ ⊥ → ∃ d : ℕ, w = (a:ℂ)/n+(d:ℂ)/n := by
  classical
  have ex : ∃ a : ℕ, T.grade j ((a:ℂ)/n) ≠ ⊥ := by
    by_contra! none
    have empty (h) : T.grade j h = ⊥ := by
      by_contra live
      obtain ⟨d,rfl⟩ := T.native_grid j h live
      exact live (none d)
    obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ((T.rows j).law.row.live j)
    have eq := T.spans j
    simp only [empty,iSup_bot] at eq
    have h : T.put j j ⟨x,hx⟩ = 0 := by
      rw [← Submodule.mem_bot ℂ,eq]; trivial
    have t := congrFun h j
    rw [put,LinearMap.single_apply,Pi.single_eq_same] at t
    exact nx (congrArg Subtype.val t)
  refine ⟨Nat.find ex,Nat.pos_of_ne_zero (fun h => Nat.find_spec ex (by
    rw [h,Nat.cast_zero,zero_div,T.no_vacuum positive ne])),Nat.find_spec ex,?_⟩
  intro w hw
  obtain ⟨d,rfl⟩ := T.native_grid j w hw
  have le := Nat.find_min' ex hw
  exact ⟨d-Nat.find ex,by rw [Nat.cast_sub le,sub_div]; ring⟩

#print axioms lowest
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
