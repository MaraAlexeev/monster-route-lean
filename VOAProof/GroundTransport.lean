import TraceTests

/-! Isomorphic samples have the same normalized traces. Even the
imaginary part of the lowest weight is forced, because homogeneous
modes only shift weights by real numbers. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products Canonical
set_option maxHeartbeats 900000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
  {g : Aut V} {N : ℕ} {I : Type} [Fintype I] (D : I → Sample g N)
local notation "P" => Tuple D

variable (s t : Sample g N)

theorem same_im (pos : 0 < N) (per : g^N = 1) {v : ℂ} {x : s.carrier}
    (hx : x ∈ s.twist.weight v) (nz : x ≠ 0) : v.im = s.w.im := by
  let U := ⨆ z : {z : ℂ // z.im = s.w.im}, s.twist.weight z.val
  have inc (z : ℂ) (e : z.im = s.w.im) : s.twist.weight z ≤ U :=
    le_iSup (fun i : {i : ℂ // i.im = s.w.im} => s.twist.weight i.val) ⟨z,e⟩
  have top : U = ⊤ := by
    refine (s.simple U ?_).resolve_left (fun e => s.ne (e.le (inc _ rfl s.mem)))
    intro u k y hy
    apply DoubleCover.by_grade V (fun a => s.twist.YM a k y ∈ U) _
      (fun a b ha hb => by simp only [map_add,Pi.add_apply,LinearMap.add_apply]; exact U.add_mem ha hb)
    intro d a ha
    have h : U ≤ U.comap (s.twist.YM a k) := by
      apply iSup_le
      intro z b hb
      apply inc (z.val+d-k/N-1) _ (shifts _ pos per ha hb k)
      simp [Complex.div_im,z.property]
    exact h hy
  by_contra ne
  have h : U ≤ LinearMap.ker (internalProjTo s.twist.isInternal v) := by
    apply iSup_le
    intro i y hy
    exact off_projection _ hy (fun e => ne (e ▸ i.property))
  have e := h (show x ∈ U by rw [top]; trivial)
  exact nz (congrArg Subtype.val ((internalProjTo_coe s.twist.isInternal v
    (⟨x,hx⟩ : s.twist.weight v)).symm.trans (LinearMap.mem_ker.mp e)))

theorem block_val (pos : 0 < N) (per : g^N = 1) {d : ℤ} {u} (hu : u ∈ V.grading d)
    (x : s.twist.weight s.w) :
    (s.twist.weightBlock (s.twist.YM u ((d-1)*N)) s.w x).val =
      s.twist.YM u ((d-1)*N) x.val := by
  have h := shifts s.twist pos per hu x.property ((d-1)*N)
  have nz : (N:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [show s.w + d - (((d-1)*(N:ℤ):ℤ):ℂ)/N - 1 = s.w by push_cast; field_simp; ring] at h
  exact congrArg Subtype.val (internalProjTo_coe s.twist.isInternal _ ⟨_,h⟩)

theorem trace_transport (pos : 0 < N) (per : g^N = 1) (eq : Same s t)
    {d : ℤ} {u} (hu : u ∈ V.grading d) : s.groundTrace d u = t.groundTrace d u := by
  obtain ⟨f,h⟩ := eq
  have wt (w : ℂ) (x) : f x ∈ t.twist.weight w ↔ x ∈ s.twist.weight w := by
    rw [weight_iff,weight_iff,← h,← map_smul,f.injective.eq_iff]
  have a := (wt s.w s.x).mpr s.mem
  have b : f.symm t.x ∈ s.twist.weight t.w := (wt _ _).mp (by simpa using t.mem)
  have na : f s.x ≠ 0 := (map_ne_zero_iff _ f.injective).mpr s.ne
  have nb : f.symm t.x ≠ 0 := (map_ne_zero_iff _ f.symm.injective).mpr t.ne
  have e : s.w = t.w := Complex.ext
    (le_antisymm (s.low _ (fun z => nb (z.le b))) (t.low _ (fun z => na (z.le a))))
    (same_im t pos per a na)
  have w (x) : f x ∈ t.twist.weight t.w ↔ x ∈ s.twist.weight s.w := by rw [wt,e]
  let j : s.twist.weight s.w ≃ₗ[ℂ] t.twist.weight t.w :=
    { toFun := fun x => ⟨f x.val,(w _).mpr x.property⟩
      invFun := fun y => ⟨f.symm y.val,(w _).mp (by simp)⟩
      left_inv := fun x => Subtype.ext (f.symm_apply_apply _)
      right_inv := fun y => Subtype.ext (f.apply_symm_apply _)
      map_add' := fun x y => Subtype.ext (map_add f x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul f c x.val) }
  let k := (d-1)*(N:ℤ)
  have m : j.conj (s.twist.weightBlock (s.twist.YM u k) s.w) =
      t.twist.weightBlock (t.twist.YM u k) t.w := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change f (s.twist.weightBlock (s.twist.YM u ((d-1)*N)) s.w (j.symm y)).val = _
    rw [block_val s pos per hu,h]
    change t.twist.YM u k (f (f.symm y.val)) = _
    rw [f.apply_symm_apply]
    exact (block_val t pos per hu y).symm
  have := s.twist.finrank s.w
  have := t.twist.finrank t.w
  unfold Sample.groundTrace Sample.size
  rw [← m,LinearMap.trace_conj',j.finrank_eq]

#print axioms trace_transport
end MonsterRoute.Fractional
