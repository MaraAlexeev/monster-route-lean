import MirrorGrades

/-! On the acting line the tensor energies are natural numbers.
Only the tensor unit can contribute at zero. -/
noncomputable section
open scoped TensorProduct
namespace MonsterRoute.Reflection.Single.Grades
open VOA Module TensorProduct
open VOA.Classification.COne VOA.Classification.COne.LatMod
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {U : Obj} {M : Type} [AddCommGroup M] [Module ℂ M]
    (L : ZMod n → LWModule U.V) (D : Packet (fun i => (L i).carrier) M) (E : End ℂ M)

def even (i : ZMod n) : ℤ := 2*i.val

/-- The two elementary facts about the first-factor spectrum used below. -/
structure Spectrum : Prop where
  positive : ∀ i, 0 ≤ (L i).h.re
  residue : ∀ i, ∃ a : ℤ, (L i).h = a - (i.val:ℂ)^2 / n

variable (s : Spectrum (U := U) L)
include s

theorem integral {i : ZMod n} {α β : ℂ}
    (a : (L i).isMod.weight α ≠ ⊥) (b : (lat even i).weight β ≠ ⊥) :
    (∃ d : ℤ, 0 ≤ d ∧ α+β = d) ∧ (α+β = 0 → i = 0 ∧ α = 0 ∧ β = 0) := by
  obtain ⟨k,rfl⟩ := (L i).isLow α a
  obtain ⟨w,q,rfl⟩ := latticeModule_weight_ne_bot n (NeZero.pos n) (even i) b
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have cp : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hp := s.positive i
  let t : ℝ := (↑(2*(n:ℤ)*q + even i) : ℝ)
  have pos : 0 ≤ (w:ℝ) + t^2/(4*n) := by positivity
  constructor
  · obtain ⟨j,hj⟩ := s.residue i
    let z := j + (k:ℤ) + (w:ℤ) + n*q^2 + 2*q*i.val
    have e : (L i).h + k + (((w:ℝ) + t^2/(4*n):ℝ):ℂ) = (z:ℂ) := by
      rw [hj]
      unfold t z even
      push_cast
      field_simp
      ring
    refine ⟨z,?_,e⟩
    have p := congrArg Complex.re e
    simp only [Complex.add_re,Complex.natCast_re,Complex.ofReal_re,Complex.intCast_re] at p
    have v : 0 ≤ (z:ℝ) := by linarith
    exact_mod_cast v
  intro e
  have p := congrArg Complex.re e
  change ((L i).h+k+(((w:ℝ)+t^2/(4*n):ℝ):ℂ)).re = (0:ℂ).re at p
  rw [Complex.add_re,Complex.add_re,Complex.natCast_re,Complex.ofReal_re,Complex.zero_re] at p
  have bzero : (w:ℝ)+t^2/(4*n) = 0 := by linarith
  have tz : t = 0 := by
    by_contra h
    have : 0 < t^2/(4*(n:ℝ)) := div_pos (sq_pos_of_ne_zero h) (by positivity)
    linarith
  have m : 2*(n:ℤ)*q + even i = 0 := Int.cast_eq_zero.mp tz
  unfold even at m
  have k0 : (n:ℤ)*q + i.val = 0 := by linarith
  have i0 := congrArg (fun y : ℤ => (y:ZMod n)) k0
  have v : (((w:ℝ)+t^2/(4*n):ℝ):ℂ) = 0 := by rw [bzero,Complex.ofReal_zero]
  exact ⟨by simpa using i0,(add_eq_zero_iff_eq_neg.mp e).trans (by rw [v,neg_zero]),v⟩

variable (h : Acts (U := U) L even D E)
include h

theorem whole : DirectSum.IsInternal (fun d : ℤ => E.eigenspace d) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨E.eigenspaces_iSupIndep.comp (Int.cast_injective (α := ℂ)),eq_top_iff.mpr fun z _ => ?_⟩
  refine by_weights L even D (fun x => x ∈ ⨆ d : ℤ, E.eigenspace d) (zero_mem _)
    (fun _ _ => add_mem) ?_ z
  intro i α β u v a b
  by_cases nu : u = 0
  · simp [nu]
  by_cases nv : v = 0
  · simp [nv]
  obtain ⟨d,_,e⟩ := (integral L s (i := i) (α := α) (β := β)
    (fun t => nu (by rwa [t,Submodule.mem_bot] at a))
    (fun t => nv (by rwa [t,Submodule.mem_bot] at b))).1
  apply (le_iSup (fun d : ℤ => E.eigenspace d) d)
  rw [End.mem_eigenspace_iff,← e]
  exact h i α β u v a b

theorem no_negative (d : ℤ) (neg : d < 0) : E.eigenspace d = ⊥ := by
  refine eq_bot_iff.mpr (generated L even D E h d ⊥ ?_)
  intro i α β u v a b nu nv e
  obtain ⟨m,hm,q⟩ := (integral L s (i := i) (α := α) (β := β)
    (fun t => nu (by rwa [t,Submodule.mem_bot] at a))
    (fun t => nv (by rwa [t,Submodule.mem_bot] at b))).1
  have := Int.cast_injective (α := ℂ) (q.symm.trans e)
  omega

theorem unit_line (x : (L 0).carrier) (y : Lattice.Lat n)
    (left : ∀ u ∈ (L 0).isMod.weight 0, ∃ c : ℂ, c • x = u)
    (right : ∀ v ∈ (lat even (0:ZMod n)).weight 0, ∃ c : ℂ, c • y = v) :
    E.eigenspace 0 ≤ ℂ ∙ D.inc 0 (x ⊗ₜ[ℂ] y) := by
  refine generated L even D E h 0 _ ?_
  intro i α β u v a b nu nv e
  obtain ⟨rfl,rfl,rfl⟩ := (integral L s (i := i) (α := α) (β := β)
    (fun t => nu (by rwa [t,Submodule.mem_bot] at a))
    (fun t => nv (by rwa [t,Submodule.mem_bot] at b))).2 e
  obtain ⟨c,rfl⟩ := left u a
  obtain ⟨d,rfl⟩ := right v b
  rw [← TensorProduct.smul_tmul',TensorProduct.tmul_smul,map_smul,map_smul]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

omit s h in
theorem sector (act : Acts (U := U) L even D E) (i : ZMod n) (w : ℂ) (x : M)
    (m : x ∈ E.eigenspace w) : D.inc i (D.proj i x) ∈ E.eigenspace w := by
  let P := (D.inc i).comp (D.proj i)
  have commute (z) : E (P z) = P (E z) := by
    refine by_weights L even D (fun y => E (P y) = P (E y)) (by simp)
      (fun _ _ a b => by rw [map_add,map_add,map_add,map_add,a,b]) ?_ z
    intro j α β u v a b
    rw [act j α β u v a b,map_smul]
    by_cases e : i = j
    · subst j
      simpa [P,D.same] using act i α β u v a b
    simp [P,D.other i j e]
  apply End.mem_eigenspace_iff.mpr
  exact (commute x).trans (by rw [End.mem_eigenspace_iff.mp m,map_smul];rfl)

#print axioms whole
#print axioms no_negative
#print axioms unit_line
#print axioms sector
end MonsterRoute.Reflection.Single.Grades
end
