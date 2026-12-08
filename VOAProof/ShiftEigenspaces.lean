import ShiftSupport

/-! An eigenstate is a finite sum of homogeneous states of the same
phase. Thus the first fractional index can be normalized separately
on every contributing block. -/
noncomputable section
namespace MonsterRoute.Neighbour.Li
open VOA VOA.LatGen VOA.CartanLattices Module Canonical
local notation "V" => start 3


private theorem split_eigen {M I : Type} [AddCommGroup M] [Module ℂ M]
    (f : End ℂ M) (U : I → Submodule ℂ M) (span : ⨆ i, U i = ⊤)
    (c : I → ℂ) (e : ∀ i, U i ≤ f.eigenspace (c i)) (z : ℂ) :
    f.eigenspace z ≤ ⨆ i, ⨆ (_ : c i = z), U i := by
  let S := ⨆ i, ⨆ (_ : c i = z), U i
  let R := ⨆ w, ⨆ (_ : w ≠ z), f.eigenspace w
  have inc : S ≤ f.eigenspace z := by
    refine iSup_le fun i => iSup_le fun h => ?_
    rw [← h]; exact e i
  have all : ⊤ ≤ S ⊔ R := by
    rw [← span]
    refine iSup_le fun i => ?_
    by_cases h : c i = z
    · exact le_trans (le_trans (le_iSup (fun _ : c i = z => U i) h)
        (le_iSup (fun i => ⨆ _ : c i = z, U i) i)) le_sup_left
    · have t : f.eigenspace (c i) ≤ R :=
        le_trans (le_iSup (fun _ : c i ≠ z => f.eigenspace (c i)) h)
          (le_iSup (fun w => ⨆ _ : w ≠ z, f.eigenspace w) _)
      exact (e i).trans (t.trans le_sup_right)
  intro x hx
  obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp (all (show x ∈ ⊤ from trivial))
  have m : b ∈ f.eigenspace z := by
    simpa [← eq] using (f.eigenspace z).sub_mem hx (inc ha)
  have zero : b = 0 := (Submodule.disjoint_def.mp
    (iSupIndep_def.mp f.eigenspaces_iSupIndep z)) b m hb
  rw [zero,add_zero] at eq
  exact eq ▸ ha

theorem eligible {i : ℕ} (le : i ≤ 30) (r : ℕ) (k : ℤ) (hk : (k+r)%30 = 0)
    {u : FockSpace} (hu : u ∈ (principalShift ^ i).twistedEigenspace 30 r) :
    u ∈ ⨆ p : Index, ⨆ (_ : 30 ∣ k + offset (30-i) p), bigradα triple p := by
  let f : End ℂ FockSpace := (principalShift ^ i).toLinearEquiv.toLinearMap
  let c := fun p : Index => (zeta : ℂ)^((i:ℤ)*F diagonal p.2)
  have e (p) : bigradα triple p ≤ f.eigenspace (c p) := by
    intro a ha
    apply End.mem_eigenspace_iff.mpr
    exact phase_power i ha
  have h := split_eigen f _ (bigradα_iSup_eq_top triple) c e (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * r) / (30:ℕ))) hu
  revert h
  suffices inc : (⨆ p, ⨆ (_ : c p = Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * r) / (30:ℕ))), bigradα triple p) ≤
      (⨆ p : Index, ⨆ (_ : 30 ∣ k + offset (30-i) p), bigradα triple p) from fun h => inc h
  refine iSup_mono fun p => iSup_le fun eq => ?_
  have phase : (zeta : ℂ)^((i:ℤ)*F diagonal p.2) = (zeta : ℂ)^(-(r:ℤ)) := by
    refine eq.trans ?_
    change Complex.exp _ = Complex.exp _ ^ (-(r:ℤ))
    rw [← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  have nz := zeta_primitive.ne_zero (by decide)
  have t : 30 ∣ (i:ℤ)*F diagonal p.2 + r := by
    rw [← period,zpow_add₀ nz,phase,zpow_neg,inv_mul_cancel₀ (zpow_ne_zero _ nz)]
  have d : 30 ∣ k + offset (30-i) p := by
    have a := dvd_sub (Int.dvd_of_emod_eq_zero hk) t
    have b := dvd_add a (dvd_mul_right (30:ℤ) (F diagonal p.2))
    rw [offset,Int.natCast_sub le]
    convert b using 1
    push_cast
    ring
  exact le_iSup (fun _ : 30 ∣ k + offset (30-i) p => bigradα triple p) d

#print axioms eligible
end MonsterRoute.Neighbour.Li
