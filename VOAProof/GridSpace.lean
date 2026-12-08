import ExactMomenta
import CurrentPeaks
import BackProjection

/-! The full space for a realized return grid and the common fixed
action on every oscillator coefficient. -/
noncomputable section
namespace MonsterRoute.Oscillators
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Reflection
open PowerSectors PowerSectors.Desc
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {n : ℕ} [NeZero n] {e : ExtendsFixed g W}
    (T : ReturnGrid e n)

abbrev fiber (d : ℤ × ℤ) := ↥(T.cell (residue n d.2) (residue n d.1))
abbrev Room := Ambient (fiber T)

def cellAction (i j : Fin n) (u : (orbifold (Subgroup.zpowers g)).carrier) (k : ℤ) : End ℂ (T.cell j i) :=
  (mode ((fixedRow (T.rows i).X T.pos).YM u) k).restrict
    (fun _ hx => fixed_piece (pos := T.pos) (T.rows i).law.row u k hx)

def coefficients {M : Type} [AddCommGroup M] [Module ℂ M] (L : End ℂ M) : End ℂ (Space M) :=
  Finsupp.lsum ℂ fun w => (Finsupp.lsingle w).comp L

def fixedMode (u : (orbifold (Subgroup.zpowers g)).carrier) (k : ℤ) : End ℂ (Room T) :=
  DirectSum.lmap (fun d => coefficients (cellAction T (residue n d.1) (residue n d.2) u k))

theorem fixed_put (d : ℤ × ℤ) (x : fiber T d) (u : (orbifold (Subgroup.zpowers g)).carrier) (k : ℤ) :
    fixedMode T u k (put (fiber T) d x) =
      put (fiber T) d (cellAction T (residue n d.1) (residue n d.2) u k x) := by
  apply DFinsupp.ext
  intro t
  change coefficients (cellAction T (residue n t.1) (residue n t.2) u k) (put (fiber T) d x t) = put (fiber T) d (cellAction T (residue n d.1) (residue n d.2) u k x) t
  by_cases h : d = t
  · subst t
    rw [at_put,at_put]
    exact Finsupp.lsum_single ℂ _ _ _
  rw [off_put _ h,off_put _ h,map_zero]

def place (d : ℤ × ℤ) {i j : Fin n} (hi : residue n d.1 = i) (hj : residue n d.2 = j) :
    T.cell j i →ₗ[ℂ] Room T := by
  subst i j
  exact put (fiber T) d

def AtCharge (d : ℤ × ℤ) (x : Room T) : Prop :=
  ∀ c k, 0 ≤ k → current (fiber T) n (factor n) c k x =
    (if k = 0 then charge (factor n) c d else 0) • x

theorem place_exact (hn : 1 < n) (d : ℤ × ℤ) {i j : Fin n}
    (hi : residue n d.1 = i) (hj : residue n d.2 = j) :
    Function.Injective (place T d hi hj) ∧
    (∀ v, AtCharge T d v ↔ v ∈ LinearMap.range (place T d hi hj)) ∧
    ∀ u k x, fixedMode T u k (place T d hi hj x) =
      place T d hi hj (cellAction T i j u k x) := by
  subst i j
  exact ⟨put_injective _ _,fun v => current_peak _ (by exact_mod_cast (NeZero.ne n))
    (by exact_mod_cast (factor_pos hn).ne') d v,fun u k x => fixed_put T d x u k⟩

theorem res_zero : residue n 0 = (0 : Fin n) := by
  apply Fin.ext
  simp [residue]

theorem res_one (hn : 1 < n) : residue n 1 = (⟨1,hn⟩ : Fin n) := by
  apply Fin.ext
  simp [residue,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hn]

omit [NeZero n] in
theorem integral_cell (hn : 1 < n) :
    integral (T.rows ⟨1,hn⟩).X.twist = T.cell T.baseIndex ⟨1,hn⟩ := by
  let S := T.rows ⟨1,hn⟩
  apply le_antisymm
  · refine iSup_le fun d x hx => End.mem_eigenspace_iff.mpr ?_
    have h := S.law.row.lift.spin _ x hx
    rw [show S.R ^ (⟨1,hn⟩ : Fin n).val = S.R from pow_one _,PowerSectors.turn_int] at h
    exact (by simpa [ReturnGrid.baseIndex] using h)
  intro x hx
  have ex : S.R x = (1:ℂ) • x := by simpa [ReturnGrid.baseIndex] using End.mem_eigenspace_iff.mp hx
  refine by_column T.pos S.law.row one_ne_zero (one_pow n)
    (fun x => x ∈ integral S.X.twist) ?_ (fun _ _ => Submodule.add_mem _) ex
  intro w y hy ey
  by_cases nz : y = 0
  · rw [nz]
    exact Submodule.zero_mem _
  have m : y ∈ T.cell T.baseIndex ⟨1,hn⟩ := End.mem_eigenspace_iff.mpr
    (by simpa [ReturnGrid.baseIndex] using ey)
  obtain ⟨d,hd⟩ := S.law.row.weight _ _ _ hy m nz
  have eq : w = (d:ℂ) := by simpa [ReturnGrid.baseIndex] using hd
  rw [eq] at hy
  exact (le_iSup (fun d : ℤ => S.X.twist.weight (d:ℂ)) d) hy

#print axioms place_exact
#print axioms integral_cell
end MonsterRoute.Oscillators
end
