import ShellCoordinates

/-! The quartic shell inequality expressed entirely in terms of
the 24 angles that also determine the twisted energies. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.IntegralLattice VOA.LatGen VOA.Moonshine Kissing ZhuTest MvPolynomial
open scoped Matrix
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
local notation "J" => Fin (rank leech)
open VOA.AffineGeneral.LatticeLie Module Fractional Products
local notation "H" => leechVOA.grading 1
local notation "Λ" => leech.carrier
local notation "G" => Aut leechVOA

variable {g : G} {N : ℕ}

theorem pow_eigen {x : H} {a : ℂ} (h : currentMap g x = a • x) (k : ℕ) :
    currentMap (g^k) x = a^k • x := by
  induction k with
  | zero => rw [pow_zero,pow_zero,one_smul]; rfl
  | succ k ih =>
    rw [pow_succ',pow_succ]
    change currentMap g (currentMap (g^k) x) = _
    rw [ih,map_smul,h,smul_smul,mul_comm]

theorem inv_eigen {x : H} {a : ℂ} (nz : a ≠ 0) (h : currentMap g x = a • x) :
    currentMap g⁻¹ x = a⁻¹ • x := by
  have e : currentMap g⁻¹ (currentMap g x) = x := by
    change currentMap (g⁻¹ * g) x = x
    rw [inv_mul_cancel]; rfl
  rw [h,map_smul] at e
  exact (inv_smul_eq_iff₀ nz).mpr e.symm |>.symm

def angleTrace (N : ℕ) (r : Axis → ℕ) (k : ℕ) (z : ℤ) (j : ℕ) :=
  ∑ i, ((z:ℂ)/2 * ((Fractional.root N ^ r i)^k + ((Fractional.root N ^ r i)^k)⁻¹))^j

theorem transport_traces (pn : 0 < N) (F : Frame leechVOA) (r : Axis → ℕ)
    (ph : ∀ i, (F.b i).val ∈ g.twistedEigenspace N (r i)) (k : ℕ) {z : ℤ} (hz : z*z=1) :
    traces (symmPart (matrixOf (signed (g^k) z))) = angleTrace N r k z := by
  obtain ⟨d,coord⟩ := current_coordinates
  funext j
  rw [traces,← Matrix.trace_toLin_eq _ d,Matrix.toLin_pow,matrix_action (g^k) hz d coord,
    LinearMap.trace_eq_matrix_trace _ F.b,Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  let a := (Fractional.root N ^ r i)^k
  let L : Module.End ℂ H := ((z:ℂ)/2) • (currentMap (g^k) + currentMap (g^k)⁻¹)
  let w := (z:ℂ)/2 * (a + a⁻¹)
  have nz : a ≠ 0 := pow_ne_zero _ (pow_ne_zero _ ((primitive pn).ne_zero pn.ne'))
  have h := ph i
  rw [← phase_eq,mem] at h
  have h' : currentMap (g^k) (F.b i) = a • F.b i :=
    pow_eigen (g := g) (a := Fractional.root N ^ r i) (Subtype.ext h) k
  have t : L (F.b i) = w • F.b i := by
    unfold L w
    rw [LinearMap.smul_apply,LinearMap.add_apply,h',inv_eigen nz h',← add_smul,smul_smul]
  have powL (m : ℕ) : (L^m) (F.b i) = w^m • F.b i := by
    induction m with
    | zero => rw [pow_zero,pow_zero,one_smul]; rfl
    | succ m ih => rw [pow_succ',Module.End.mul_apply,ih,map_smul,t,smul_smul,pow_succ]
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,powL]
  simp [w,a]

def passes (N : ℕ) (r : Axis → ℕ) : Prop :=
  ∀ (k : ℕ) (z : ℤ), z*z=1 →
    let t := numerator (angleTrace N r k z)
    ∃ m : ℤ, 0 ≤ m ∧ 48*t 4 - 2520*t 3 + 35280*t 2 - 131040*t 1 = (m:ℂ)

theorem passes_of_angles (pn : 0 < N) (F : Frame leechVOA) (r : Axis → ℕ)
    (ph : ∀ i, (F.b i).val ∈ g.twistedEigenspace N (r i)) : passes N r := by
  intro k z hz
  have h := quartic_bound (signed (g^k) z) (fun x => signed_iso _ hz x x)
  unfold obstruction at h
  rw [transport_traces pn F r ph k hz] at h
  exact h

theorem quiet_angles {Y : Obj} {e : ExtendsFixed g Y.V} (cy : Cyclic N e) (q : Y.quiet) :
    ∃ (r : Axis → ℕ) (a : ℕ), (∀ i, 0 < r i ∧ r i < N) ∧
      0 < a ∧ Balance N a r ∧ AvoidsOne N a r ∧ passes N r := by
  obtain ⟨F,r,a,ph,p,b,v,_⟩ := leech_spectrum cy q
  exact ⟨r,a,fun i => ⟨(ph i).1,(ph i).2.1⟩,p,b,v,
    passes_of_angles (lt_trans zero_lt_one cy.1) F r (fun i => (ph i).2.2)⟩

#print axioms transport_traces
#print axioms passes_of_angles
#print axioms quiet_angles
#check quiet_angles
end MonsterRoute.Canonical.Quartic
