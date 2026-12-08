import BottomModes

/-! Lift a bottom vector through the sum of all vacuum copies.
Subtract a vector of positive energy to make the lift have energy
zero modulo vacuum vectors. Every lowering mode on this lift would
then have negative energy in a sum of copies, so it vanishes. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.VertexOperatorAlgebra Module ModuleVacuum
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} (T : WeakModule V M)
local notation "H" => mode (T.YM V.conformalVector) 1
local notation "D" => mode (T.YM V.conformalVector) 0

def copiesSub : WeakModule.Submodule' T where
  carrier := generated T
  act_mem := fun u i _ hx => stable u i hx

def energies : Submodule ℂ M :=
  ⨆ c ∈ Set.range (fun n : ℕ => (n : ℂ)), End.eigenspace H c

theorem spectrum : generated T ≤ energies T ⊓
    (Submodule.map H (generated T) ⊔ LinearMap.ker D) := by
  refine iSup_le fun f => iSup_le fun hf => ?_
  rintro _ ⟨u,rfl⟩
  let S := energies T ⊓ (Submodule.map H (generated T) ⊔ LinearMap.ker D)
  refine Parity.by_grade V (fun v => f v ∈ S) ?_ (by simp)
    (fun a b ha hb => by rw [map_add]; exact S.add_mem ha hb) u
  intro k v hv
  rcases lt_or_ge k 0 with neg|nn
  · rw [V.positivity _ neg,Submodule.mem_bot] at hv
    simp [hv]
  have e : H (f v) = (k:ℂ) • f v := by
    change T.act V.conformalVector 1 (f v) = _
    rw [← hf,show V.smul V.conformalVector 1 v = (k:ℂ) • v from V.L_zero_grading v hv,map_smul]
  refine ⟨Submodule.mem_iSup_of_mem (k:ℂ) (Submodule.mem_iSup_of_mem
    (show (k:ℂ) ∈ Set.range (fun n : ℕ => (n : ℂ)) from ⟨k.toNat,by change (k.toNat:ℂ) = (k:ℂ); rw [← Int.cast_natCast,Int.toNat_of_nonneg nn]⟩)
    (End.mem_eigenspace_iff.mpr e)),?_⟩
  rcases eq_or_lt_of_le nn with rfl|pos
  · apply Submodule.mem_sup_right
    rw [LinearMap.mem_ker]
    change T.act V.conformalVector 0 (f v) = 0
    rw [← hf]
    rw [V.vacuum_grade,Submodule.mem_span_singleton] at hv
    obtain ⟨c,rfl⟩ := hv
    rw [PreVertexAlgebra.smul_smul_right,PreVertexAlgebra.smul_def,(V.creation V.conformalVector).2 0 le_rfl,smul_zero,map_zero]
  · apply Submodule.mem_sup_left
    have a : f v ∈ generated T :=
      (le_iSup₂_of_le f hf le_rfl : LinearMap.range f ≤ generated T) ⟨v,rfl⟩
    exact ⟨_,(generated T).smul_mem (k:ℂ)⁻¹ a,by
      rw [map_smul,e,inv_smul_smul₀ (Int.cast_ne_zero.mpr pos.ne')]⟩

theorem negative {x : M} (hx : x ∈ generated T) {d : ℤ} (neg : d < 0)
    (e : H x = (d:ℂ) • x) : x = 0 := by
  have bad : (d:ℂ) ∉ Set.range (fun n : ℕ => (n : ℂ)) := by
    rintro ⟨n,eq⟩
    change (n:ℂ) = (d:ℂ) at eq
    have : (n:ℤ) = d := by exact_mod_cast eq
    omega
  have dis := (End.eigenspaces_iSupIndep H).disjoint_biSup bad
  exact (Submodule.disjoint_def.mp dis) x (End.mem_eigenspace_iff.mpr e) (spectrum T hx).1

theorem lift_of_bottom (stress : V.conformalVector ∈ O V)
    (bottom : Omega T ≤ generated T) (x : M)
    (lo : ∀ k u, u ∈ V.grading k → ∀ i, k ≤ i → mode (T.YM u) i x ∈ generated T) :
    x ∈ generated T := by
  let S := copiesSub T
  let Q := T.quotient S
  have bot : S.carrier.mkQ x ∈ Omega Q := by
    intro k u hu i le
    change Q.act u i (Submodule.Quotient.mk x) = 0
    rw [show Q = T.quotient S from rfl,WeakModule.quotient_act_mk]
    exact (Submodule.Quotient.mk_eq_zero S.carrier).mpr (lo k u hu i le)
  have hx : H x ∈ generated T := by
    have e := energy_of_stress Q stress bot
    change (T.quotient S).act V.conformalVector 1 (Submodule.Quotient.mk x) = 0 at e
    rw [WeakModule.quotient_act_mk] at e
    exact (Submodule.Quotient.mk_eq_zero S.carrier).mp e
  obtain ⟨_,⟨y,hy,rfl⟩,v,hv,eq⟩ := Submodule.mem_sup.mp (spectrum T hx).2
  have b : x-y ∈ Omega T := by
    intro k u hu i le
    rcases lt_or_ge i 0 with neg|nn
    · rw [V.positivity k (by omega),Submodule.mem_bot] at hu
      simp [hu]
    apply negative T (d := k-i-1) ?_ (by omega)
    · rw [energy T hu,map_sub (H),← eq,add_sub_cancel_left,
        show mode (T.YM u) i v = 0 from ModuleVacuum.regular (T := T) (x := v) hv u i nn,add_zero]
    · rw [map_sub]
      exact (generated T).sub_mem (lo k u hu i le) (stable u i hy)
  have w := bottom b
  simpa using (generated T).add_mem w hy

theorem lift (h : Vanishes V) (x : M)
    (lo : ∀ k u, u ∈ V.grading k → ∀ i, k ≤ i → mode (T.YM u) i x ∈ generated T) :
    x ∈ generated T :=
  lift_of_bottom T (h 2 (by decide) V.conformal_mem)
    (fun _ hx => ModuleVacuum.mem (bottom_translation T h hx)) x lo

#print axioms lift
end MonsterRoute.Canonical.ZhuTest
