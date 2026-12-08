import IntegralShift

/-! At every integral displacement the corrected fields are the
ordinary lattice fields written in translated coordinates. -/
noncomputable section
namespace MonsterRoute.Neighbour.Li
open VOA VOA.LatGen VOA.CartanLattices Module Canonical
local notation "V" => start 3

open VOA.Moonshine HeisenbergN

def agrees (s : ℕ) (q : ℤ) : Submodule ℂ FockSpace where
  carrier := {u | ∃ b : ℕ, ∀ N ≥ b, ∀ n x, cut (30*s) N u n x = pull s q u n x}
  zero_mem' := ⟨0,fun _ _ _ _ => by simp [cut,pull,PreVertexAlgebra.smul_zero_left]⟩
  add_mem' := by
    rintro u v ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨max a b,fun N le n x => ?_⟩
    have h := congrArg₂ (· + ·) (ha N (by omega) n x) (hb N (by omega) n x)
    simpa only [cut,pull,map_add,PreVertexAlgebra.smul_add_left,Finset.sum_add_distrib] using h
  smul_mem' := by
    rintro c u ⟨a,ha⟩
    refine ⟨a,fun N le n x => ?_⟩
    have h := congrArg (c • ·) (ha N le n x)
    simpa only [cut,pull,map_smul,PreVertexAlgebra.smul_smul_left,Finset.smul_sum] using h

theorem agrees_create {s : ℕ} {q : ℤ} {u} (hu : u ∈ agrees s q)
    (a : triple.carrier) (r : ℕ) (pos : 0 < r) :
    osc a (-(r:ℤ)) u ∈ agrees s q := by
  obtain ⟨b,h⟩ := hu
  refine ⟨r+b,fun N le n x => ?_⟩
  obtain ⟨d,rfl⟩ : ∃ d, N = r+d := ⟨N-r,by omega⟩
  have e : cut (30*s) (r+d) u = pull s q u := funext fun m => funext (h _ (by omega) m)
  rw [cut_creation _ _ _ _ _ pos,e,h d (by omega),pull_creation _ _ _ _ _ pos]

theorem cut_stable (j : ℕ) {p : Index} {u} (hu : u ∈ bigradα triple p)
    (N : ℕ) (le : p.1.toNat < N) (n : ℤ) (x) :
    cut j N u n x = cut j (p.1.toNat+1) u n x := by
  unfold cut
  symm
  apply Finset.sum_subset (Finset.range_mono le)
  intro k _ hk
  rw [Finset.mem_range] at hk
  rw [coeff_zero j hu k (by omega),PreVertexAlgebra.smul_zero_left]

theorem agrees_charge (s : ℕ) (a : triple.carrier) :
    latChargeGen triple a ∈ agrees s (F diagonal a) := by
  have g : latChargeGen triple a ∈ bigradα triple (0,a) :=
    ⟨vacuumN triple.rank,mem_gradingZN_of_gradingWN (vacuumN_mem_gradingWN _),rfl⟩
  refine ⟨1,fun N le n x => ?_⟩
  rw [cut_stable _ g N le]
  simp only [cut,Int.toNat_zero,zero_add,Finset.range_one,Finset.sum_singleton,
    Nat.cast_zero,sub_zero,show coeff (30*s) 0 = 1 by rw [coeff],End.one_apply]
  unfold pull
  apply (T s).injective
  rw [LinearEquiv.apply_symm_apply]
  have h := translate_charge triple (copies_even e8_even 3) (copies_pos e8_posDef 3)
    ((s:ℤ) • diagonal) a 1 (n-s*F diagonal a) x
  rw [one_smul,map_smul,smul_eq_mul,show triple.form a diagonal = F diagonal a from fsym _ _,
    sub_add_cancel] at h
  exact h.symm

theorem agrees_sector (s : ℕ) (a : triple.carrier) :
    chargeSec triple a ≤ agrees s (F diagonal a) := by
  apply le_trans (chargeSec_le_span_word triple a)
  rw [Submodule.span_le]
  rintro _ ⟨l,rfl⟩
  induction l with
  | nil => exact agrees_charge s a
  | cons p l ih =>
    rw [wordStateLatGen_cons,← smul_heisSt triple (copies_even e8_even 3) (copies_pos e8_posDef 3)]
    let w := wordStateLatGen triple l a
    let f : End ℂ FockSpace :=
      { toFun := fun b => (V).smul b (-(p.1:ℤ)-1) w
        map_add' := fun _ _ => PreVertexAlgebra.smul_add_left _ _ _ _ _
        map_smul' := fun c b => by rw [PreVertexAlgebra.smul_smul_left,RingHom.id_apply] }
    have inc : Submodule.span ℂ (Set.range (hSt triple)) ≤ (agrees s (F diagonal a)).comap f := by
      rw [Submodule.span_le]
      rintro _ ⟨b,rfl⟩
      have t := agrees_create ih b (p.1+1) (by omega)
      rw [show -((p.1+1:ℕ):ℤ) = -(p.1:ℤ)-1 by omega] at t
      exact t
    exact inc (heisSt_mem_span_hSt triple (copies_pos e8_posDef 3) p.2)

theorem integral_nodes (s : ℕ) {p : Index} {u} (hu : u ∈ bigradα triple p)
    (n : ℤ) (x) :
    cut (30*s) (p.1.toNat+1) u n x = pull s (F diagonal p.2) u n x := by
  obtain ⟨b,h⟩ := agrees_sector s p.2 (bigradα_le_chargeSec triple p.1 p.2 hu)
  exact (cut_stable (30*s) hu (b+p.1.toNat+1) (by omega) n x).symm.trans
    (h _ (by omega) n x)

#print axioms integral_nodes
end MonsterRoute.Neighbour.Li
