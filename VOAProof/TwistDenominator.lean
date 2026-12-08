import FractionalDegree

/-! A twist presented with a multiple of the true denominator restricts
to the smaller denominator without changing its weight spaces, integral
modes or irreducibility. This permits the non-generator sectors of a
mixed turn to be compared with the two ordinary generator twists. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N n d : ℕ}

theorem enlarge_phase (pn : 0 < n) (pd : 0 < d) (eq : N = d*n) (j : ℕ) :
    g.twistedEigenspace n j = g.twistedEigenspace N (d*j) := by
  subst N
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast pn.ne'
  have hd : (d:ℂ) ≠ 0 := by exact_mod_cast pd.ne'
  unfold Aut.twistedEigenspace
  push_cast
  congr 2
  field_simp

theorem enlarge_index (pd : 0 < d) (eq : N = d*n) (j : ℕ) (k : ℤ) :
    ((d:ℤ)*k + ((d*j:ℕ):ℤ)) % N = 0 ↔ (k+j) % (n:ℤ) = 0 := by
  subst N
  have hd : (d:ℤ) ≠ 0 := by omega
  push_cast
  rw [← mul_add,← Int.dvd_iff_emod_eq_zero,← Int.dvd_iff_emod_eq_zero]
  exact mul_dvd_mul_iff_left hd

def shrink (T : TwistedModule g N M) (pn : 0 < n) (pd : 0 < d) (eq : N = d*n) :
    TwistedModule g n M where
  YM := { toFun := fun u k => T.YM u (d*k)
          map_add' := fun x y => by funext k; rw [map_add]; rfl
          map_smul' := fun c x => by funext k; rw [map_smul]; rfl }
  vacuum_YM := by
    intro k
    have hd : (d:ℤ) ≠ 0 := by omega
    change T.YM _ _ = _
    simp only [T.vacuum_YM,eq,Nat.cast_mul,← mul_neg,mul_right_inj' hd]
  truncation := by
    intro u x
    obtain ⟨K,h⟩ := T.truncation u x
    refine ⟨max K 0,fun k hk => h _ ?_⟩
    exact (le_trans (le_max_left _ _) hk).trans
      (le_mul_of_one_le_left (le_trans (le_max_right _ _) hk) (by omega))
  support := by
    intro j u hu k hk
    rw [enlarge_phase pn pd eq] at hu
    exact T.support _ _ hu _ (mt (enlarge_index pd eq j k).mp hk)
  jacobi := by
    intro j u hu v x l k m hk
    rw [enlarge_phase pn pd eq] at hu
    have t := T.jacobi _ u hu v x l (d*k) (d*m) ((enlarge_index pd eq j k).mpr hk)
    have hn : (n:ℂ) ≠ 0 := by exact_mod_cast pn.ne'
    have hd : (d:ℂ) ≠ 0 := by exact_mod_cast pd.ne'
    have r : (((d:ℤ)*k:ℤ):ℂ)/N = (k:ℂ)/n := by rw [eq]; push_cast; field_simp
    have a (k i : ℤ) : l*N + d*k - i*N = d*(l*n+k-i*n) := by rw [eq,Nat.cast_mul]; ring
    have b (k i : ℤ) : d*k + i*N = d*(k+i*n) := by rw [eq,Nat.cast_mul]; ring
    have c (i : ℤ) : (d:ℤ)*k+d*m-i*N = d*(k+m-i*n) := by rw [eq,Nat.cast_mul]; ring
    simp only [r,a,b,c] at t
    exact t
  weight := T.weight
  isInternal := T.isInternal
  L0_weight := by
    intro a x hx
    change T.YM _ ((d:ℤ)*n) x = _
    rw [← Nat.cast_mul,← eq]
    exact T.L0_weight _ _ hx
  finrank := T.finrank
  boundedBelow := T.boundedBelow

theorem off_grid (T : TwistedModule g N M) (pn : 0 < n) (pd : 0 < d) (eq : N = d*n)
    (per : g^n = 1) (u : A) (k : ℤ) (off : ¬(d:ℤ) ∣ k) : T.YM u k = 0 := by
  let f : A →ₗ[ℂ] End ℂ M := { toFun := fun x => T.YM x k,
                                 map_add' := fun x y => by rw [map_add]; rfl,
                                 map_smul' := fun c x => by rw [map_smul]; rfl }
  have top := split pn per (LinearMap.ker f) (by
    intro j x hx
    rw [enlarge_phase pn pd eq] at hx
    apply T.support _ _ hx
    intro h
    rw [← Int.dvd_iff_emod_eq_zero,eq,Nat.cast_mul,Nat.cast_mul] at h
    exact off ((dvd_add_left (dvd_mul_right (d:ℤ) (j:ℤ))).mp
      (dvd_trans (dvd_mul_right _ _) h)))
  exact (show u ∈ LinearMap.ker f by rw [top]; trivial)

theorem shrink_simple (T : TwistedModule g N M) (pn : 0 < n) (pd : 0 < d) (eq : N = d*n)
    (per : g^n = 1)
    (simple : ∀ S : Submodule ℂ M, (∀ u k x, x ∈ S → T.YM u k x ∈ S) → S = ⊥ ∨ S = ⊤)
    (S : Submodule ℂ M) (closed : ∀ u k x, x ∈ S → (shrink T pn pd eq).YM u k x ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  apply simple
  intro u k x hx
  by_cases h : (d:ℤ) ∣ k
  · obtain ⟨i,rfl⟩ := h
    exact closed u i x hx
  rw [off_grid T pn pd eq per _ _ h]
  exact S.zero_mem

#print axioms shrink
#print axioms shrink_simple
end MonsterRoute.Fractional
