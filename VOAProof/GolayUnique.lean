import Labels

/-! The eleven rows and the complementary dodecad are a systematic
generating set. In the common numbering all twelve have fixed entries. -/
noncomputable section
namespace MonsterRoute.Canonical.Kissing
open Code Finset

namespace Side
variable {W : Bin} (s : Side W)
theorem opp_zero {i} (hi : i ∈ s.A) : s.opp.d i = 0 := by
  change s.d i + 1 = 0
  rw [(s.mem_D i).mp (s.inD hi),bit_add]

theorem expand {x} (hx : x ∈ W) :
    x = x s.b • s.opp.d + ∑ i ∈ s.A, x i • s.row i := by
  apply sub_eq_zero.mp
  apply s.zero_info _ (W.sub_mem hx (W.add_mem (W.smul_mem _ s.opp.mem)
    (Submodule.sum_mem W (fun i _ => W.smul_mem _ (s.row_mem i)))))
  intro j hj
  rw [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Finset.sum_apply]
  rcases mem_insert.mp hj with e|h
  · subst j
    rw [show s.opp.d s.b = 1 from s.opp.da,sum_eq_zero (fun i hi => by
      rw [Pi.smul_apply,s.at_b hi,smul_zero])]
    simp
    exact sub_self _
  rw [s.opp_zero h,smul_zero,zero_add,Finset.sum_eq_single_of_mem j h]
  · simp [s.entry j h]
    exact sub_self _
  · intro i _ n
    simp [s.entry i h,n.symm]
end Side

namespace Chart
variable {W B : Bin} {s : Side W} {t : Side B} (z : Chart s) (w : Chart t)

theorem copy_d : permEquiv (z.change w) t.opp.d = s.opp.d := by
  funext k
  change t.opp.d (z.change w k) = s.opp.d k
  rcases z.casesE k with e|e|⟨i,e⟩|⟨j,e⟩ <;> subst k
  · rw [z.same_a w]; exact t.opp.db.trans s.opp.db.symm
  · rw [z.same_b w]; exact t.opp.da.trans s.opp.da.symm
  · rw [z.same_r w,t.opp_zero (w.rm i),s.opp_zero (z.rm i)]
  · rw [z.same_c w,(t.opp.mem_D _).mp (t.opp.inD (w.cm j)),(s.opp.mem_D _).mp (s.opp.inD (z.cm j))]

theorem zero_iff (i j) : s.row (z.r i) (z.c j) = 0 ↔ incident i j := by
  simpa only [Side.block,mem_sdiff,z.cm j,true_and,mem_support,not_not] using z.incidence i j

theorem copy_row (i) : permEquiv (z.change w) (t.row (w.r i)) = s.row (z.r i) := by
  funext k
  change t.row (w.r i) (z.change w k) = s.row (z.r i) k
  rcases z.casesE k with e|e|⟨a,e⟩|⟨j,e⟩ <;> subst k
  · rw [z.same_a w,t.at_a (w.rm i),s.at_a (z.rm i)]
  · rw [z.same_b w,t.at_b (w.rm i),s.at_b (z.rm i)]
  · rw [z.same_r w,t.entry _ (w.rm a),s.entry _ (z.rm a)]
    simp only [w.r_inj.eq_iff,z.r_inj.eq_iff]
  · rw [z.same_c w]
    apply (show ∀ a b : Bit, (a = 0 ↔ b = 0) → a = b by decide)
    rw [w.zero_iff,z.zero_iff]

theorem copy_word (x) (hx : x ∈ B) : permEquiv (z.change w) x ∈ W := by
  rw [t.expand hx,map_add,map_smul,z.copy_d w,map_sum]
  refine W.add_mem (W.smul_mem _ s.opp.mem) (Submodule.sum_mem W ?_)
  intro j hj
  obtain ⟨i,rfl⟩ := w.r_sur hj
  rw [map_smul,z.copy_row w]
  exact W.smul_mem _ (s.row_mem _)
end Chart

theorem chart_exists {W : Bin} (h : Extremal W) : ∃ s : Side W, Nonempty (Chart s) := by
  obtain ⟨s⟩ := side_exists h
  obtain ⟨m,n⟩ := Mark.normalize s.plane
  exact ⟨s,⟨⟨m,n⟩⟩⟩

/-- Exact equivalence, in both directions, for any two such codes. -/
theorem equivalent {W B : Bin} (h : Extremal W) (k : Extremal B) :
    ∃ σ : Equiv.Perm E, ∀ x, permEquiv σ x ∈ W ↔ x ∈ B := by
  obtain ⟨_,⟨z⟩⟩ := chart_exists h
  obtain ⟨_,⟨w⟩⟩ := chart_exists k
  refine ⟨z.change w,fun x => ⟨fun hx => ?_,z.copy_word w x⟩⟩
  have t := w.copy_word z _ hx
  have e : permEquiv (w.change z) (permEquiv (z.change w) x) = x := by
    funext i
    change x (z.change w (w.change z i)) = x i
    simp [Chart.change]
  rwa [e] at t

theorem golay_unique : CodeUniqueness := by
  intro W h
  have g : Extremal golay :=
    ⟨golay_isSelfDual,golay_isDoublyEven,fun _ hc => golay_eight_le_weight hc⟩
  obtain ⟨σ,e⟩ := equivalent h g
  exact ⟨σ,fun x => (e x).mpr⟩

#print axioms equivalent
#print axioms golay_unique
end MonsterRoute.Canonical.Kissing
