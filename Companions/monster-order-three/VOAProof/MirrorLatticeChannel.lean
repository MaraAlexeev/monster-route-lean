import MirrorChannelLine
import VOA.Classification.COne.LatticeNice

/-! The lattice has exactly one allowed intermediate channel. Both
classification and multiplicity one are already theorems in LeanVOA. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA Module VOA.Classification.COne VOA.Classification.COne.LatMod VOA.Huang.LatFus
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 12000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n]

theorem lattice_divides {j k l : ℤ} (i : Op (lattice n j) (lattice n k) (lattice n l))
    (h : i ≠ 0) : 2*(n:ℤ) ∣ l-j-k := by
  by_contra d
  exact h (Subtype.ext (intertwiner_eq_zero n (NeZero.pos n) d i.property))

theorem lattice_spans {j k l : ℤ} (i : Op (lattice n j) (lattice n k) (lattice n l))
    (h : i ≠ 0) : Spans i := by
  have d := lattice_divides i h
  have e : finrank ℂ (Op (lattice n j) (lattice n k) (lattice n l)) = 1 := by
    have a := fusionRule_latticeModule n (NeZero.pos n) j k l
    rw [ite_eq_left (Int.emod_eq_zero_of_dvd d)] at a
    exact a
  intro v
  obtain ⟨a,t⟩ := (finrank_eq_one_iff_of_nonzero' i h).mp e v
  exact ⟨a,t.symm⟩

theorem lattice_forced {j k l : ℤ} (i : Op (lattice n j) (lattice n k) (lattice n l))
    (h : i ≠ 0) : Forced (lattice n j) (lattice n k) (lattice n l) := by
  intro Z z C c
  obtain ⟨m,⟨f⟩⟩ := exists_latticeModule_equiv_int (m := n) (hm := NeZero.pos n) Z.isMod z
  have a : LWModule.Iso (rankOne n) Z (lattice n m) := ⟨f.symm⟩
  obtain ⟨b,hb⟩ := move_nonzero C c ⟨⟨LinearEquiv.refl ℂ _,fun _ _ _ => rfl⟩⟩
    ⟨⟨LinearEquiv.refl ℂ _,fun _ _ _ => rfl⟩⟩ a
  have d : 2*(n:ℤ) ∣ l-m := by
    rw [show l-m=(l-j-k)-(m-j-k) by ring]
    exact dvd_sub (lattice_divides i h) (lattice_divides b hb)
  obtain ⟨g⟩ := (latticeModule_iso_iff n (NeZero.pos n) l m).mpr d
  exact ⟨g.trans f⟩

theorem lattice_channel {j k l m p : ℤ}
    (H : Op (lattice n l) (lattice n m) (lattice n p))
    (G : Op (lattice n j) (lattice n k) (lattice n l)) (h : H ≠ 0) (g : G ≠ 0) :
    OneChannel (P := lattice n j) (Q := lattice n k) (N := lattice n l)
      (R := lattice n m) (S := lattice n p) H.1 G.1 :=
  one_channel H G (lattice_forced G g) (lattice_spans H h) (lattice_spans G g)

#print axioms lattice_channel
end MonsterRoute.Reflection.Single.Series
end
