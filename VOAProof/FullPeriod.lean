import NoQuarter
import FifthAngles

/-! The full cyclotomic block is forced even with no hypothesis
about twisted energies or the existence of an orbifold. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.IntegralLattice VOA.LatGen VOA.Moonshine Kissing ZhuTest
open VOA.AffineGeneral.LatticeLie Module Fractional Products
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
local notation "Λ" => leech.carrier
variable {N : ℕ} {g : Aut leechVOA}

open PeriodSearch

def CheckedPeriods : Prop :=
  ∀ ds : List ℕ, ds.Pairwise (· ≤ ·) → (∀ d ∈ ds, 1 < d) → size ds = 24 → verify ds = true

theorem force_block (checked : CheckedPeriods)
    (pn : 0 < N) (ord : orderOf g = N) (free : Lifts.Free g)
    (F : Frame leechVOA) (r : Axis → ℕ)
    (ph : ∀ i, 0 < r i ∧ r i < N ∧ (F.b i).val ∈ g.twistedEigenspace N (r i)) :
    ∀ j < N, periodAt N j = N → ∃ i, r i = j := by
  obtain ⟨ds,eq,sorted,good,sz,per⟩ := whole_spectrum pn ord free F r ph
  have div := fun d h => (good d h).2
  have ok := passes_of_angles pn F r (fun i => (ph i).2.2)
  have pass := checked ds sorted (fun d h => (good d h).1) sz
  have goodScore (k) : fails ds k = false := by
    have a := score_nonneg pn div eq ok k 1 (by decide)
    have b := score_nonneg pn div eq ok k (-1) (by decide)
    simp [fails,not_lt_of_ge a,not_lt_of_ge b]
  have contains : N ∈ ds := by
    by_contra bad
    have no : (trials ds).any (fails ds) = false := by simp [List.any_eq_false,goodScore]
    simp [verify,per,bad,no] at pass
    obtain ⟨absent,nonzero⟩ := pass
    have no4 (i) : periodAt N (r i) ≠ 4 := by
      have m : r i ∈ angles r := Multiset.mem_map.mpr ⟨i,by simp,rfl⟩
      rw [eq] at m
      obtain ⟨d,hd,t⟩ := List.mem_flatMap.mp (show r i ∈ ds.flatMap (block N) from m)
      rw [((mem_block pn (div d hd) _).mp t).2]
      exact fun e => absent (e ▸ hd)
    apply nonzero
    have z := signed_cancel_square pn free F r (fun i => (ph i).2.2) no4
    have h : (oddScore ds 1 : ℂ) + (oddScore ds 2 : ℂ) = 0 := by
      rw [odd_eq pn div eq,odd_eq pn div eq,← mul_add,z,mul_zero]
    exact_mod_cast h
  intro j lt period
  have m : j ∈ pieces N ds := List.mem_flatMap.mpr
    ⟨N,contains,(mem_block pn dvd_rfl _).mpr ⟨lt,period⟩⟩
  rw [← eq] at m
  obtain ⟨i,_,h⟩ := Multiset.mem_map.mp m
  exact ⟨i,h⟩

theorem primitive_current_of_check (checked : CheckedPeriods)
    (pn : 0 < N) (ord : orderOf g = N) (free : Lifts.Free g) (vac : FreeCurrents g)
    {b : ℂ} (pr : IsPrimitiveRoot b N) :
    ∃ y ∈ leechVOA.grading 1, g y = b • y ∧ y ≠ 0 := by
  obtain ⟨F⟩ := leech_frame
  obtain ⟨G,r,ph⟩ := eigenframe F pn (by rw [← ord,pow_orderOf_eq_one]) vac
  have : NeZero N := ⟨pn.ne'⟩
  obtain ⟨j,lt,e⟩ := (primitive pn).eq_pow_of_pow_eq_one pr.pow_eq_one
  obtain ⟨i,h⟩ := force_block checked pn ord free G r ph j lt
    (by unfold periodAt; rw [e,← pr.eq_orderOf])
  have t := (ph i).2.2
  rw [← phase_eq,mem,h,e] at t
  exact ⟨_,(G.b i).property,t,fun z => G.b.ne_zero i (Subtype.ext z)⟩

#print axioms force_block
end MonsterRoute.Canonical.Quartic
