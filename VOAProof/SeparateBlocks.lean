import BottomReadings

/-! A finite tuple may repeat a representation as many times as needed.
A combination of single modes can keep one block of the tuple intact
and annihilate a disjoint block, provided no simple occurs on both sides. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products Canonical
set_option maxHeartbeats 900000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
  {g : Aut V} {N : ℕ} {I : Type} [Fintype I] (D : I → Sample g N)
local notation "P" => Tuple D


/-- Project an arbitrary tuple onto a union of isomorphism classes.
The coefficients of the projection are allowed to depend on the tuple. -/
theorem project_blocks (pos : 0 < N) (per : g^N = 1)
    (keep : I → Prop) [DecidablePred keep]
    (apart : ∀ i j, ¬keep i → keep j → ¬Same (D i) (D j)) (x : P) :
    (fun i => if keep i then x i else 0) ∈ span D x := by
  classical
  let target : P := fun i => if keep i then x i else 0
  have step (s : Finset I) : ∃ y ∈ span D x, ∀ i ∈ s, y i = target i := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases a : ∀ i ∈ s, keep i
      · exact ⟨x,initial D x,fun i hi => (ite_eq_left (a i hi)).symm⟩
      by_cases b : ∀ i ∈ s, ¬keep i
      · exact ⟨0,Submodule.zero_mem _,fun i hi => (ite_eq_right (b i hi)).symm⟩
      push Not at a b
      obtain ⟨i,hi,off⟩ := a
      obtain ⟨j,hj,on⟩ := b
      have ne : i ≠ j := fun e => off (e.symm ▸ on)
      obtain ⟨y,hy,ey⟩ := ih _ (Finset.erase_ssubset hi)
      obtain ⟨z,hz,ez⟩ := ih _ (Finset.erase_ssubset hj)
      by_contra no
      let t := (s.erase i).erase j
      let U := omitSet D x t
      have closed (u k w) (h : w ∈ U) : op D u k w ∈ U :=
        ⟨stable D pos per x u k h.1,fun l hl => by simp [op,h.2 l hl]⟩
      have diff : y-z ∈ U := by
        refine ⟨Submodule.sub_mem _ hy hz,fun l hl => sub_eq_zero.mpr ?_⟩
        obtain ⟨lj,li,ls⟩ := Finset.mem_erase.mp hl |>.imp_right Finset.mem_erase.mp
        exact (ey l (Finset.mem_erase.mpr ⟨li,ls⟩)).trans
          (ez l (Finset.mem_erase.mpr ⟨lj,ls⟩)).symm
      have bad : z j ≠ target j := by
        intro e
        apply no
        refine ⟨z,hz,fun l hl => ?_⟩
        by_cases lj : l = j
        · subst l; exact e
        exact ez l (Finset.mem_erase.mpr ⟨lj,hl⟩)
      have nz : (y-z) j ≠ 0 := sub_ne_zero.mpr (fun e =>
        bad (e.symm.trans (ey j (Finset.mem_erase.mpr ⟨ne.symm,hj⟩))))
      apply apart i j off on (linked D U closed i j (y-z) diff nz ?_)
      intro w hw zero
      by_contra nonzero
      obtain ⟨v,hv,hit⟩ := coordinate D (omitSet D x (s.erase j))
        (fun u k _ h => ⟨stable D pos per x u k h.1,fun l hl => by simp [op,h.2 l hl]⟩)
        j w ⟨hw.1,by
          intro l hl
          by_cases li : l = i
          · subst l; exact zero
          exact hw.2 l (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hl).1,
            Finset.mem_erase.mpr ⟨li,(Finset.mem_erase.mp hl).2⟩⟩)⟩ nonzero (target j-z j)
      apply no
      refine ⟨v+z,Submodule.add_mem _ hv.1 hz,fun l hl => ?_⟩
      change v l + z l = _
      by_cases lj : l = j
      · subst l; rw [hit,sub_add_cancel]
      have m := Finset.mem_erase.mpr ⟨lj,hl⟩
      rw [hv.2 l m,zero_add,ez l m]
  obtain ⟨y,hy,e⟩ := step Finset.univ
  change target ∈ span D x
  rw [← show y = target from funext fun i => e i (Finset.mem_univ _)]
  exact hy

#print axioms project_blocks
end MonsterRoute.Fractional
