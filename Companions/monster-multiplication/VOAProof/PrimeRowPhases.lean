import PrimeBareCopy

/-! A whole twisted row is determined by one occurrence of each
separated simple module. No spanning or semisimplicity input is needed. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA Products Fractional Module
open scoped Classical
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {X F : Obj} {g : Aut X.V} {n i : ℕ} [NeZero n]
    {I : FixedCopy F.V g} {s : Sample (g^i) n} {L : Label n → LWModule F.V}

omit [NeZero n] in
private theorem same_copy (dis : Distinct F L) {x y}
    (f : intoTwist I s (L x)) (a : Function.Injective f.val)
    (h : intoTwist I s (L y)) (b : Function.Injective h.val)
    (le : LinearMap.range f.val ≤ LinearMap.range h.val) : x = y := by
  let e := LinearEquiv.ofInjective h.val b
  let t := e.symm.toLinearMap.comp (f.val.codRestrict _ fun v => le ⟨v,rfl⟩)
  have eq (v) : h.val (t v) = f.val v :=
    congrArg Subtype.val (e.apply_symm_apply ⟨f.val v,le ⟨v,rfl⟩⟩)
  apply dis x y t
  · intro u k v
    apply b
    rw [eq,intoTwist.act f,intoTwist.act h,eq]
  obtain ⟨v,_,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (L x).realized
  exact ⟨v,fun z => nv (a ((eq v).symm.trans (by rw [z,map_zero,map_zero])))⟩

private theorem one_phase (per : g^n = 1)
    (r : End ℂ s.carrier) (period : r^n = 1)
    (act : ∀ u k x, r (s.twist.YM u k x) = s.twist.YM (g u) k (r x))
    {M : LWModule F.V} (ir : M.isMod.IsIrreducible)
    (live : ∃ f : intoTwist I s M, f ≠ 0) :
    ∃ (j : ZMod n) (f : intoTwist I s M), Function.Injective f.val ∧
      ∀ x, x ∈ LinearMap.range f.val ↔ r x = Fractional.root n ^ j.val • x := by
  obtain ⟨c,f,nf,eq⟩ := intoTwist.eigenmap I s M r act ir live
  have inj := intoTwist.injective f ir nf
  obtain ⟨v,_,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot M.realized
  have nz : f.val v ≠ 0 := fun z => nv (inj (z.trans (map_zero _).symm))
  have pow (m : ℕ) : (r^m) (f.val v) = c^m • f.val v := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',End.mul_apply,ih,map_smul,eq,smul_smul,pow_succ]
  have root : c^n = 1 := smul_left_injective ℂ nz (by dsimp; rw [← pow,period,one_smul];rfl)
  have nc : c ≠ 0 := fun z => by simp [z,NeZero.ne n] at root
  obtain ⟨k,lt,t⟩ := (primitive (NeZero.pos n)).eq_pow_of_pow_eq_one root
  refine ⟨k,f,inj,fun x => ?_⟩
  rw [ZMod.val_natCast_of_lt lt,t]
  have u := (fixed_seed I s (NeZero.pos n) per (c⁻¹ • r)
    (fun u k x => by simp only [LinearMap.smul_apply,act,map_smul]) f inj
    (fun v => by rw [LinearMap.smul_apply,eq,inv_smul_smul₀ nc])).2 x
  rw [u,LinearMap.smul_apply]
  exact inv_smul_eq_iff₀ nc


/-- Every phase of a common lift is one of the given simple images.
The permutation in this statement does not prescribe the lift labels. -/
theorem fill_phases (hx : Good X) (per : g^n = 1)
    (simple : ∀ x, (L x).isMod.IsIrreducible) (dis : Distinct F L)
    (live : ∀ j, ∃ f : intoTwist I s (L (i,j)), f ≠ 0) :
    ∃ (r : End ℂ s.carrier) (v : s.carrier), v ≠ 0 ∧ r v = v ∧
      (∀ u k x, r (s.twist.YM u k x) = s.twist.YM (g u) k (r x)) ∧
      ∀ a : ZMod n, ∃ (j : ZMod n) (f : intoTwist I s (L (i,j))),
        ∀ x, x ∈ LinearMap.range f.val ↔ r x = Fractional.root n ^ a.val • x := by
  obtain ⟨r,f,inj,act,fix⟩ := normalized I s _ hx (NeZero.pos n) per (simple _) (live 0)
  obtain ⟨v,_,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (L (i,0)).realized
  refine ⟨r,f.val v,fun z => nv (inj (z.trans (map_zero _).symm)),fix _,act,?_⟩
  have period := (fixed_seed I s (NeZero.pos n) per r act f inj fix).1
  choose a h b eq using fun j => one_phase per r period act (simple _) (live j)
  have inj' : Function.Injective a := by
    intro j k e
    have t := same_copy dis (h j) (b j) (h k) (b k)
      (fun x hx => (eq k x).mpr (e ▸ (eq j x).mp hx))
    exact congrArg Prod.snd t
  intro c
  obtain ⟨j,rfl⟩ := Finite.surjective_of_injective inj' c
  exact ⟨j,h j,eq j⟩

theorem constituents_of_live (hx : Good X) (per : g^n = 1)
    (simple : ∀ x, (L x).isMod.IsIrreducible) (dis : Distinct F L)
    (A : Presentation F X L (H n n))
    (phase : ∀ j x, g (A.put j x) = Fractional.root n ^ j.val.2.val • A.put j x)
    (live : ∀ j, ∃ f : intoTwist I s (L (i,j)), f ≠ 0) :
    Constituents I L i s := by
  obtain ⟨r,v,nv,fix,act,all⟩ := fill_phases hx per simple dis live
  refine ⟨live,eq_top_iff.mpr (fun y _ => ?_)⟩
  have p : (g^i)^n = 1 := by rw [← pow_mul,mul_comm,pow_mul,per,one_pow]
  refine single_span s (NeZero.pos n) p nv _ (fun u k => ?_) y
  let C := A.coordinates simple dis
  rw [← C.total u,map_sum,Finset.sum_apply,LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun t _ => ?_
  obtain ⟨j,f,h⟩ := all t.val.2
  refine (le_iSup₂_of_le j f le_rfl : LinearMap.range f.val ≤
    ⨆ j, ⨆ h : intoTwist I s (L (i,j)), LinearMap.range h.val) ?_
  exact (h _).mpr (by rw [act,phase,fix,map_smul,Pi.smul_apply,LinearMap.smul_apply])

#print axioms fill_phases
#print axioms constituents_of_live
end MonsterRoute.Canonical.Subdivision
