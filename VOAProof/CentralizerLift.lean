import OneTurn
import CyclicKernel

/-! Lift a commuting source automorphism through an actual cyclic extension.
Twisted uniqueness supplies the first-sector action. Cyclic rigidity extends it
through all products while preserving its prescribed restriction to the base. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA Products Fractional
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Obj} {g : Aut X.V} {z : Aut Y.V} {n : ℕ} {a : ℂ}

abbrev asMap (h : Aut X.V) : Inclusion X.V X.V :=
  ⟨h.toLinearEquiv.toLinearMap,h.toLinearEquiv.injective,
    ⟨h.map_vacuum,h.map_smul'⟩,h.map_omega⟩

theorem first_over {e : ExtendsFixed g Y.V} (hn : 1 < n)
    (pr : IsPrimitiveRoot a n) (ord : orderOf z = n)
    (fix : ∀ x, z x = x ↔ x ∈ LinearMap.range e.f) (sec : Sector n 1 e z (a^1)) :
    ∃ s : Sample g n, ∃ D : Presentation (fixedTheory g) (firstModes s.twist)
      (integral s.twist) n z a, D.base.j = e := by
  unfold Sector at sec
  simp only [pow_one] at sec
  obtain ⟨M,ad,mo,T,p,ir,⟨k,_,live,all⟩,act,eig,inj,occ,_,sel⟩ := sec
  have low : Bottom T ((k:ℂ)/n) := by
    intro v hv
    obtain ⟨m,rfl⟩ := all v hv
    rw [Complex.add_re,show (m:ℂ)/n = ((m:ℝ)/n : ℝ) by push_cast; rfl,Complex.ofReal_re]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
  exact ⟨{carrier := M, twist := T, simple := ir, w := _, low := low, x := x, mem := hx, ne := nz},
    ⟨hn,by rw [← ord,pow_orderOf_eq_one],pr,⟨e,fix⟩,p,act,eig,
      fun y hy => inj y (mem.mp hy),
      by obtain ⟨y,hy,t⟩ := occ; exact ⟨y,mem.mpr hy,t⟩,sel.1 (by simp)⟩,rfl⟩

private theorem twist_action (hx : Good X) (pos : 0 < n) (per : g^n = 1)
    (s : Sample g n) (h : Aut X.V) (comm : Commute g h) :
    ∃ f : s.carrier ≃ₗ[ℂ] s.carrier,
      (∀ u k x, f (s.twist.YM u k x) = s.twist.YM (h u) k (f x)) ∧
      (integral s.twist).map f.toLinearMap = integral s.twist := by
  have eq (x) : g ((asMap h).f x) = (asMap h).f (g x) :=
    congrArg (fun v : Aut X.V => v x) comm.eq
  let T := DoubleCover.pull (asMap h) eq s.twist
  have ir : ∀ S : Submodule ℂ s.carrier, (∀ u k x, x ∈ S → T.YM u k x ∈ S) → S = ⊥ ∨ S = ⊤ := by
    intro S closed
    apply s.simple
    intro u k x m
    obtain ⟨v,rfl⟩ := h.toLinearEquiv.surjective u
    exact closed v k x m
  let t : Sample g n := {s with twist := T, simple := ir}
  obtain ⟨f,hf⟩ := one_twist hx pos per s t
  exact ⟨f,hf,transport_integral s.twist t.twist f hf⟩

/-- Every commuting automorphism lifts, preserving the dual grading.
The restriction is specified using the actual inclusion of the edge. -/
theorem lift_over (hx : Good X) (hy : Good Y) (per : g^n = 1)
    {e : ExtendsFixed g Y.V} (hn : 1 < n)
    (pr : IsPrimitiveRoot a n) (ord : orderOf z = n)
    (fix : ∀ x, z x = x ↔ x ∈ LinearMap.range e.f) (sec : Sector n 1 e z (a^1))
    (h : Aut X.V) (comm : Commute g h) :
    ∃ H : Aut Y.V, Commute z H ∧ ∀ u v : (orbifold (Subgroup.zpowers g)).carrier, h u.val = v.val → H (e.f u) = e.f v := by
  obtain ⟨s,D,base⟩ := first_over hn pr ord fix sec
  obtain ⟨f,hf,ran⟩ := twist_action hx D.pos per s h comm
  have eq (x) : g ((asMap h).f x) = (asMap h).f (g x) :=
    congrArg (fun v : Aut X.V => v x) comm.eq
  let r := DoubleCover.restrict (asMap h) eq
  have rv (u) : (r.f u).val = h u.val := DoubleCover.restrict_val _ _ _
  have sur := DoubleCover.restrict_surj (asMap h) eq h.toLinearEquiv.bijective
  let J : FixedCopy (fixedTheory g) z :=
    ⟨D.base.j.comp r,by
      intro x
      rw [D.base.range]
      exact ⟨fun ⟨u,hu⟩ => by obtain ⟨v,rfl⟩ := sur u; exact ⟨v,hu⟩,
        fun ⟨u,hu⟩ => ⟨r.f u,hu⟩⟩⟩
  let l := D.p.comp (part z a).subtype
  have inj : LinearMap.ker l = ⊥ := LinearMap.ker_eq_bot'.mpr fun x t =>
    Subtype.ext (D.inj _ x.property t)
  obtain ⟨b,hb⟩ := l.exists_leftInverse_of_injective inj
  let q := (part z a).subtype.comp (b.comp (f.toLinearMap.comp D.p))
  have phase (x) : q x ∈ part z a := (b (f (D.p x))).property
  have back (x) : D.p (q x) = f (D.p x) := by
    have m : f (D.p x) ∈ integral s.twist :=
      ran.le ⟨D.p x,D.range.le (LinearMap.mem_range_self D.p x),rfl⟩
    obtain ⟨y,hy,ey⟩ := D.onto _ m
    change D.p (b (f (D.p x))).val = _
    rw [← ey]
    exact congrArg (fun v : part z a => D.p v.val) (LinearMap.congr_fun hb ⟨y,hy⟩)
  have act (u i x) : q (Y.V.smul (D.base.j.f u) i x) = Y.V.smul (J.j.f u) i (q x) := by
    have m := multiply (fixed.mpr (J.fx u)) (phase x) i
    rw [one_mul] at m
    apply sub_eq_zero.mp
    apply D.inj _ ((part z a).sub_mem (phase _) m)
    change D.p (_ - Y.V.smul (D.base.j.f (r.f u)) i (q x)) = 0
    rw [map_sub,back,D.intertwine,D.intertwine,back]
    simp only [firstModes,hf,rv,sub_self]
  have live : ∃ x ∈ part z a, q x ≠ 0 := by
    obtain ⟨x,m,ne⟩ := D.live
    refine ⟨x,m,fun zero => ne (f.injective ?_)⟩
    rw [← back,zero,map_zero,map_zero]
  obtain ⟨j,bij,jb,jz⟩ := D.base.compare_over J q act (fun x _ => phase x) live
    hy.2.1 hy.2.1 D.hn D.period D.period D.primitive
  let H : Aut Y.V :=
    { toLinearEquiv := LinearEquiv.ofBijective j.f bij
      map_vacuum := j.hom.map_vacuum
      map_omega := j.conformal
      map_smul' := j.hom.map_smul }
  refine ⟨H,Aut.ext (LinearEquiv.ext fun x => (jz x).symm),?_⟩
  intro u v huv
  have t : r.f u = v := Subtype.ext ((rv u).trans huv)
  rw [← base,← t]
  exact jb u

#print axioms lift_over
end MonsterRoute.Canonical
