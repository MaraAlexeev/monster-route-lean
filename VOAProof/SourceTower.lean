import CoprimeLift

/-! Read the old untwisted states out of a successor over the joint
fixed algebra, and insert integral states of any model of its generator
twist. Both operations use the actual edge inclusion. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA Products Fractional
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1450000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Obj} {g h t : Aut X.V} {z : Aut Y.V} {n m : ℕ}
  {e : ExtendsFixed g Y.V}

structure SourceTower (e : ExtendsFixed g Y.V) (h t : Aut X.V) (z : Aut Y.V) where
  base : FixedCopy (fixedTheory t) z
  inside : ∀ u : (orbifold (Subgroup.zpowers t)).carrier, ∃ v : (orbifold (Subgroup.zpowers g)).carrier, u.val = v.val ∧ base.j.f u = e.f v
  read : Y.A →ₗ[ℂ] X.A
  act : ∀ u i x, read (Y.V.smul (base.j.f u) i x) = X.V.smul u.val i (read x)
  old : ∀ (a : ℂ) (x), g x = x → h x = a • x → ∃ y ∈ part z a, read y = x

theorem source_tower (hx : Good X) (hy : Good Y) (cy : Cyclic n e)
    (comm : Commute g h) (oh : orderOf h = m) (hm : 1 < m) (cop : n.Coprime m)
    (eq : t = g*h) :
    ∃ z : Aut Y.V, orderOf z = n*m ∧ Nonempty (SourceTower e h t z) := by
  subst t
  obtain ⟨z,H,oz,oH,c,fix,a⟩ := lift_coprime hx hy cy comm oh hm cop
  have fs := product_fixed comm cy.2.1 oh cy.1 hm cop
  have ft := product_fixed c oz oH cy.1 hm cop
  have inside (u) : (forgetFixed (g*h)).f u ∈ LinearMap.range (forgetFixed g).f := by
    have m : (g*h) u.val = u.val := u.property _ (Subgroup.mem_zpowers _)
    exact ⟨⟨u.val,fixed_mem g ((fs _).mp m).1⟩,rfl⟩
  let j := (forgetFixed g).factor (forgetFixed (g*h)) inside
  have val (u) : (j.f u).val = u.val := (forgetFixed g).factor_apply _ inside u
  have range : ∀ x, (z*H) x = x ↔ x ∈ LinearMap.range (e.comp j).f := by
    intro x
    rw [ft,fix]
    constructor
    · rintro ⟨⟨u,rfl⟩,held⟩
      have gu : g u.val = u.val := u.property _ (Subgroup.mem_zpowers _)
      have f : g (h u.val) = h u.val := by rw [← Aut.mul_apply,comm.eq,Aut.mul_apply,gu]
      let v : (orbifold (Subgroup.zpowers g)).carrier := ⟨_,fixed_mem g f⟩
      have hu : h u.val = u.val := congrArg Subtype.val (e.inj ((a u v rfl).symm.trans held))
      let t : (orbifold (Subgroup.zpowers (g*h))).carrier :=
        ⟨u.val,fixed_mem _ ((fs _).mpr ⟨gu,hu⟩)⟩
      exact ⟨t,congrArg e.f (Subtype.ext (val t) : j.f t = u)⟩
    · rintro ⟨u,rfl⟩
      have m : (g*h) u.val = u.val := u.property _ (Subgroup.mem_zpowers _)
      exact ⟨⟨j.f u,rfl⟩,a _ _ (by rw [val]; exact ((fs _).mp m).2)⟩

  let K : FixedCopy (fixedTheory g) z := ⟨e,fix⟩
  have per : z^n = 1 := by rw [← oz,pow_orderOf_eq_one]
  let read := (forgetFixed g).f.comp (K.extract per)
  refine ⟨z*H,by rw [c.orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [oz,oH]),oz,oH],
    ⟨⟨⟨e.comp j,range⟩,fun u => ⟨j.f u,(val u).symm,rfl⟩,read,?_,?_⟩⟩⟩
  · intro u i x
    change read (Y.V.smul (K.j.f (j.f u)) i x) = _
    unfold read
    rw [LinearMap.comp_apply,K.extract_act,(forgetFixed g).hom.map_smul,LinearMap.comp_apply]
    exact congrArg (fun p => X.V.smul p i ((forgetFixed g).f (K.extract per x))) (val u)
  · intro b x gx hx
    let u : (orbifold (Subgroup.zpowers g)).carrier := ⟨x,fixed_mem g gx⟩
    have held : z (e.f u) = e.f u := (fix _).mpr ⟨u,rfl⟩
    refine ⟨e.f u,mem.mpr ?_,?_⟩
    · rw [Aut.mul_apply,a u (b • u) hx,map_smul,map_smul,held]
    · have r : K.extract per (e.f u) = u := K.j.inj (by
        rw [K.extract_eq,avg_self (lt_trans zero_lt_one cy.1) one_ne_zero (fixed.mpr held)])
      rw [show read (e.f u) = (forgetFixed g).f (K.extract per (e.f u)) from rfl,r]
      rfl

theorem insert_sample (hx : Good X) (cy : Cyclic n e) (s : Sample g n) :
    ∃ q : s.carrier →ₗ[ℂ] Y.A,
      (∀ x ∈ integral s.twist, q x = 0 → x = 0) ∧
      ∀ (u : (orbifold (Subgroup.zpowers g)).carrier) i x, x ∈ integral s.twist →
        q (s.twist.YM u.val ((n:ℤ)*i) x) = Y.V.smul (e.f u) i (q x) := by
  obtain ⟨hn,og,z,a,pr,oz,fix,sec⟩ := cy
  obtain ⟨t,D,base⟩ := first_over hn pr oz fix (sec 1 (by decide) hn)
  obtain ⟨f,hf⟩ := one_twist hx D.pos (by rw [← og,pow_orderOf_eq_one]) s t
  have into (x) (h : x ∈ integral s.twist) : f x ∈ integral t.twist :=
    (transport_integral s.twist t.twist f hf).le ⟨x,h,rfl⟩
  let l := D.p.comp (part z a).subtype
  have inj : LinearMap.ker l = ⊥ := LinearMap.ker_eq_bot'.mpr fun x h =>
    Subtype.ext (D.inj _ x.property h)
  obtain ⟨r,hr⟩ := l.exists_leftInverse_of_injective inj
  let back := (part z a).subtype.comp r
  have left (x) (h : x ∈ part z a) : back (D.p x) = x :=
    congrArg Subtype.val (LinearMap.congr_fun hr ⟨x,h⟩)
  refine ⟨back.comp f.toLinearMap,?_,?_⟩
  · intro x h zero
    obtain ⟨y,hy,ey⟩ := D.onto _ (into x h)
    change back (f x) = 0 at zero
    rw [← ey,left _ hy] at zero
    exact f.injective (by rw [← ey,zero,map_zero,map_zero])
  · intro u i x h
    obtain ⟨y,hy,ey⟩ := D.onto _ (into x h)
    have m := multiply (fixed.mpr (D.base.fx u)) hy i
    rw [one_mul] at m
    change back (f _) = Y.V.smul _ _ (back (f x))
    rw [hf,← ey,left _ hy,← base]
    change back (firstModes t.twist u i (D.p y)) = _
    rw [← D.intertwine,left _ m]

#print axioms source_tower
#print axioms insert_sample
end MonsterRoute.Canonical
