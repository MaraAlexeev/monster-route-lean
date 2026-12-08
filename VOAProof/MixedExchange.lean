import MixedSelf
import ChargedCopies

/-! Use the ordinary reflection comparison for the product turn twice,
with the Weyl element and its inverse. This gives inverse neutral maps
without assuming that a chosen Weyl representative squares to one.
No reflection or phase placement for either final successor is used. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA Products Fractional Reflection
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Obj} {t : Aut X.V} {z : Aut Y.V} {n : ℕ} {a b : ℂ}
  {e : ExtendsFixed t Y.V}
  {A : Type} [AddCommGroup A] [Module ℂ A] {W : VertexOperatorAlgebra A}
  {r : Roots W} {D : Neutral r (fixedTheory t)} {s : Sample t n}

def OrdinaryMirror (t : Aut X.V) (n : ℕ) : Prop :=
  ∃ (s : Sample t n) (A : Type) (_ad : AddCommGroup A) (_mo : @Module ℂ A _ _ad.toAddCommMonoid)
    (W : VertexOperatorAlgebra A) (r : Roots W) (D : Neutral r (fixedTheory t)) (a : ℂ),
    IsPrimitiveRoot a n ∧ Nonempty (Sectors D (original t) a (firstModes s.twist) (integral s.twist))

theorem exchange_by (hx : Good X) (hy : Good Y) (hn : 1 < n)
    (pt : t^n = 1) (pa : IsPrimitiveRoot a n) (oz : orderOf z = n)
    (fix : ∀ x, z x = x ↔ x ∈ LinearMap.range e.f)
    (sec : Sector n 1 e z (a^1))
    (pb : IsPrimitiveRoot b n)
    (T : Sectors D (original t) b (firstModes s.twist) (integral s.twist))
    {P Q : Inclusion (fixedTheory t) (fixedTheory t)} (l : Function.LeftInverse Q.f P.f) (rr : Function.RightInverse Q.f P.f)
    (F : Aut W) (neutral : ∀ u, F (D.put u) = D.put (P.f u))
    (peak : ∀ x, r.Peak 1 T.charge x → r.Peak (-1) T.charge (F x)) :
    Exchange (X := X) e z a n Q := by
  obtain ⟨v,B,base⟩ := first_over hn pa oz fix sec
  obtain ⟨f,hf⟩ := one_twist hx B.pos pt v s
  have ran := transport_integral v.twist s.twist f hf
  let p := f.toLinearMap.comp B.p
  have into (y) : p y ∈ integral s.twist :=
    ran.le ⟨_,B.range.le (LinearMap.mem_range_self B.p y),rfl⟩
  let q := T.back.comp (F.toLinearEquiv.toLinearMap.comp (T.twisted.comp p))
  have pk (y) := peak _ (T.peak _ (into y))
  have partq (y) : q y ∈ part t b := T.phase _ (pk y)
  have recover (y) : T.ordinary (q y) = F (T.twisted (p y)) := T.right _ (pk y)
  obtain ⟨k,hk,per,fx⟩ := relabel B.pos B.period pb pa
  let I : FixedCopy (fixedTheory t) (z^k) := ⟨e,fun x => (fx x).trans (fix x)⟩
  let J : FixedCopy (fixedTheory t) t :=
    ⟨(original t).j.comp P,fun x => by
      rw [(original t).range]
      exact ⟨fun ⟨u,h⟩ => ⟨Q.f u, (congrArg (original t).j.f (rr u)).trans h⟩,
        fun ⟨u,h⟩ => ⟨P.f u,h⟩⟩⟩
  have act (u i y) : q (Y.V.smul (I.j.f u) i y) = X.V.smul (J.j.f u) i (q y) := by
    have m := multiply (fixed.mpr (J.fx u)) (partq y) i
    rw [one_mul] at m
    have e' : p (Y.V.smul (I.j.f u) i y) = firstModes s.twist u i (p y) := by
      change f (B.p (Y.V.smul (e.f u) i y)) = _
      rw [← base,B.intertwine,firstModes,hf]
      rfl
    change X.V.smul ((original t).j.f (P.f u)) i (q y) ∈ part t b at m
    change q _ = X.V.smul ((original t).j.f (P.f u)) i (q y)
    rw [← T.left _ m,T.action (P.f u) i _ (partq y),recover,← neutral,← F.map_smul',
      ← T.fields u i _ (into y),← e']
    rfl
  have live : ∃ y ∈ part (z^k) b, q y ≠ 0 := by
    obtain ⟨x,hx,ne⟩ := T.live
    obtain ⟨u,hu,eq⟩ := ran.ge hx
    obtain ⟨y,hy,ey⟩ := B.onto u hu
    have py : p y = x := (congrArg f ey).trans eq
    refine ⟨y,mem.mpr (by rw [power hy,hk]),fun zero => ne (F.toLinearEquiv.injective ?_)⟩
    rw [← py,← recover,zero,map_zero,map_zero]
  obtain ⟨j,bij,jb,jz⟩ := I.compare_over J q act (fun y _ => partq y) live
    hy.2.1 hx.2.1 hn per pt pb
  refine ⟨j,k,bij,hk.symm ▸ pb,?_,jz⟩
  intro u
  exact (jb (Q.f u)).trans (congrArg Subtype.val (rr u))

theorem mirror_crossing {g h : Aut X.V} (hx : Good X) (hy : Good Y)
    (hn : 1 < n) (odd : Odd n) (comm : Commute g h) (pg : g^n = 1) (ph : h^2 = 1)
    {e : ExtendsFixed (g*h) Y.V} (cy : Cyclic (2*n) e)
    (mirror : OrdinaryMirror (X := X) (g*h) (2*n)) :
    Crossing (X := X) g h (g*h) n 2 := by
  obtain ⟨m,ot,z,a,pa,oz,fix,sec⟩ := cy
  obtain ⟨s,A,ad,mo,W,r,D,b,pb,⟨T⟩⟩ := mirror
  let P := D.symmetry
  have bij : Function.Bijective P.f := ⟨P.inj,D.onto⟩
  let Q := P.inverse bij
  have l : Function.LeftInverse Q.f P.f := (LinearEquiv.ofBijective P.f bij).symm_apply_apply
  have rr : Function.RightInverse Q.f P.f := (LinearEquiv.ofBijective P.f bij).apply_symm_apply
  have pt : (g*h)^(2*n) = 1 := by rw [← ot,pow_orderOf_eq_one]
  have f (x) : r.flip (r.flip⁻¹ x) = x := by rw [← Aut.mul_apply,mul_inv_cancel,Aut.one_apply]
  apply exchange_crossing hn odd comm pg ph sec rr l
  · exact exchange_by hx hy m pt pa oz fix (sec 1 (by decide) m) pb T l rr
      r.flip (fun u => (D.intertwine u).symm) (fun _ => (r.peak_flip 1 _ _).mpr)
  · apply exchange_by hx hy m pt pa oz fix (sec 1 (by decide) m) pb T rr l r.flip⁻¹
    · intro u
      apply r.flip.toLinearEquiv.injective
      rw [f,← D.intertwine]
      exact congrArg D.put (rr u).symm
    · intro x h
      apply (r.peak_flip (-1) _ _).mp
      rwa [f,neg_neg]
#print axioms exchange_by
#print axioms mirror_crossing
end MonsterRoute.Canonical
