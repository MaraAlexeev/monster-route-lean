import SimpleOrbit
import SourcePhases
import OriginalRow
import OneTurn
import PositiveInduction
import RowActual
import OrbitPhase
import FractionalDegree
import RowComplete
import SourceDecomposition
import SourceDistinct

/-! Use the very same ordinary comparison before and after positivity.
The power is determined by the character on the source generator. -/
noncomputable section
namespace MonsterRoute.SourcePhases
open VOA VOA.Classification.COne Canonical Products Fractional PowerSectors.Desc
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
variable {X : Obj} {g : Aut X.V} {n : ℕ} [NeZero n] {hx : Good X} {ord : orderOf g = n}

structure Based (F : SimpleOrbit (family hx.2.1.simple ord) X.V) : Prop where
  put : ∀ j x, F.split.put j x ∈ part g (phase j)
  base : ∀ u, F.split.put 0 (F.base u) = (Reflection.original g).j.f u

def Actions (hx : Good X) (ord : orderOf g = n) : Prop :=
  ∀ B : LWModule (fixedTheory g), B.isMod.IsIrreducible →
    ∃ F : SimpleOrbit (family hx.2.1.simple ord) X.V, Based (hx:=hx) (ord:=ord) F ∧ F.row 0 = B

variable {F : SimpleOrbit (family hx.2.1.simple ord) X.V}

theorem aligns (b : Based (hx:=hx) (ord:=ord) F) {k : ℕ} (e : Fractional.root n ^ k = (F.char 1)⁻¹) :
    F.Aligned (g^k) n := by
  intro j u h i ne
  rw [← Fractional.phase_eq,Products.mem] at h
  have z := congrArg (F.split.get i) h
  rw [map_smul] at z
  have m : F.split.get i ((g^k) u) = (phase i)^k • F.split.get i u := by
    nth_rw 1 [← F.split.total u]
    rw [map_sum,map_sum,Finset.sum_eq_single i,power (b.put i _),map_smul,F.split.same]
    · intro r _ no
      rw [power (b.put r _),map_smul,F.split.off i r no.symm,smul_zero]
    · simp
  have y := smul_left_injective ℂ ne (m.symm.trans z)
  have gen : i.val • (1 : ZMod n) = i := by simp [nsmul_eq_mul]
  rw [phase,pow_right_comm,e,inv_pow,← F.character_smul,gen] at y
  rw [show Channels.phase (-(j:ℂ)/n) = (Fractional.root n ^ j)⁻¹ by
    rw [Channels.phase,Fractional.root,← Complex.exp_nat_mul,← Complex.exp_neg];congr 1;ring,← y,inv_inv]

theorem sample_at (b : Based (hx:=hx) (ord:=ord) F) (c : C2Cofinite (fixedTheory g)) {k : ℕ}
    (e : Fractional.root n ^ k = (F.char 1)⁻¹) :
    ∃ s : Sample (g^k) n, Nonempty (F.Spectrum s) := by
  have period (i : ZMod n) : n • i = 0 := by simp [nsmul_eq_mul]
  have p : (g^k)^n = 1 := by rw [pow_right_comm,← ord,pow_orderOf_eq_one,one_pow]
  obtain ⟨s,S,_⟩ := F.covering_sample period c (aligns b e) p
  exact ⟨s,⟨S⟩⟩

theorem some_power (b : Based (hx:=hx) (ord:=ord) F) (c : C2Cofinite (fixedTheory g)) :
    ∃ k < n, ∃ s : Sample (g^k) n, Nonempty (F.Spectrum s) := by
  have t : (F.char 1)⁻¹ ^ n = 1 := by
    rw [inv_pow,← F.character_smul,show n • (1 : ZMod n) = 0 by simp [nsmul_eq_mul],
      F.first,inv_one]
  obtain ⟨k,h,e⟩ := root.eq_pow_of_pow_eq_one t
  exact ⟨k,h,sample_at b c e⟩

theorem inside (b : Based (hx:=hx) (ord:=ord) F) (s : Sample (g^0) n) (S : F.Spectrum s) :
    WeightTransfer.Inside (F.row 0).isMod X.V := by
  have p : (g^0)^n = 1 := by simp
  obtain ⟨f,h⟩ := one_twist hx (NeZero.pos n) p s (ordinaryRow g (NeZero.pos n) hx.2.1.simple)
  refine ⟨(Reflection.original g).j,X.A,_,_,adjointModule X.V,
    f.toLinearMap.comp (S.put 0),f.injective.comp (S.inj 0),?_⟩
  intro u k x
  change f (S.put 0 ((F.row 0).isMod.act u k x)) =
    X.V.smul ((Reflection.original g).j.f u) k (f (S.put 0 x))
  rw [S.act,b.base,h]
  change padded X.V n _ (k*n) _ = _
  rw [padded_at (NeZero.pos n)]
  rfl

theorem nice (a : Actions hx ord) (sr : StronglyRational (fixedTheory g))
    (pos : ∀ i : ℕ, 0 < i → i < n → ∀ s : Sample (g^i) n, 0 < s.w.re) :
    Nice (fixedTheory g) := by
  refine ⟨sr,?_⟩
  intro M _ _ T ir no w live
  obtain ⟨l,h⟩ := OrdVModule.exists_hasConformalWeight_of_irreducible T ir
  let B : LWModule (fixedTheory g) :=
    {carrier := M, isMod := T, h := l, realized := h.1, isLow := h.2}
  obtain ⟨F,b,e⟩ := a B ir
  obtain ⟨k,lt,s,⟨S⟩⟩ := some_power b sr.c2Cofinite
  by_contra! le
  by_cases z : k = 0
  · subst k
    have u := inside b s S
    rw [e] at u
    exact no.false (u.identify sr.simple ir (WeightTransfer.nice_source hx.2.1 hx.2.2) live le).some
  have m : s.twist.weight w ≠ ⊥ := (S.weights w).mpr ⟨0,by rw [e]; exact live⟩
  exact (pos k (Nat.pos_of_ne_zero z) lt s).not_ge ((s.low w m).trans le)

#print axioms sample_at
#print axioms some_power
#print axioms nice
end MonsterRoute.SourcePhases
end

/-! Detect a generator before type zero. The test quantifies over
arbitrary simple targets, including representatives outside the list. -/
noncomputable section
namespace MonsterRoute.Fusion
open VOA Three VOA.Huang.FusionProduct
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {U : VertexOperatorAlgebra A} {V : VertexOperatorAlgebra B}
    {J : Type} [Fintype J] [DecidableEq J] [Zero J] {L : J → LWModule U}
    {n : ℕ} [NeZero n]

def FirstTest (n : ℕ) (H : LWModule U) : Prop :=
  ∃ M : LWModule U, M.isMod.IsIrreducible ∧
    ∀ Y : LWModule U, Y.isMod.IsIrreducible → ∀ I : Channels.Arrow H M Y,
      ∀ p u v, I.val p u v ≠ 0 → Channels.phase p = (Fractional.root n)⁻¹

omit [NeZero n] in
private theorem phase_of_two (pn : 0 < n) (t d : ℕ) (x y : ℂ) (a b : ℤ)
    (u : (n:ℂ)^2 * (x-a) = (t:ℂ)) (v : (n:ℂ)^2 * (y-b) = (n:ℂ)+t) :
    Channels.phase ((d:ℂ)+x-y) = (Fractional.root n)⁻¹ := by
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast pn.ne'
  have eq : Channels.phase (-(1:ℂ)/n) = (Fractional.root n)⁻¹ := by
    rw [Channels.phase,Fractional.root,← Complex.exp_neg]
    congr 1
    ring
  rw [← eq,Channels.phase_eq]
  refine ⟨b-a-d-1,?_⟩
  push_cast
  have diff : (y-b)-(x-a) = (1:ℂ)/n := by
    apply mul_left_cancel₀ (pow_ne_zero 2 nz)
    rw [mul_sub,v,u,add_sub_cancel_right]
    field_simp
  rw [neg_div,← diff]
  ring

theorem first_test {e : Inclusion U V} (big : 1 < n) (a : ArrayData L)
    (sr : StronglyRational U) (pos : Positive L)
    (input : RowHuang U J) (H : ZMod n ↪ J) (zero : H 0 = 0)
    (src : SourceSum e (fun j => L (H j))) (rat : StronglyRational V) (hol : Holomorphic V)
    (support : Horizontal L H) : FirstTest n (L (H 1)) := by
  obtain ⟨f,t,_,line,gen,res,_⟩ := actual_table a sr pos input H zero src rat hol support
  obtain ⟨d,hd⟩ := source_natural src rat.toStronglyFinite.vacuum_ne_zero 1
  change (L (H 1)).h = d at hd
  obtain ⟨b,hb⟩ := res 1 0 big (NeZero.pos n)
  obtain ⟨c,hc⟩ := res 1 1 big big
  simp only [Nat.cast_one,Nat.cast_zero,mul_zero,mul_one,one_pow,one_mul,zero_add,Nat.cast_add] at hb hc
  rw [← line]
  refine ⟨L (f (1,0)),a.simple _,?_⟩
  intro Y ir I p u v live
  obtain ⟨j,hj⟩ := a.full Y ir
  obtain ⟨z,rfl⟩ := f.surjective j
  obtain ⟨iso⟩ := hj
  let K : Channels.Arrow (L (f (0,1))) (L (f (1,0))) (L (f z)) :=
    postcompose I (L (f z)).isMod ⟨iso.toLinearEquiv.toLinearMap,iso.map_act⟩
  have nz : K.val p u v ≠ 0 := fun h => live (iso.toLinearEquiv.injective
    (show iso.toLinearEquiv (I.val p u v) = iso.toLinearEquiv 0 by rw [map_zero]; exact h))
  have ne : K ≠ 0 := fun h => nz (by rw [h]; rfl)
  have eq : z = (1,1) := (gen _ z K ne).trans (by simp)
  subst z
  have coset : Channels.phase p = Channels.phase
      ((L (f (0,1))).h + (L (f (1,0))).h - (L (f (1,1))).h) := by
    apply (Channels.phase_eq ..).mpr
    by_contra no
    exact nz (Channels.weight_coset K.property p no u v)
  rw [coset,line,hd]
  exact phase_of_two (NeZero.pos n) t d _ _ b c hb hc

#print axioms first_test
end MonsterRoute.Fusion
end

/-! After positivity the first twist can be selected by a single
nonzero coefficient. The pre-type calculation suffices at even order. -/
noncomputable section
namespace MonsterRoute.SourcePhases
open VOA VOA.Classification.COne Canonical Fractional Three
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

variable {X : Obj} {g : Aut X.V} {n : ℕ} [NeZero n]

def OnlyNext (hx : Good X) (ord : orderOf g = n) : Prop :=
  let M := family hx.2.1.simple ord
  ∀ j (Y : LWModule (fixedTheory g)), Y.isMod.IsIrreducible →
    ∀ I : Channels.Arrow (M 1) (M j) Y,
      I ≠ 0 → LWModule.Iso (fixedTheory g) Y (M (j+1))

private theorem test {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    (big : 1 < n) (hx : Good X) (hu : Nice U)
    (huang : ∀ (J : Type) [Fintype J] [DecidableEq J] [Zero J], Fusion.RowHuang U J)
    (M : ZMod n → LWModule U) {j : Inclusion U X.V} (s : SourceSum j M)
    (ir : ∀ i, (M i).isMod.IsIrreducible)
    (dis : ∀ i l, LWModule.Iso U (M i) (M l) → i = l)
    (vac : Nonempty (ModuleEquiv U (M 0).isMod (adjointModule U)))
    (ch : ∀ i (Y : LWModule U), Y.isMod.IsIrreducible →
      ∀ I : Channels.Arrow (M 1) (M i) Y, I ≠ 0 → LWModule.Iso U Y (M (i+1))) :
    Fusion.FirstTest n (M 1) := by
  obtain ⟨J,f,d,z,L,r,a,pos,zero,same⟩ := Fusion.complete_row M hu ir dis vac
  subst M
  refine Fusion.first_test big a hu.1 pos (huang J) r zero s hx.2.1 hx.2.2 ?_
  intro i y I nz
  exact a.faithful y _ (ch i _ (a.simple y) I nz)

theorem generator_sample (hx : Good X) (ord : orderOf g = n) (big : 1 < n)
    (hu : Nice (fixedTheory g))
    (huang : ∀ (J : Type) [Fintype J] [DecidableEq J] [Zero J],
      Fusion.RowHuang (fixedTheory g) J)
    (ch : OnlyNext hx ord) (a : Actions hx ord) : Nonempty (Sample g n) := by
  have h := hx.2.1.simple
  obtain ⟨B,ir,t⟩ := test big hx hu huang _ (decomposition h ord) (simple h ord)
    (distinct h ord) (vacuum h ord) ch
  obtain ⟨F,b,rfl⟩ := a B ir
  have period (i : ZMod n) : n • i = 0 := by simp [nsmul_eq_mul]
  obtain ⟨m,u,v,nz⟩ := F.coefficient (NeZero.pos n) period 1 0 1 (add_zero _)
  have eq := t (F.row 1) (F.simple 1) (F.op 1 0 1 (add_zero _)) _ u v nz
  have e : Channels.phase ((m:ℂ)/n) = F.char 1 :=
    Classical.byContradiction fun no => nz (F.op_zero _ _ _ _ _ no u v)
  have line : Fractional.root n ^ 1 = (F.char 1)⁻¹ := by rw [pow_one,← e,eq,inv_inv]
  obtain ⟨s,_⟩ := sample_at b hu.1.c2Cofinite line
  rw [pow_one] at s
  exact ⟨s⟩

#print axioms generator_sample
end MonsterRoute.SourcePhases
end
