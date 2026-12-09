import PrimeHorizontal

/-! Detect the row of every actual twisted bottom, before choosing
any preferred lift labels. For the prime branch it already suffices
that old phases fuse only to old phases when acting on the source. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra Products Fractional
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {X U : Obj} {g : Aut X.V} {n i : ℕ} [NeZero n]
    {I : FixedCopy U.V g} {s : Sample (g^i) n}
    {L : Label n → LWModule U.V}

def SourceClosed (U : Obj) (L : Label n → LWModule U.V) : Prop :=
  ∀ x y : Label n, x.1 = 0 →
    ∀ J : ↥(intertwiningSpace (L (0,1)).isMod (L x).isMod (L y).isMod), J ≠ 0 → y.1 = 0

def GeneratorSupport (U : Obj) (L : Label n → LWModule U.V) : Prop :=
  ∀ x y, ∀ J : ↥(intertwiningSpace (L (0,1)).isMod (L x).isMod (L y).isMod),
    J ≠ 0 → y = (0,1) + x

omit [NeZero n] in
theorem GeneratorSupport.closed (h : GeneratorSupport U L) : SourceClosed U L := by
  intro x y old J nz
  rw [h _ _ J nz]
  simpa using old

omit [NeZero n] in
theorem FusionSupport.generator (h : FusionSupport U L) : GeneratorSupport U L :=
  fun x y J nz => h _ x y J nz

def SourceList.copy (A : SourceList I L) : Copy U X L (H n n) :=
  A.src.old A.phase I A.base A.simple A.dis

theorem SourceCover.old (A : SourceCover I L) (j : ZMod n) :
    Appears (F:=U) (Y:=X) I.j (L (0,j)) :=
  ⟨A.src.put (oldIndex j),A.src.inj _,fun u k v =>
    (A.src.act (oldIndex j) u k v).trans (by rw [A.base];rfl)⟩

theorem SourceList.missing (A : SourceList I L) {x : Label n} (i : x.1 ≠ 0) :
    ¬ Appears (F:=U) (Y:=X) I.j (L x) := by
  rintro ⟨f,inj,act⟩
  obtain ⟨v,_,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (L x).realized
  apply nv
  apply inj
  rw [map_zero,← A.copy.gr.total (f v)]
  apply Finset.sum_eq_zero
  intro j _
  rw [← A.copy.right]
  suffices A.copy.get j (f v) = 0 by rw [this,map_zero]
  by_contra nz
  have base : ∀ u, A.copy.j.f u = I.j.f u := A.base
  have e := A.dis x j.val ((A.copy.get j).comp f) (by
    intro u k y
    simp only [LinearMap.comp_apply,act,← base,A.copy.read]) ⟨v,nz⟩
  exact i ((congrArg Prod.fst e).trans (source.mp j.property))

theorem residue_eq {u v : ℕ} {k : ℤ} (h : (u:ℂ)/n = (v:ℂ)/n+k) :
    (u:ZMod n) = v := by
  have nn : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp at h
  have eq : (u:ℤ) = v+k*n := by
    exact_mod_cast (show (u:ℂ) = v+k*n by linear_combination h)
  have e := congrArg (fun a : ℤ => (a:ZMod n)) eq
  simpa using e

theorem SourceList.nonold (A : SourceList I L) (hx : Good X) (per : g^n = 1)
    (closed : SourceClosed U L) (oldInt : ∀ x : Label n, x.1 = 0 → ∃ k : ℤ, (L x).h = k)
    (pi : 0 < i) (lt : i < n) (s : Sample (g^i) n) :
    ∃ x, s.w = (L x).h ∧ ¬ Appears (F:=U) (Y:=X) I.j (L x) := by
  obtain ⟨P⟩ := ground_lift s hx per
  obtain ⟨x,⟨R⟩,e⟩ := P.bottom I per A.full
  refine ⟨x,e,A.missing fun old => ?_⟩
  obtain ⟨y,_,⟨J,nz⟩,k,h⟩ := P.link hx per A.toSourceCover R 1
  obtain ⟨a,ha⟩ := oldInt (0,1) rfl
  obtain ⟨b,hb⟩ := oldInt x old
  obtain ⟨c,hc⟩ := oldInt y (closed x y old J nz)
  have one : (1 : ZMod n).val = 1 := by
    simpa using ZMod.val_natCast_of_lt (show 1 < n from by omega)
  rw [one,Nat.cast_one,mul_one,ha,hb,hc] at h
  have z : (i:ZMod n) = 0 := by
    have t := residue_eq (n:=n) (u:=i) (v:=0) (k:=c-a-b-k) (by
      push_cast
      linear_combination -h)
    simpa using t
  exact Nat.not_dvd_of_pos_of_lt pi lt ((ZMod.natCast_eq_zero_iff ..).mp z)

/-- No sample or restriction data, even for imprimitive actions,
are required to determine the grade of an arbitrary actual sample. -/
theorem SourceCover.read_row (A : SourceCover I L) (hx : Good X) (per : g^n = 1)
    (fusion : GeneratorSupport U L) (hn : 1 < n)
    (res : ∀ x, ∃ k : ℤ, (L x).h = ((x.1*x.2).val:ℂ)/n + k)
    (s : Sample (g^i) n) (P : GroundLift s) :
    (∃ j, s.w = (L (i,j)).h) ∧
      ∀ j, ∃ b : ℂ, b ≠ 0 ∧ Nonempty (P.Read I b (L (i,j))) := by
  obtain ⟨x,⟨R⟩,bottom⟩ := P.bottom I per A.full
  have first : x.1 = i := by
    obtain ⟨y,_,⟨J,nz⟩,k,h⟩ := P.link hx per A R 1
    have ey := fusion _ _ J nz
    subst y
    obtain ⟨a,ha⟩ := res (0,1)
    obtain ⟨b,hb⟩ := res x
    obtain ⟨c,hc⟩ := res ((0,1)+x)
    have one : (1 : ZMod n).val = 1 := by simpa using ZMod.val_natCast_of_lt hn
    rw [one,Nat.cast_one,mul_one,ha,hb,hc] at h
    simp only [Prod.fst_add,Prod.snd_add,zero_mul,zero_add,ZMod.val_zero,Nat.cast_zero,zero_div] at h
    have t := residue_eq (n:=n) (u:=(x.1*(1+x.2)).val) (v:=(x.1*x.2).val+i)
      (k:=a+b+k-c) (by
        push_cast
        rw [add_div]
        linear_combination h)
    simp at t
    linear_combination t
  have all (m : ℕ) : ∃ b : ℂ, b ≠ 0 ∧
      Nonempty (P.Read I b (L ((i:ZMod n),x.2+m))) := by
    induction m with
    | zero =>
      rw [Nat.cast_zero,add_zero,← first,Prod.mk.eta]
      exact ⟨1,one_ne_zero,⟨R⟩⟩
    | succ m ih =>
      obtain ⟨b,nb,⟨B⟩⟩ := ih
      obtain ⟨y,C,⟨J,nz⟩,_⟩ := P.advance hx per A nb B 1
      have ey : y = ((i:ZMod n),x.2+(m.succ:ZMod n)) := by
        rw [fusion _ _ J nz]
        apply Prod.ext
        · simp
        simp only [Prod.snd_add,Nat.cast_succ]
        abel
      subst y
      exact ⟨_,mul_ne_zero (pow_ne_zero _ ((primitive (NeZero.pos n)).ne_zero (NeZero.ne n))) nb,C⟩
  refine ⟨⟨x.2,by rw [← first,Prod.mk.eta,bottom]⟩,fun j => ?_⟩
  simpa [add_comm] using all (j-x.2).val

theorem SourceCover.locate (A : SourceCover I L) (hx : Good X) (per : g^n = 1)
    (fusion : GeneratorSupport U L) (hn : 1 < n)
    (res : ∀ x, ∃ k : ℤ, (L x).h = ((x.1*x.2).val:ℂ)/n + k)
    (s : Sample (g^i) n) : ∀ j, ∃ f : intoTwist I s (L (i,j)), f ≠ 0 := by
  intro j
  obtain ⟨P⟩ := ground_lift s hx per
  obtain ⟨_,_,⟨B⟩⟩ := (A.read_row hx per fusion hn res s P).2 j
  obtain ⟨v,_,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (L (i,j)).realized
  exact ⟨B.f,fun z => nv (B.inj (by rw [z];rfl))⟩

#print axioms SourceList.nonold
#print axioms SourceCover.read_row
#print axioms SourceCover.locate
end MonsterRoute.Canonical.Subdivision
