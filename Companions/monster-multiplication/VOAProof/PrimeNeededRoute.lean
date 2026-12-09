import PrimeNeed

/-! Subdivision with the precise premises used in the three applications.
Keep the earlier global interfaces available independently. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Products Fractional Module
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

def NeededPrime : Prop :=
  ∀ (F X : Obj) (p : ℕ), Positive F → Good X → p.Prime →
    ∀ (g : Aut X.V), orderOf g = p → ∀ I : FixedCopy F.V g, Needed X g p → Nonempty (PrimeRows F X I p)

def NeededSplit (D : Data) : Prop :=
  ∀ (X : Obj) (t : Aut X.V) (n : ℕ) [NeZero n], Good X → AdmissibleTurn X t n → Needed X t n →
    ∃ L : Label n → LWModule (fixedTheory t),
      Nonempty (Family X (pack (fixedTheory t)) L t) ∧
      (∀ s : Sample t n, ∃ j, (L (1,j)).isMod.weight s.w ≠ ⊥) ∧
      (∀ i : ℕ, 0 < i → i < n → Nonempty (LiftRow X t n i (L (i,0)))) ∧ D n (pack (fixedTheory t)) L

section
variable {n : ℕ} [NeZero n] {U X Y : Obj} {L : Label n → LWModule U.V}
    {S T : AddSubgroup (Label n)}

namespace Common
variable {A : Copy U X L S} {B : Copy U Y L T} (C : Common A B)
  {p : ℕ} [NeZero p]

include C in
theorem prescribed_needed (pt : NeededPrime) (dis : Distinct U L) (hp : p.Prime)
    (hx : Good X) (hy : Good Y) (back : Cut T S p)
    (g : Aut X.V) (ord : orderOf g = p) (fx : ∀ x, g x = x ↔ Supported A T x) :
    ∃ Z : Obj, Good Z ∧ point Z = point Y ∧ ∃ e : ExtendsFixed g Z.V, Cyclic p e := by
  obtain ⟨b,s,k⟩ := back
  let I : FixedCopy C.F.V g := ⟨C.l,fun x => (fx x).trans (C.lrange x).symm⟩
  let J : FixedCopy C.F.V (B.gr.turn b) :=
    ⟨C.r,fun x => (fixed (A := B) b k x).trans (C.rrange x).symm⟩
  obtain ⟨R⟩ := pt C.F X p (C.positive I (p := p) (by rw [← ord,pow_orderOf_eq_one]) hx) hx hp g ord I (by
    by_cases odd : Odd p
    · exact Or.inl odd
    have two : p = 2 := Classical.byContradiction fun h => odd (hp.odd_of_ne_two h)
    refine Or.inr (Or.inr ⟨two,C.F,Y,_,Fractional.root p,I,J,hy,?_,
      apart A B dis hp.one_lt b s k I J C.u C.left C.right⟩)
    have one : (1 : ZMod p).val = 1 := by simpa using ZMod.val_natCast_of_lt hp.one_lt
    have h := B.gr.eigen_iff b 1
    rw [one,pow_one] at h
    obtain ⟨i,hi⟩ := s 1
    obtain ⟨x,hx,nx⟩ := B.gr.live i
    have t : x ∈ part (B.gr.turn b) (Fractional.root p) := (h x).mpr
      ((B.gr.iff_inside b).mp (hi ▸ B.gr.inside b hx))
    exact fun eq => nx (eq.le t))
  exact compare_cut A B dis hp hy b s k I J C.u C.left C.right R

include C in
theorem step_needed (pt : NeededPrime) (dis : Distinct U L) (hp : p.Prime)
    (hx : Good X) (hy : Good Y) (go : Cut S T p) (back : Cut T S p) :
    Edge (point X) p (point Y) := by
  obtain ⟨a,s,k⟩ := go
  obtain ⟨Z,hz,eq,cy⟩ := C.prescribed_needed pt dis hp hx hy back (A.gr.turn a)
    (A.gr.order a hp.one_lt s) (fixed (A := A) a k)
  exact ⟨X,Z,hx,hz,rfl,eq,_,cy⟩

end Common

namespace Family
variable {t : Aut X.V} (D : Family X U L t)

include D in
theorem chain_needed (pt : NeededPrime) (hx : Good X) (hy : Good Y)
    (target : ∃ j : ExtendsFixed t (D.atD 1 (one_dvd _)).X.V, Cyclic n j)
    {e : ExtendsFixed t Y.V} (cy : Cyclic n e) :
    Chain (point X) n (point Y) := by
  let E := fun d => if hd : d ∣ n then point (D.atD d hd).X else point X
  have one : E 1 = point Y := by
    obtain ⟨f,c⟩ := target
    rw [show E 1 = _ from dite_eq_left (one_dvd n)]
    exact one_turn hx (D.atD 1 _).good hy c cy
  have old : E n = point X := by
    rw [show E n = _ from dite_eq_left (dvd_refl n)]
    exact D.source_point hx cy.1
  rw [← one,← old]
  apply divisors (NeZero.pos n) E (one.symm ▸ (show Member (point Y) from ⟨Y,hy,rfl⟩))
  intro d e p hd eq hp
  let : NeZero p := ⟨hp.ne_zero⟩
  have he : e ∣ n := (show e ∣ d from ⟨p,eq.symm⟩).trans hd
  obtain ⟨C⟩ := D.common d e p hd he eq hp
  obtain ⟨a,b⟩ := cuts hd eq
  rw [show E d = _ from dite_eq_left hd,show E e = _ from dite_eq_left he]
  exact ⟨C.step_needed pt D.dis hp (D.atD d hd).good (D.atD e he).good a b,
    C.rev.step_needed pt D.dis hp (D.atD e he).good (D.atD d hd).good b a⟩

end Family
end

section
variable {X U Y : Obj} {n : ℕ}
variable {D : Data} {t : Aut X.V}

theorem refines_needed (pt : NeededPrime) (st : NeededSplit D) : Refines24 := by
  rintro x y n _ ⟨X,Y,hx,hy,rfl,rfl,t,e,cy⟩
  let : NeZero n := ⟨by have := cy.1;omega⟩
  have adm := admissible hx cy
  obtain ⟨L,⟨A⟩,_,rows,_⟩ := st X t n hx adm (Needed.edge hy cy)
  exact A.chain_needed pt hx hy ⟨_,axis_cyclic (A.atD 1 (one_dvd n)).copy adm rows⟩ cy

private theorem quiet_base_needed {U X : Obj} (i : Inclusion U.V X.V) (q : X.quiet) : U.quiet := by
  apply bot_unique
  intro x hx
  have m := i.grade 1 hx
  rw [show X.V.grading 1 = ⊥ from q,Submodule.mem_bot,← map_zero i.f] at m
  exact i.inj m

theorem mirrored_needed (st : NeededSplit D) (mirror : Reflection D) [NeZero n]
    (hx : Good X) (adm : AdmissibleTurn X t n) (need : Needed X t n) (q : (pack (fixedTheory t)).quiet)
    (wt : ∀ s : Sample t n, s.w = 1-1/(n:ℂ)) :
    ∃ (L : Label n → LWModule (fixedTheory t)) (A : Family X (pack (fixedTheory t)) L t),
      Mirror (pack (fixedTheory t)) L ∧
      Cyclic n (g := t) (A.atD 1 (one_dvd n)).copy.j := by
  obtain ⟨L,⟨A⟩,read,rows,data⟩ := st X t n hx adm need
  have live : Nonempty (Sample t n) := by
    rw [← pow_one t]
    exact ⟨(rows 1 zero_lt_one adm.1).some.s⟩
  obtain ⟨s⟩ := live
  exact ⟨L,A,mirror n _ _ adm.1 data q (wt s ▸ read s),axis_cyclic _ adm rows⟩

/-- The first prime neighbor is the move for any prescribed_needed generator
having the fixed algebra of the corresponding power. -/
theorem first_neighbor_needed [NeZero n] {L : Label n → LWModule U.V}
    (A : Family X U L t) (pt : NeededPrime) (hx : Good X) (hy : Good Y)
    {p d : ℕ} (hp : p.Prime) (hd : d*p = n)
    {g : Aut X.V} {e : ExtendsFixed g Y.V} (cy : Cyclic p e)
    (fx : ∀ x, g x = x ↔ (t^d) x = x) :
    ∀ h : d ∣ n, point (A.atD d h).X = point Y := by
  intro h
  let : NeZero p := ⟨hp.ne_zero⟩
  have k : p ∣ n := ⟨d,by rw [mul_comm,hd]⟩
  have eq : n/p = d := Nat.div_eq_of_eq_mul_left hp.pos hd.symm
  obtain ⟨C⟩ := A.first d p h hd hp
  have f (x) : g x = x ↔ Supported A.src (H n d) x := by
    rw [fx,A.powers]
    have test (i : H n n) : i.val ∈ H n d ↔ (d:ZMod n)*i.val.2 = 0 := by
      have z := source.mp i.property
      have v := first_kernel k (j := i.val.2)
      rw [eq] at v
      simpa only [mem_H,z] using v
    simp only [Supported,test,ne_eq]
  obtain ⟨Z,hz,eq,_,cz⟩ := C.prescribed_needed pt A.dis hp hx (A.atD d h).good
    (cuts (dvd_refl n) hd).2 g cy.2.1 f
  exact eq.symm.trans (one_turn hx hz hy cz cy)

theorem leech_prime_needed (pt : NeededPrime) (st : NeededSplit D) (mirror : Reflection D) :
    LeechPrime := by
  intro p y hp ne edge q
  have odd := hp.odd_of_ne_two ne
  let : NeZero (2*p) := ⟨by have := hp.pos;omega⟩
  obtain ⟨Y,hy,rfl,g,e,cy⟩ := concrete_source (X := pack leechVOA) edge
  change Aut leechVOA at g
  obtain ⟨h,j,comm,oh,_,cj,_,_,⟨w,_,J,_⟩,wt⟩ :=
    Quartic.mixed_ready hy (quiet_iff.mp q) cy hp odd
  have pg : g^p = 1 := by rw [← cy.2.1,pow_orderOf_eq_one]
  have ph : h^2 = 1 := by rw [← oh,pow_orderOf_eq_one]
  have adm := Quartic.mixed_admissible cy (quiet_iff.mp q) odd comm oh
    (fun _ hx => order_two_negates j VnatVOA_grading_one (by rw [← pow_two,ph]) hx)
  have inv : (g*h)^p = h := by
    obtain ⟨k,hk⟩ := odd
    rw [comm.mul_pow,pg,one_mul,hk,pow_succ,pow_mul,ph,one_pow,one_mul]
  have need : Needed (pack leechVOA) (g*h) (2*p) := by
    have ex : ∃ e : ExtendsFixed ((g*h)^p) VnatVOA, Cyclic 2 e := by rw [inv];exact ⟨_,cj⟩
    obtain ⟨e,h⟩ := ex
    exact Or.inr (Or.inl ⟨p,2,pack VnatVOA,e,odd,moon_good,h⟩)
  obtain ⟨L,A,M,_⟩ := mirrored_needed st mirror leech_good adm need
    (quiet_base_needed (U := pack (fixedTheory (g*h))) (X := pack VnatVOA) J.j VnatVOA_grading_one) wt
  have gfix (x) : g x = x ↔ ((g*h)^2) x = x := by
    rw [comm.mul_pow,ph,mul_one]
    refine ⟨fun h => aut_fixed_power h _,fun h => ?_⟩
    obtain ⟨k,hk⟩ := odd
    have u : (g^2)^(k+1) = g := by
      rw [← pow_mul,show 2*(k+1) = p+1 by omega,pow_succ,pg,one_mul]
    simpa only [u] using aut_fixed_power h (k+1)
  have d := dvd_mul_right 2 p
  have left := first_neighbor_needed A pt leech_good hy hp rfl cy gfix d
  have right := first_neighbor_needed A pt leech_good moon_good Nat.prime_two (mul_comm p 2) cj
    (fun _ => by rw [inv]) (dvd_mul_left p 2)
  have mid := A.mirror_points 2 d adm.1 (mixed_sum odd) M
  exact left.symm.trans (mid.trans ((A.same_index _ _ (Nat.mul_div_cancel_left p (by decide : 0 < 2))).trans right))

end

variable {D : Data}

theorem quiet_from_current_needed (st : NeededSplit (WithClasses D)) (mirror : Reflection D)
    (current : Current D) (finite : FixedCofinite) : QuietPrime := by
  intro p y hp edge q
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨Y,hy,rfl,g,e,cy⟩ := concrete_source (X := pack VnatVOA) edge
  have adm := admissible moon_good cy
  obtain ⟨L,⟨A⟩,_,rows,d,_⟩ := st _ _ _ moon_good adm (Needed.edge hy cy)
  let B := A.atD 1 (one_dvd p)
  have last : point B.X = point Y := one_turn moon_good B.good hy (axis_cyclic B.copy adm rows) cy
  have axes (a j : ZMod p) (h : a = 0 ∨ j = 0) : (L (a,j)).isMod.weight 1 = ⊥ := by
    rcases h with h|h
    · exact A.src.no_current VnatVOA_grading_one (source.mpr h)
    · exact B.copy.no_current (quiet_iff.mp (last.symm ▸ q)) (target.mpr h)
  have charge := ((forgetFixed g).charge moon_good.1).symm.trans moon_charge
  have wt := current p (pack (fixedTheory g)) L d (finite _ moon_good g p hp cy.2.1) charge axes
  have base : (pack (fixedTheory g)).quiet := by
    apply bot_unique
    intro x hx
    have t := e.grade 1 hx
    rw [show Y.V.grading 1 = ⊥ from quiet_iff.mp q,Submodule.mem_bot,← map_zero e.f] at t
    exact e.inj t
  have m := mirror p (pack (fixedTheory g)) L hp.one_lt d base ⟨-1,wt⟩
  have old := A.mirror_points p (dvd_refl p) hp.one_lt source_sum m
  exact last.symm.trans ((A.same_index _ _ (Nat.div_self hp.pos).symm).trans
    (old.symm.trans (A.source_point moon_good hp.one_lt)))

theorem prime_of_cover_needed (spec : PrimeCovers) (st : NeededSplit (WithClasses D)) : NeededPrime := by
  intro F X p pos hx hp g ord I need
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨L,t,R⟩ := spec F X p pos hx hp g ord I
  refine ⟨⟨t,R.lt,fun i j => L (i,j),?_,R.residue,?_,fun zero => ?_⟩⟩
  · intro M ir
    obtain ⟨x,e⟩ := R.full M ir
    exact ⟨x.1.val,x.1.val_lt,x.2.val,x.2.val_lt,by simpa using e⟩
  · intro k _
    rw [Nat.cast_zero]
    exact R.old k
  subst t
  have adm := R.ready pos hx hp ord
  obtain ⟨M,⟨B⟩,_,rows,_,classes⟩ := st X g p hx adm need
  obtain ⟨w,K,per,all⟩ := B.exhausts classes I
  let Z := B.atD 1 (one_dvd p)
  refine ⟨Z.X,Z.good,⟨_,axis_cyclic Z.copy adm rows⟩,w,K,per,fun i hi no =>
    all _ (R.simple _) ?_ no⟩
  obtain ⟨b,h⟩ := R.residue.split ((i:ZMod p),(↑(0:ℕ):ZMod p))
  exact ⟨b,by simpa using h.symm⟩


theorem needed_goal {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (prime : CanonicalCovers) (st : NeededSplit (WithClasses D))
    (mirror : Reflection D) (current : Current D) : Goal G := by
  have pt := prime_of_cover_needed (canonical_covers prime) st
  exact goal iso (refines_needed pt st)
    (leech_prime_needed pt st (fun n _ U L h d => mirror n U L h d.1))
    (quiet_from_current_needed st mirror current fixed_cofinite)

#print axioms needed_goal
end MonsterRoute.Canonical.Subdivision
