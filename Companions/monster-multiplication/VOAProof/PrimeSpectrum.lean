import PrimeApplication

/-! The unsplit prime theorem need not construct an extension at all.
After detecting type zero, apply the split theorem anew, possibly with
unrelated labels. Completeness and the split residue identify the
required module on its vertical axis. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA Products Products.Clifford Fractional VOA.Moonshine AutMonster
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {F X U Y : Obj} {n p : ℕ} {g : Aut X.V}

/-- Just the part of the prime cyclic spectrum used before type zero.
The bottom of each nontrivial twist occurs on a class absent from the source. -/
structure Unsplit (F X : Obj) {g : Aut X.V} (I : FixedCopy F.V g) (p : ℕ) where
  t : ℕ
  lt : t < p
  L : ℕ → ℕ → LWModule F.V
  simple : ∀ i < p, ∀ j < p, (L i j).isMod.IsIrreducible
  complete : ∀ M : LWModule F.V, M.isMod.IsIrreducible →
    ∃ i < p, ∃ k < p, LWModule.Iso F.V M (L i k)
  residue : ∀ i k, i < p → k < p → ∃ b : ℤ,
    ((p:ℂ)^2) * ((L i k).h - b) = ((p*i*k+i^2*t:ℕ):ℂ)
  old : ∀ k < p, Appears (F := F) (Y := X) I.j (L 0 k)
  bottom : ∀ i : ℕ, 0 < i → i < p → ∀ s : Sample (g^i) p,
    ∃ a < p, ∃ j < p, s.w = (L a j).h ∧ ¬ Appears (F := F) (Y := X) I.j (L a j)

theorem Unsplit.ready {I : FixedCopy F.V g} (R : Unsplit F X I p) (pos : Positive F)
    (hp : p.Prime) (ord : orderOf g = p) (t : R.t = 0) : AdmissibleTurn X g p := by
  have high (i : ℕ) (pi : 0 < i) (lt : i < p) (s : Sample (g^i) p) : 0 < s.w.re := by
    obtain ⟨a,ha,j,hj,e,no⟩ := R.bottom i pi lt s
    rw [e]
    by_contra! low
    obtain ⟨f,h⟩ := pos _ (R.simple a ha j hj) low
    exact no ⟨I.j.f.comp f.toLinearMap,I.j.inj.comp f.injective,fun u k y =>
      (congrArg I.j.f (h u k y)).trans (I.j.hom.map_smul _ _ _)⟩
  refine ⟨hp.one_lt,ord,high,?_⟩
  suffices ∀ s : Sample (g^1) p, ∃ k : ℕ, s.w = (k:ℂ)/p by rwa [pow_one] at this
  intro s
  obtain ⟨a,ha,j,hj,e,_⟩ := R.bottom 1 one_pos hp.one_lt s
  obtain ⟨b,h⟩ := R.residue a j ha hj
  rw [t,mul_zero,add_zero,← e] at h
  push_cast at h
  let k : ℤ := p*b + a*j
  have ne : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have eq : (k:ℂ) = (p:ℂ)*s.w := by
    dsimp [k]
    push_cast
    apply mul_left_cancel₀ ne
    linear_combination -h
  have posk := congrArg Complex.re eq
  simp at posk
  have pk : 0 < (k:ℝ) := by rw [posk];exact mul_pos (by exact_mod_cast hp.pos) (high 1 one_pos hp.one_lt s)
  have nk : 0 ≤ k := by exact_mod_cast pk.le
  have c : (k.toNat:ℂ) = k := by rw [← Int.cast_natCast,Int.toNat_of_nonneg nk]
  exact ⟨k.toNat,(eq_div_iff ne).mpr (by rw [c,eq,mul_comm])⟩

def PrimeSpectrum : Prop :=
  ∀ (F X : Obj) (p : ℕ), Positive F → Good X → p.Prime →
    ∀ (g : Aut X.V), orderOf g = p → ∀ I : FixedCopy F.V g, Nonempty (Unsplit F X I p)

def Complete (U : Obj) (L : Label n → LWModule U.V) : Prop :=
  ∀ M : LWModule U.V, M.isMod.IsIrreducible →
    ∃ x, LWModule.Iso U.V M (L x) ∧ ∀ k : ℤ, (L x).isMod.weight k ≠ ⊥ → x.1*x.2 = 0

def WithClasses (D : Data) : Data := fun n _ U L => D n U L ∧ Complete U L

private theorem change_base (j : Inclusion U.V X.V) (I : FixedCopy F.V g)
    (h : ∀ x, g x = x ↔ x ∈ LinearMap.range j.f) :
    ∃ a : Inclusion F.V U.V, Function.Bijective a.f ∧ ∀ x, j.f (a.f x) = I.j.f x := by
  let e := LinearEquiv.ofInjective j.f j.inj
  let f := e.symm.toLinearMap.comp (I.j.f.codRestrict _
    (fun x => (h _).mp (I.fx x)))
  have eq (x) : j.f (f x) = I.j.f x := congrArg Subtype.val
    (e.apply_symm_apply ⟨_,(h _).mp (I.fx x)⟩)
  have inj : Function.Injective f := fun x y t => I.j.inj (by rw [← eq,← eq,t])
  refine ⟨⟨f,inj,⟨j.inj ?_,fun x k y => j.inj ?_⟩,j.inj ?_⟩,⟨inj,?_⟩,eq⟩
  · rw [eq,I.j.hom.map_vacuum,j.hom.map_vacuum]
  · rw [eq,I.j.hom.map_smul,j.hom.map_smul,eq,eq]
  · rw [eq,I.j.conformal,j.conformal]
  · intro x
    obtain ⟨v,hv⟩ := (I.range _).mp ((h _).mpr ⟨x,rfl⟩)
    exact ⟨v,j.inj ((eq v).trans hv)⟩

private def pull (b : Inclusion U.V F.V) (M : LWModule F.V) : LWModule U.V where
  carrier := M.carrier
  isMod := Clifford.restrict b M.isMod
  h := M.h
  isLow := M.isLow
  realized := M.realized

private theorem pull_ir (b : Inclusion U.V F.V) (sur : Function.Surjective b.f)
    (M : LWModule F.V) (ir : M.isMod.IsIrreducible) : (pull (U:=U) (F:=F) b M).isMod.IsIrreducible := by
  refine ⟨ir.1,fun S => ir.2 ⟨S.carrier,?_⟩⟩
  intro u k x hx
  obtain ⟨v,rfl⟩ := sur u
  exact S.act_mem v k hx

variable [NeZero n] {L : Label n → LWModule U.V}

private theorem occurs {S : AddSubgroup (Label n)} (A : Copy U Y L S)
    (a : Inclusion F.V U.V) (b : Inclusion U.V F.V) (inv : ∀ u, b.f (a.f u) = u)
    (M : LWModule F.V) {x : Label n} (hx : x ∈ S)
    (e : LWModule.Iso U.V (pull (U:=U) (F:=F) b M) (L x))
    (k : Inclusion F.V Y.V) (eq : ∀ u, A.j.f (a.f u) = k.f u) :
    Appears (F := F) (Y := Y) k M := by
  obtain ⟨f⟩ := e
  let i : S := ⟨x,hx⟩
  refine ⟨(A.put i).comp f.toLinearEquiv.toLinearMap,
    (A.injective i).comp f.toLinearEquiv.injective,fun u m v => ?_⟩
  have t := f.intertwine_mode (a.f u) m v
  change f.toLinearEquiv (mode (M.isMod.YM (b.f (a.f u))) m v) = _ at t
  rw [inv] at t
  exact (congrArg (A.put i) t).trans ((A.act i (a.f u) m _).trans (by rw [eq];rfl))

theorem Family.fixed_source (A : Family X U L g) (x) :
    g x = x ↔ x ∈ LinearMap.range A.src.j.f := by
  have h := A.powers 1 x
  rw [pow_one,Nat.cast_one] at h
  erw [h,← (A.src.fixed _ (source_sum (n:=n)).1).range]
  change _ ↔ A.src.gr.turn (addBoth _) x = x
  rw [A.src.gr.fixed_iff]
  have eq (i : H n n) : addBoth _ i = i.val.2 := by
    change i.val.1 + i.val.2 = _
    rw [source.mp i.property,zero_add]
  simp only [one_mul,eq]

theorem Family.exhausts [Fact n.Prime] (A : Family X U L g) (complete : Complete U L)
    (I : FixedCopy F.V g) :
    ∃ (w : Aut (A.atD 1 (one_dvd _)).X.V) (K : FixedCopy F.V w), w^n = 1 ∧
      ∀ M : LWModule F.V, M.isMod.IsIrreducible → (∃ k : ℤ, (k:ℂ) = M.h) →
        ¬ Appears (F := F) (Y := X) I.j M →
        Appears (F := F) (Y := (A.atD 1 (one_dvd _)).X) K.j M := by
  obtain ⟨a,bij,eq⟩ := change_base (U:=U) (X:=X) (F:=F) A.src.j I A.fixed_source
  let b := a.inverse bij
  have inv (u) : b.f (a.f u) = u := (LinearEquiv.ofBijective a.f bij).symm_apply_apply _
  let B := (A.atD 1 (one_dvd n)).copy
  let K := Copy.along (B.fixed _ (target_sum (n:=n)).1) a bij.2
  refine ⟨_,K,B.gr.period _,fun M ir int no => ?_⟩
  obtain ⟨x,iso,wt⟩ := complete _ (pull_ir (U:=U) (F:=F) b (a.inverse_bijective bij).2 M ir)
  obtain ⟨k,hk⟩ := int
  have live : (pull (U:=U) (F:=F) b M).isMod.weight k ≠ ⊥ := hk.symm ▸ M.realized
  have z := wt k (iso.some.weight_ne_bot live)
  rcases mul_eq_zero.mp z with l|r
  · exact (no (occurs A.src a b inv M (source.mpr l) iso I.j eq)).elim
  exact occurs B a b inv M (target.mpr r) iso K.j (fun _ => rfl)

variable {D : Data}

theorem prime_theory (spec : PrimeSpectrum) (st : SplitTheory (WithClasses D)) : PrimeTheory := by
  intro F X p pos hx hp g ord I
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨R⟩ := spec F X p pos hx hp g ord I
  refine ⟨⟨R.t,R.lt,R.L,R.complete,R.residue,R.old,fun t => ?_⟩⟩
  have adm := R.ready pos hp ord t
  obtain ⟨L,⟨A⟩,_,rows,_,classes⟩ := st X g p hx adm
  obtain ⟨w,K,per,all⟩ := A.exhausts classes I
  let Z := A.atD 1 (one_dvd p)
  refine ⟨Z.X,Z.good,⟨_,axis_cyclic Z.copy adm rows⟩,w,K,per,fun i hi no =>
    all _ (R.simple i hi 0 hp.pos) ?_ no⟩
  obtain ⟨b,h⟩ := R.residue i 0 hi hp.pos
  rw [t,mul_zero,mul_zero,zero_add,Nat.cast_zero] at h
  have ne : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  exact ⟨b,(sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ne))).symm⟩

#print axioms Unsplit.ready
#print axioms Family.fixed_source
#print axioms Family.exhausts
#print axioms prime_theory
end MonsterRoute.Canonical.Subdivision
