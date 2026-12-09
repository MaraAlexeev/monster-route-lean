import PrimeFamily

/-! Independent extensions on the divisor boxes suffice. Restrict each
one to its actual intersection with the adjacent support. Uniqueness of
a simple extension on that smaller support over the base now gives the
two required embeddings. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA Products Fractional
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {n p : ℕ} [NeZero n] {U X Y F : Obj} {L : Label n → LWModule U.V}
    {K S T : AddSubgroup (Label n)}

def UniqueOver (U : Obj) (L : Label n → LWModule U.V) (K : AddSubgroup (Label n)) : Prop :=
  ∀ {F E : Obj} (A : Copy U F L K) (B : Copy U E L K), F.V.IsSimple → E.V.IsSimple →
    ∃ j : Inclusion F.V E.V, Function.Bijective j.f ∧ ∀ u, j.f (A.j.f u) = B.j.f u

theorem Copy.retain (A : Copy U X L S) (le : K ≤ S) (l : Inclusion F.V X.V)
    (ran : ∀ x, x ∈ LinearMap.range l.f ↔ Supported A K x) :
    ∃ B : Copy U F L K, ∀ u, l.f (B.j.f u) = A.j.f u := by
  let σ : K →+ S := AddSubgroup.inclusion le
  have inj : Function.Injective σ := fun _ _ e => Subtype.ext (congrArg (fun i : S => i.val) e)
  have get {i : S} (hi : i.val ∈ K) {x} (h : A.gr.toBlocks.In i x) :
      x ∈ LinearMap.range l.f := (ran _).mpr fun k ne => A.gr.off h k (fun e => ne (e.symm ▸ hi))
  have base (u) : A.j.f u ∈ LinearMap.range l.f :=
    get K.zero_mem ((A.base _).mpr ⟨u,rfl⟩)
  let j := l.factor A.j base
  have eq (u) : l.f (j.f u) = A.j.f u := l.factor_apply A.j base u
  let put (i : K) := (LinearEquiv.ofInjective l.f l.inj).symm.toLinearMap.comp
    ((A.put (σ i)).codRestrict _ fun v => get i.property (A.into (σ i) v))
  have put_eq (i : K) (v) : l.f (put i v) = A.put (σ i) v :=
    congrArg Subtype.val ((LinearEquiv.ofInjective l.f l.inj).apply_symm_apply
      ⟨_,get i.property (A.into (σ i) v)⟩)
  let read (i : K) := (A.get (σ i)).comp l.f
  let proj (i : K) := (put i).comp (read i)
  have pe (i : K) (x) : l.f (proj i x) = A.gr.p (σ i) (l.f x) :=
    (put_eq i _).trans (A.right _ _)
  have iff (i : K) (x) : proj i x = x ↔ A.gr.toBlocks.In (σ i) (l.f x) :=
    ⟨fun e => (pe i x).symm.trans (congrArg l.f e),fun e => l.inj ((pe i x).trans e)⟩
  have total (x) : ∑ i, proj i x = x := by
    apply l.inj
    rw [map_sum]
    simp only [pe]
    apply A.gr.ext
    intro k
    rw [map_sum]
    by_cases h : k.val ∈ K
    · let i : K := ⟨k.val,h⟩
      rw [Finset.sum_eq_single i]
      · exact A.gr.same k _
      · exact fun b _ ne => A.gr.other k (σ b) (fun e => ne (inj (show σ b = σ i from e.symm))) _
      · simp
    · rw [(ran _).mp ⟨x,rfl⟩ k h]
      exact Finset.sum_eq_zero fun b _ => A.gr.other k (σ b) (fun e => h (by rw [e];exact b.property)) _
  let gr : Grading F.V K :=
    { p := proj
      total := total
      same := fun i x => l.inj (by rw [pe,pe,A.gr.same])
      other := fun i b ne x => l.inj (by rw [pe,pe,A.gr.other _ _ (inj.ne ne),map_zero])
      unit := (iff 0 _).mpr (by rw [l.hom.map_vacuum,map_zero];exact A.gr.unit)
      stress := (iff 0 _).mpr (by rw [l.conformal,map_zero];exact A.gr.stress)
      product := by
        intro i b x y hx hy k
        apply (iff _ _).mpr
        rw [map_add,l.hom.map_smul]
        exact A.gr.product ((iff _ _).mp hx) ((iff _ _).mp hy) _
      live := by
        intro i
        obtain ⟨x,h,nx⟩ := A.gr.live (σ i)
        obtain ⟨v,rfl⟩ := get i.property h
        exact ⟨v,(iff _ _).mpr h,fun e => nx (by rw [e,map_zero])⟩ }
  refine ⟨⟨j,gr,?_,put,read,?_,fun _ _ => rfl,?_,?_⟩,eq⟩
  · intro x
    change proj 0 x = x ↔ _
    rw [iff,map_zero,A.base]
    exact ⟨fun ⟨u,e⟩ => ⟨u,l.inj ((eq u).trans e)⟩,
      fun ⟨u,e⟩ => ⟨u,(eq u).symm.trans (congrArg l.f e)⟩⟩
  · intro i v
    exact (congrArg (A.get (σ i)) (put_eq i v)).trans (A.left _ _)
  · intro i u k v
    apply l.inj
    erw [put_eq,l.hom.map_smul,eq,put_eq]
    exact A.act _ _ _ _
  · intro i u k v
    change A.get (σ i) (l.f (F.V.smul (j.f u) k v)) = mode ((L (σ i).val).isMod.YM u) k (A.get (σ i) (l.f v))
    rw [l.hom.map_smul,eq,A.read]


variable [NeZero p]

private theorem from_cut (A : Copy U X L S) (hx : Good X) (cut : Cut S T p)
    (k : K = S ⊓ T) :
    ∃ (F : Obj) (B : Copy U F L K) (l : Inclusion F.V X.V),
      F.V.IsSimple ∧ (∀ u, l.f (B.j.f u) = A.j.f u) ∧
        ∀ x, x ∈ LinearMap.range l.f ↔ Supported A T x := by
  subst K
  obtain ⟨w,_,ker⟩ := cut
  let g := A.gr.turn w
  let F := pack (fixedTheory g)
  let I : FixedCopy F.V g :=
    ⟨forgetFixed g,fun x => ⟨fun h => ⟨⟨x,fixed_mem g h⟩,rfl⟩,by
      rintro ⟨u,rfl⟩
      exact u.property _ (Subgroup.mem_zpowers _)⟩⟩
  have r (x) := (I.range x).symm.trans (Common.fixed (A:=A) w ker x)
  have q (x) : x ∈ LinearMap.range I.j.f ↔ Supported A (S ⊓ T) x := by
    rw [r]
    have h (i : S) : i.val ∈ S ⊓ T ↔ i.val ∈ T :=
      ⟨fun t => t.2,fun t => ⟨i.property,t⟩⟩
    simp only [Supported,h]
  obtain ⟨B,eq⟩ := A.retain inf_le_left I.j q
  exact ⟨F,B,I.j,CyclicFinite.simple_copy I hx.2.1.simple (NeZero.pos p) (A.gr.period w),eq,r⟩

theorem common_of_unique (A : Copy U X L S) (B : Copy U Y L T)
    (pos : Positive U) (hx : Good X) (hy : Good Y) (go : Cut S T p) (back : Cut T S p)
    (uniq : UniqueOver U L (S ⊓ T)) : Nonempty (Common A B) := by
  obtain ⟨F,C,l,s,a,h⟩ := from_cut A hx go (K:=S ⊓ T) rfl
  obtain ⟨E,D,r,t,b,k⟩ := from_cut B hy back (K:=S ⊓ T) (inf_comm S T)
  obtain ⟨j,bij,eq⟩ := uniq C D s t
  refine ⟨⟨F,pos,C.j,l,r.comp j,a,fun u => (congrArg r.f (eq u)).trans (b u),h,fun x => ?_⟩⟩
  rw [← k]
  constructor
  · exact fun ⟨u,e⟩ => ⟨j.f u,e⟩
  · rintro ⟨v,hv⟩
    obtain ⟨u,rfl⟩ := bij.2 v
    exact ⟨u,hv⟩

omit [NeZero p] in
theorem independent {t : Aut X.V} (hx : Good X) (pos : Positive U) (dis : Distinct U L)
    (src : Copy U X L (H n n))
    (powers : ∀ m : ℕ, ∀ x, (t^m) x = x ↔ ∀ i, (m:ZMod n)*i.val.2 ≠ 0 → src.gr.p i x = 0)
    (stage : ∀ d, d ∣ n → Nonempty (Stage U L d))
    (uniq : ∀ d e p, d ∣ n → e*p = d → p.Prime → UniqueOver U L (H n d ⊓ H n e)) :
    Nonempty (Family X U L t) := by
  let atD := fun d h => (stage d h).some
  refine ⟨⟨dis,src,powers,atD,?_,?_⟩⟩
  · intro d e p hd he eq hp
    let : NeZero p := ⟨hp.ne_zero⟩
    exact common_of_unique _ _ pos (atD d hd).good (atD e he).good
      (cuts hd eq).1 (cuts hd eq).2 (uniq d e p hd eq hp)
  · intro e p he eq hp
    let : NeZero p := ⟨hp.ne_zero⟩
    exact common_of_unique _ _ pos hx (atD e he).good
      (cuts (dvd_refl n) eq).1 (cuts (dvd_refl n) eq).2 (uniq n e p (dvd_refl n) eq hp)

#print axioms Copy.retain
#print axioms common_of_unique
#print axioms independent
end MonsterRoute.Canonical.Subdivision
