import MixedHalf

/-! The only reverse-sector information used is one nonzero neutral
map into the half-period twist. A standard reverse move over the
common fixed algebra supplies it from its middle sector. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine AutMonster Products Fractional
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {X Y Z M : Obj} {g h : Aut X.V} {n : ℕ}
  {e : ExtendsFixed g Y.V} {j : ExtendsFixed (g*h) Z.V}
  {z : Aut Z.V} {a : ℂ}

theorem half_period {v : Aut Z.V} (pn : 0 < n) (ord : orderOf v = 2*n) :
    orderOf (v^n) = 2 := by
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) ?_
  · rw [← pow_mul,mul_comm,← ord,pow_orderOf_eq_one]
  · have h := pow_orderOf_eq_one (v^n)
    rw [← pow_mul] at h
    have d := orderOf_dvd_of_pow_eq_one h
    rw [ord,mul_comm 2 n] at d
    exact Nat.dvd_of_mul_dvd_mul_left pn d

theorem complement_period {v : Aut Z.V} (_hn : 1 < n) (odd : Odd n) (ord : orderOf v = 2*n) :
    orderOf (v^(n+1)) = n ∧ v^n * v^(n+1) = v := by
  obtain ⟨r,hr⟩ := odd
  have per : v^(2*n) = 1 := by rw [← ord,pow_orderOf_eq_one]
  refine ⟨Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) ?_,?_⟩
  · rw [← pow_mul,show (n+1)*n = (2*n)*(r+1) by rw [show n+1 = 2*(r+1) by omega]; ring,
        pow_mul,per,one_pow]
  · have h := pow_orderOf_eq_one (v^(n+1))
    rw [← pow_mul] at h
    have d := orderOf_dvd_of_pow_eq_one h
    rw [ord,add_mul,one_mul] at d
    simpa using Nat.dvd_sub (dvd_trans (dvd_mul_left n 2) d) (dvd_mul_right n (orderOf (v^(n+1))))
  · rw [← pow_add,← add_assoc,← two_mul,pow_succ,per,one_mul]

def ReverseHalf (g h : Aut X.V) (j : ExtendsFixed (g*h) Z.V) (z : Aut Z.V) (n : ℕ) : Prop :=
  ∃ (s : Sample (z^n) 2) (p : X.A →ₗ[ℂ] s.carrier),
    (∀ x, p x ∈ integral s.twist) ∧
    (∀ (u : (orbifold (Subgroup.zpowers (g*h))).carrier) i x,
      p (X.V.smul u.val i x) = s.twist.YM (j.f u) (2*i) (p x)) ∧
    ∃ b : ℂ, IsPrimitiveRoot b 2 ∧ ∃ x, g x = x ∧ h x = b • x ∧ p x ≠ 0

/-- Only this one sector is required from a reverse cyclic construction.
The restriction equation identifies the two copies of the common base. -/
def Returns (j : ExtendsFixed (g*h) Z.V) (z : Aut Z.V) (n : ℕ) : Prop :=
  ∃ (k : ExtendsFixed z X.V) (b : ℂ), IsPrimitiveRoot b (2*n) ∧
    Sector (2*n) n k (g*h) (b^n) ∧
    ∀ (u : (orbifold (Subgroup.zpowers (g*h))).carrier)
      (v : (orbifold (Subgroup.zpowers z)).carrier), j.f u = v.val → k.f v = u.val

theorem Returns.extract (R : Returns (X := X) (Z := Z) (g := g) (h := h) j z n)
    (hn : 1 < n) (odd : Odd n) (comm : Commute g h) (pg : g^n = 1) (ph : h^2 = 1)
    (L : Labelled (X := X) (Z := Z) j (2*n) z a) :
    ReverseHalf (X := X) (Z := Z) g h j z n := by
  obtain ⟨k,b,pr,sec,base⟩ := R
  have per : (z^n)^2 = 1 := by rw [← pow_mul,mul_comm,← L.ord,pow_orderOf_eq_one]
  obtain ⟨s,p,into,act,x,hx,nx⟩ := power_sector (X := Z) (Y := X) (by decide : 0 < 2)
    (by omega : 0 < n) (by omega) per rfl sec
  have hodd : h^n = h := by
    obtain ⟨r,hr⟩ := odd
    rw [hr,pow_succ,pow_mul,ph,one_pow,one_mul]
  have hh : (g*h)^n = h := by rw [comm.mul_pow,pg,hodd,one_mul]
  have hg : (g*h)^(n+1) = g := by rw [pow_succ,hh,← mul_assoc,← comm.eq,mul_assoc,← pow_two,ph,mul_one]
  obtain ⟨pb,lab⟩ := (odd_labels hn odd hg hh b pr).1
  refine ⟨s,p,into,?_,_,pb,x,(lab x hx).1,(lab x hx).2,nx⟩
  intro u i y
  let v : (orbifold (Subgroup.zpowers z)).carrier := ⟨j.f u,fixed_mem _ (L.base.fx u)⟩
  have m := act v i y
  rw [base u v rfl] at m
  norm_num at m
  exact m

/-- Transfer two nonzero passages without assuming an entire cyclic
construction for the mixed turn. The forward map only needs a phase
of order n. The half-twist provides the opposite passage. -/
theorem transfer_halves (hy : Good Y) (hz : Good Z) (hm : Good M)
    (hn : 1 < n) (odd : Odd n) (oz : orderOf z = 2*n)
    {w : Aut Y.V} (ow : orderOf w = n*2)
    (I : FixedCopy (fixedTheory (g*h)) z) (A : SourceTower e h (g*h) w)
    (pa : IsPrimitiveRoot a n) (P : I.PartialMap A.base a)
    (R : ReverseHalf (X := X) (Z := Z) g h I.j z n)
    {k : ExtendsFixed (z^n) M.V} (ck : Cyclic 2 k) :
    ∃ f : Inclusion Y.V M.V, Function.Bijective f.f := by
  have pn := lt_trans zero_lt_one hn
  have pz : z^(2*n) = 1 := by rw [← oz,pow_orderOf_eq_one]
  obtain ⟨o,t⟩ := complement_period (Z := Z) hn odd oz
  obtain ⟨v,ov,⟨B⟩⟩ := source_tower hz hm ck ((Commute.refl z).pow_pow n (n+1)) o hn
    odd.coprime_two_right.symm t.symm
  have inside (u) : I.j.f u ∈ LinearMap.range (forgetFixed z).f :=
    ⟨⟨I.j.f u,fixed_mem _ (I.fx u)⟩,rfl⟩
  let d := (forgetFixed z).factor I.j inside
  have val (u) : (d.f u).val = I.j.f u := (forgetFixed z).factor_apply _ inside u
  let J : FixedCopy (fixedTheory (g*h)) v :=
    ⟨B.base.j.comp d,fun x => by
      rw [B.base.range]
      constructor
      · rintro ⟨r,rfl⟩
        obtain ⟨u,hu⟩ := (I.range r.val).mp (r.property _ (Subgroup.mem_zpowers _))
        have dr : d.f u = r := Subtype.ext ((val u).trans hu)
        exact ⟨u,congrArg B.base.j.f dr⟩
      · rintro ⟨u,rfl⟩
        exact ⟨d.f u,rfl⟩⟩
  obtain ⟨s,p,into,act,b,pb,x,gx,hx',nx⟩ := R
  obtain ⟨q,inj,eq⟩ := insert_sample hz ck s
  obtain ⟨y,hy',ry⟩ := A.old b x gx hx'
  let F := q.comp (p.comp A.read)
  have forward : Nonempty (A.base.PartialMap J b) := by
    refine ⟨⟨F,?_,y,hy',?_⟩⟩
    · intro u i y _
      obtain ⟨r,er,br⟩ := B.inside (d.f u)
      change q (p (A.read _)) = M.V.smul (B.base.j.f (d.f u)) i _
      rw [A.act,act,← val u,er,br]
      simpa only [F,LinearMap.comp_apply,Nat.cast_ofNat] using eq r i _ (into (A.read y))
    · simp only [F,LinearMap.comp_apply,ry]
      exact fun zero => nx (inj _ (into x) zero)
  let E := avg z (2*n) a
  have nz := pa.ne_zero pn.ne'
  have eigen (x) : E x ∈ part z a :=
    avg_mem pz nz (by rw [mul_comm 2 n,pow_mul,pa.pow_eq_one,one_pow]) x
  have backward : Nonempty (J.PartialMap A.base a) := by
    refine ⟨⟨P.f.comp (E.comp B.read),?_,?_⟩⟩
    · intro u i y _
      change P.f (E (B.read (M.V.smul (B.base.j.f (d.f u)) i y))) = _
      rw [B.act,val]
      unfold E
      rw [avg_act _ _ _ (show z (I.j.f u) = I.j.f u from I.fx u)]
      exact P.acts u i _ (eigen _)
    · obtain ⟨u,hu,nu⟩ := P.live
      have held : (z^n) u = u := by rw [power hu,pa.pow_eq_one,one_smul]
      have turn : (z^(n+1)) u = a • u := by rw [pow_succ',Aut.mul_apply,held,mem.mp hu]
      obtain ⟨y,hy,ry⟩ := B.old _ _ held turn
      exact ⟨y,hy,by simpa only [E,LinearMap.comp_apply,ry,avg_self (by omega : 0 < 2*n) nz hu] using nu⟩
  obtain ⟨f,bij,_⟩ := A.base.coprime_compare J odd.coprime_two_right.symm (by decide) pn pb pa
    hy.2.1 hm.2.1 (by rw [mul_comm,← ow,pow_orderOf_eq_one])
    (by rw [← ov,pow_orderOf_eq_one]) forward.some backward.some
  exact ⟨f,bij⟩

theorem reverse_identifies (hx : Good X) (hy : Good Y) (hz : Good Z) (hm : Good M)
    (cy : Cyclic n e) (odd : Odd n) (comm : Commute g h) (oh : orderOf h = 2)
    (L : Labelled (X := X) (Z := Z) j (2*n) z a)
    (R : ReverseHalf (X := X) (Z := Z) g h j z n)
    {k : ExtendsFixed (z^n) M.V} (ck : Cyclic 2 k) :
    ∃ f : Inclusion Y.V M.V, Function.Bijective f.f := by
  obtain ⟨w,ow,⟨A⟩⟩ := source_tower hx hy cy comm oh (by decide) odd.coprime_two_right rfl
  obtain ⟨pa,⟨P⟩⟩ := even_map hx cy odd comm oh L A
  exact transfer_halves hy hz hm cy.1 odd L.ord ow L.base A pa P R ck

#print axioms transfer_halves
#print axioms Returns.extract
#print axioms reverse_identifies
end MonsterRoute.Canonical
