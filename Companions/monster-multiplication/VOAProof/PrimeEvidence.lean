import PrimeSeen

/-! A nonzero map from a conformal extension into a power sample
exhibits an ordinary summand whose first coordinate is that power.
No decomposition into prescribed phases is required. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Products Fractional Module
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
open VOA.LogTensor Products.Clifford PowerSectors.Desc
variable {n i : ℕ} [NeZero n] {U X : Obj} {g : Aut X.V} {I : FixedCopy U.V g}
    {L : Label n → LWModule U.V}

theorem SourceCover.detect_image (A : SourceCover I L) (hx : Good X) (per : g^n = 1)
    (hn : 1 < n) (b : BeforeExtension U L) (su : StronglyRational U.V)
    (s : Sample (g^i) n) {x} (f : (L x).carrier →ₗ[ℂ] s.carrier)
    (act : Channels.Respects (L x).isMod (restricted I s) f) (v) (nv : f v ≠ 0) :
    x.1 = (i:ZMod n) := by
  let j : ZMod n := 1
  let a := oldIndex j
  obtain ⟨u,_,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (L a.val).realized
  have pos := NeZero.pos n
  have pow : (g^i)^n = 1 := by rw [← pow_mul,mul_comm,pow_mul,per,one_pow]
  obtain ⟨m,nz⟩ := faithful_vector s.twist pos pow hx.2.1.simple nv
    (show A.src.put a u ≠ 0 from fun z => nu (A.src.inj a (z.trans (map_zero _).symm)))
  obtain ⟨y,p,read,ne⟩ := b.ordinary.project su (restricted I s) _ nz
  have old : Channels.Respects (L (0,j)).isMod (Products.Clifford.restrict I.j (adjointModule X.V))
      (A.src.put a) := by
    intro z k w
    exact (A.src.act a z k w).trans (by rw [A.base];rfl)
  obtain ⟨J,eq⟩ := project_arrow (horizontal_action I s per) old act read
  have live : J.val ((m:ℂ)/n) u v ≠ 0 := by
    rw [eq,on_grid pos]
    exact ne
  have lab := b.fusion _ _ _ J (fun z => live (by rw [z];rfl))
  subst y
  obtain ⟨d,hd⟩ : (m:ℂ)/n ∈ Set.range
      (fun k : ℤ => (L (0,j)).h + (L x).h - (L ((0,j)+x)).h - k - 1) :=
    Classical.byContradiction fun t => live (Channels.weight_coset J.property _ t u v)
  have ph : A.src.put a u ∈ (g^i).twistedEigenspace n (j.val*i) := by
    rw [← phase_eq,pow_mul]
    exact Products.mem.mpr (Products.power (Products.mem.mpr (A.phase a u)) i)
  have dv : (n:ℤ) ∣ m+(j.val*i:ℕ) := Int.dvd_iff_emod_eq_zero.mpr
    (Classical.byContradiction fun t => nz (by rw [s.twist.support _ _ ph _ t,LinearMap.zero_apply]))
  obtain ⟨l,hl⟩ := dv
  have e := congrArg (fun v : ℤ => (v:ℂ)) hl
  have one : j.val = 1 := by simpa [j] using ZMod.val_natCast_of_lt hn
  rw [one,one_mul] at e
  push_cast at e
  obtain ⟨r,hr⟩ := b.ordinary.residue _ _ (L (0,j)).realized
  obtain ⟨t,ht⟩ := b.ordinary.residue _ _ (L x).realized
  obtain ⟨q,hq⟩ := b.ordinary.residue _ _ (L ((0,j)+x)).realized
  rw [hr,ht,hq] at hd
  simp only [j,Prod.fst_add,Prod.snd_add,zero_mul,zero_add,ZMod.val_zero,Nat.cast_zero,zero_div] at hd
  have nn : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  have z := residue_eq (n:=n) (u:=(x.1*(1+x.2)).val) (v:=(x.1*x.2).val+i)
    (k:=r+t-q-d-1-l) (by
      push_cast
      field_simp at hd ⊢
      linear_combination -hd - e)
  simp at z
  linear_combination z

theorem SourceCover.sees (A : SourceCover I L) (hx : Good X) (per : g^n = 1)
    (hn : 1 < n) (b : BeforeExtension U L) (su : StronglyRational U.V)
    (s : Sample (g^i) n) {Y : Obj} (hy : Good Y) (j : Inclusion U.V Y.V)
    (f : Y.A →ₗ[ℂ] s.carrier)
    (act : Channels.Respects (restrict j (adjointModule Y.V)) (restricted I s) f)
    (live : ∃ x, f x ≠ 0) :
    ∃ x : Label n, x.1 = (i:ZMod n) ∧ Seen U (L x) := by
  obtain ⟨x,h,a,inj,v,nv⟩ := b.ordinary.detect su f act live
  refine ⟨x,A.detect_image hx per hn b su s (f.comp h) ?_ v nv,Y,j,hy,h,inj,a⟩
  intro u k w
  rw [LinearMap.comp_apply,a,act]
  rfl

#print axioms SourceCover.sees
end MonsterRoute.Canonical.Subdivision
