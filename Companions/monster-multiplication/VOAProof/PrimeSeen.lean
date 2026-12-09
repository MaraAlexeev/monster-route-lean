import PrimeAtoms

/-! It suffices to see one ordinary summand in any simple conformal
extension. Project the highest nonzero self-product, retaining the
integer mode used to read its skew sign. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Products Fractional Module
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
open Products.Clifford
variable {n : ℕ} [NeZero n] {U X : Obj} {L : Label n → LWModule U.V}

def Seen (U : Obj) (M : LWModule U.V) : Prop :=
  ∃ (Y : Obj) (j : Inclusion U.V Y.V), Good Y ∧ Appears (F:=U) (Y:=Y) j M

def TopPair (U : Obj) (M N : LWModule U.V) : Prop :=
  ∃ (I : IntertwiningOperator M.isMod M.isMod N.isMod) (u : M.carrier) (k : ℤ),
    I.1 k u u ≠ 0 ∧ (∀ l : ℤ, k < l → I.1 l u u = 0) ∧
    ∃ (Y : Obj) (v : Y.A), Y.V.smul v k v ≠ 0 ∧ ∀ l : ℤ, k < l → Y.V.smul v l v = 0

theorem Seen.integral {M : LWModule U.V} (a : Seen U M) : ∃ k : ℤ, M.h = k := by
  obtain ⟨Y,j,_,f,inj,act⟩ := a
  obtain ⟨u,m,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot M.realized
  have e : f u ∈ (adjointModule Y.V).weight M.h := by
    apply eigenvector_mem_weight
    have t := act U.V.conformalVector 1 u
    rw [j.conformal,M.isMod.L0_eq_weight m,map_smul] at t
    exact t.symm
  by_contra no
  have h : ¬∃ k : ℤ, (k:ℂ) = M.h := fun ⟨k,t⟩ => no ⟨k,t.symm⟩
  change f u ∈ adjWeight Y.V M.h at e
  rw [adjWeight_eq_bot Y.V (not_exists.mp h),Submodule.mem_bot] at e
  exact nu (inj (e.trans (map_zero _).symm))

theorem Seen.isotropic (o : Ordinary U L) {x} (a : Seen U (L x)) : x.1*x.2 = 0 := by
  obtain ⟨k,h⟩ := a.integral
  obtain ⟨m,w⟩ := o.residue x _ (L x).realized
  have t := residue_eq (n:=n) (u:=(x.1*x.2).val) (v:=0) (k:=k-m) (by
    push_cast
    rw [zero_div]
    linear_combination h-w)
  simpa using t

theorem Seen.top_pair (b : BeforeExtension U L) (su : StronglyRational U.V)
    {x} (a : Seen U (L x)) : TopPair U (L x) (L (x+x)) := by
  obtain ⟨Y,j,hy,f,inj,act⟩ := a
  obtain ⟨u,_,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (L x).realized
  have nv : f u ≠ 0 := fun z => nu (inj (z.trans (map_zero _).symm))
  obtain ⟨c,t⟩ := Y.V.toPreVertexAlgebra.smul_eventually_zero (f u) (f u)
  obtain ⟨k,nz,top⟩ := Int.exists_greatest_of_bdd
    (P := fun k => Y.V.smul (f u) k (f u) ≠ 0)
    ⟨c+1,fun l h => le_of_not_gt (fun z => h (t l (by omega)))⟩
    (by by_contra! h; exact nv (Classification.COne.LatRec.eq_zero_of_smul_eq_zero hy.2.1.simple h nv))
  have last (l : ℤ) (h : k < l) : Y.V.smul (f u) l (f u) = 0 :=
    Classical.byContradiction fun z => (not_le.mpr h) (top l z)
  let P := restrict j (adjointModule Y.V)
  obtain ⟨y,g,move,ne⟩ := b.ordinary.project su P _ nz
  have push : Channels.Respects (L x).isMod P f := act
  obtain ⟨I,read⟩ := project_arrow (ordinary_action j (adjointModule Y.V)) push push move
  have eq (m : ℤ) : I.1 m u u = g (Y.V.smul (f u) m (f u)) := by
    have q := read m u u
    rw [moduleModes_apply_intCast] at q
    exact q
  have live : I.1 k u u ≠ 0 := (eq k).symm ▸ ne
  have lab := b.fusion _ _ _ I (fun z => live (by rw [z];rfl))
  subst y
  exact ⟨I,u,k,live,fun l h => by rw [eq,last l h,map_zero],Y,f u,nz,last⟩

#print axioms Seen.top_pair
#print axioms Seen.isotropic
end MonsterRoute.Canonical.Subdivision
