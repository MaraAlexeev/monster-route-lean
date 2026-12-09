import PrimeMirror
import StripComparison
import HolomorphicZhu
import RestrictSimple

/-! Prime-neighbor comparison. One simple integral phase missing from
the old theory detects type zero. It then determines the new theory by
the already proved rigidity of a single primitive phase. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra Products Products.Clifford
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {F X Y Z : Obj} {p : ℕ} {g : Aut X.V} {z : Aut Y.V}
    {I : FixedCopy F.V g} {J : FixedCopy F.V z} {a : ℂ}

/-- Simplicity under the modes of a conformal subalgebra. -/
def SimpleOver (j : Inclusion F.V Y.V) (S : Submodule ℂ Y.A) : Prop :=
  S ≠ ⊥ ∧ (∀ u k x, x ∈ S → Y.V.smul (j.f u) k x ∈ S) ∧
    ∀ x ∈ S, x ≠ 0 → ∀ T : Submodule ℂ Y.A, (∀ u k, Y.V.smul (j.f u) k x ∈ T) → S ≤ T

theorem simple_phase (hy : Good Y) (hp : 0 < p) (per : z^p = 1) (nz : a ≠ 0)
    (live : part z a ≠ ⊥) : SimpleOver (F := F) (Y := Y) J.j (part z a) := by
  refine ⟨live,fun u k x h => ?_,fun x h nx T sub => ?_⟩
  · simpa only [one_mul] using multiply (fixed.mpr (J.fx u)) h k
  · have t := phase_span hy.2.1.simple hp per one_ne_zero nz (one_pow p) h nx T (by
      intro u m k
      obtain ⟨v,rfl⟩ := (J.range _).mp (fixed.mp m)
      exact sub v k)
    rwa [one_mul] at t

def Appears (j : Inclusion F.V Y.V) (M : LWModule F.V) : Prop :=
  ∃ f : M.carrier →ₗ[ℂ] Y.A, Function.Injective f ∧
    ∀ u k v, f (mode (M.isMod.YM u) k v) = Y.V.smul (j.f u) k (f v)

/-- A simple summand has coordinates in its module model. The coordinate
map is only required to respect modes and weights on that summand. -/
structure Reading (j : Inclusion F.V Y.V) (S : Submodule ℂ Y.A) (M : LWModule F.V) where
  f : Y.A →ₗ[ℂ] M.carrier
  act : ∀ u k x, x ∈ S → f (Y.V.smul (j.f u) k x) = mode (M.isMod.YM u) k (f x)
  low : ∃ x ∈ S, x ∈ adjWeight Y.V M.h ∧ f x ≠ 0

namespace Reading
variable {M : LWModule F.V} {S : Submodule ℂ Y.A}
    {j : Inclusion F.V Y.V}

theorem integral (r : Reading (F := F) (Y := Y) j S M) : ∃ k : ℤ, (k:ℂ) = M.h := by
  by_contra h
  obtain ⟨x,_,m,n⟩ := r.low
  rw [adjWeight_eq_bot Y.V (not_exists.mp h),Submodule.mem_bot] at m
  exact n (m.symm ▸ map_zero r.f)

theorem partialMap (r : Reading (F := F) (Y := Y) J.j (part z a) M)
    (h : Appears (F := F) (Y := X) I.j M) : Nonempty (J.PartialMap I a) := by
  obtain ⟨f,inj,act⟩ := h
  obtain ⟨x,m,_,n⟩ := r.low
  refine ⟨⟨f.comp r.f,fun u k y t => ?_,x,m,fun h => n (inj (h.trans (map_zero f).symm))⟩⟩
  simp only [LinearMap.comp_apply,r.act _ _ _ t,act]
end Reading

private def adj (Y : Obj) (hy : Good Y) : LWModule Y.V where
  carrier := Y.A
  isMod := adjointModule Y.V
  h := 0
  isLow := Heat.adj_low Y.V
  realized := by
    intro e
    have m : Y.V.vacuum ∈ adjWeight Y.V 0 := by
      rw [show adjWeight Y.V 0 = Y.V.grading 0 by simpa using adjWeight_cast Y.V 0]
      exact Y.V.vacuum_mem
    exact hy.1 (e.le m)

/-- Restriction of an actual phase gives an ordinary simple with a
realized bottom. A choice of linear retraction extends its coordinates
to the ambient vector space. No compatibility off the phase is used. -/
theorem read_simple (hy : Good Y) (j : Inclusion F.V Y.V) (S : Submodule ℂ Y.A)
    (h : SimpleOver (F := F) (Y := Y) j S) :
    ∃ M : LWModule F.V, M.isMod.IsIrreducible ∧ ∀ N : LWModule F.V, LWModule.Iso F.V M N →
      Nonempty (Reading (F := F) (Y := Y) j S N) := by
  let P := adj Y hy
  have a : Atom (Clifford.restrict j P.isMod).toWeakModule S := by
    refine ⟨h.2.1,h.1,fun T closed sub nz => ?_⟩
    obtain ⟨x,m,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
    exact h.2.2 x (sub m) ne T (fun u k => closed u k x m)
  refine ⟨a.model,a.simple,?_⟩
  rintro N ⟨e⟩
  obtain ⟨r,inv⟩ := S.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  have eq (x : S) : r x.val = x := LinearMap.congr_fun inv x
  refine ⟨⟨e.toLinearEquiv.toLinearMap.comp r,?_,?_⟩⟩
  · intro u k x m
    have l := eq ⟨x,m⟩
    have t := eq ⟨Y.V.smul (j.f u) k x,h.2.1 u k x m⟩
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
    erw [show r x = _ from l,show r (Y.V.smul (j.f u) k x) = _ from t]
    exact e.map_act u k ⟨x,m⟩
  · obtain ⟨y,m,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot N.realized
    let x : S := e.symm.toLinearEquiv y
    refine ⟨x.val,x.property,e.symm.maps_weight m,?_⟩
    change e.toLinearEquiv (r x.val) ≠ 0
    rw [eq]
    exact fun z => ne (e.symm.toLinearEquiv.injective
      ((e.toLinearEquiv.injective (z.trans (map_zero _).symm)).trans (map_zero _).symm))

/-- The local spectral and existence inputs from cyclic theory, with a
possibly nonzero initial type. The last clause constructs only the
ordinary orbifold of X. No proposed second endpoint enters that clause. -/
structure PrimeRows (F X : Obj) {g : Aut X.V} (I : FixedCopy F.V g) (p : ℕ) where
  t : ℕ
  lt : t < p
  L : ℕ → ℕ → LWModule F.V
  complete : ∀ M : LWModule F.V, M.isMod.IsIrreducible →
    ∃ i < p, ∃ k < p, LWModule.Iso F.V M (L i k)
  residue : ∀ i k, i < p → k < p → ∃ b : ℤ,
    ((p:ℂ)^2) * ((L i k).h - b) = ((p*i*k+i^2*t:ℕ):ℂ)
  old : ∀ k < p, Appears (F := F) (Y := X) I.j (L 0 k)
  axis : t = 0 → ∃ Z : Obj, Good Z ∧ (∃ e : ExtendsFixed g Z.V, Cyclic p e) ∧
    ∃ (w : Aut Z.V) (K : FixedCopy F.V w), w^p = 1 ∧
      ∀ i < p, ¬ Appears (F := F) (Y := X) I.j (L i 0) →
        Appears (F := F) (Y := Z) K.j (L i 0)

private theorem same_point {w : Aut Z.V} {K : FixedCopy F.V w}
    (hy : Good Y) (hz : Good Z) (hp : 0 < p)
    (q : z^p = 1) (t : w^p = 1) (pr : IsPrimitiveRoot a p)
    (m : J.PartialMap K a) : point Y = point Z := by
  have c : Cycle z w p := ⟨hp,q,t,hy.2.1.simple,hz.2.1.simple⟩
  obtain ⟨b,S,s⟩ := m.strip J K hy.2.1 hz.2.1 c (pr.ne_zero hp.ne') pr.pow_eq_one
  have u : Anchor z w (J.pairs K) := J.graph_pairs K q hp ▸ (J.neutral K q hp).anchor
  obtain ⟨f,h,_⟩ := s.identify u c pr
  exact same.mpr ⟨f,h⟩

/-- Every primitive phase disjoint from the source forces the target
point of the prime orbifold, without specifying any choices of lifts. -/
theorem neighbor (R : PrimeRows F X I p) (hp : p.Prime)
    (hy : Good Y) (q : z^p = 1) (pr : IsPrimitiveRoot a p)
    (live : part z a ≠ ⊥) (apart : ¬ Nonempty (J.PartialMap I a)) :
    ∃ Z : Obj, Good Z ∧ point Z = point Y ∧ ∃ e : ExtendsFixed g Z.V, Cyclic p e := by
  obtain ⟨M,ir,read⟩ := read_simple (F := F) hy J.j _ (simple_phase (J := J) hy hp.pos q (pr.ne_zero hp.ne_zero) live)
  obtain ⟨i,hi,j,hj,eq⟩ := R.complete M ir
  obtain ⟨r⟩ := read _ eq
  have ni : ¬ p ∣ i := by
    intro d
    obtain rfl := Nat.eq_zero_of_dvd_of_lt d hi
    exact apart (r.partialMap (R.old j hj))
  obtain ⟨b,hb⟩ := R.residue i j hi hj
  obtain ⟨k,hk⟩ := r.integral
  rw [← hk] at hb
  have d : (p^2:ℤ) ∣ ((p*i*j+i^2*R.t:ℕ):ℤ) := ⟨k-b,by exact_mod_cast hb.symm⟩
  have dv : p^2 ∣ p*i*j+i^2*R.t := by exact_mod_cast d
  have t := type_zero hp ni R.lt dv
  rw [t,mul_zero,add_zero,pow_two,mul_assoc p i] at dv
  obtain rfl := other_axis hp ni hj (Nat.dvd_of_mul_dvd_mul_left hp.pos dv)
  obtain ⟨Z,hz,cy,w,K,per,inc⟩ := R.axis t
  obtain ⟨m⟩ := r.partialMap (inc i hi (fun old => apart (r.partialMap old)))
  exact ⟨Z,hz,(same_point hy hz hp.pos q per pr m).symm,cy⟩

#print axioms simple_phase
#print axioms read_simple
#print axioms neighbor
end MonsterRoute.Canonical.Subdivision
