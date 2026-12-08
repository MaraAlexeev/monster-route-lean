import Alcove
import Distinguish

/-! The orbit argument for a cycle of E8 factors. The Lie normal form
('ToralCycle') is an explicit remaining hypothesis. It does not assume
regularity. The proof obtains regularity from commuting currents in the target. -/
namespace MonsterRoute
open VOA VOA.Moonshine Alcove
variable {L : Type} [LieRing L] [LieAlgebra ℂ L]

theorem orbit_fixed (f : Module.End ℂ L) (u : L) (r : ℕ) (h : (f^r) u = u) :
    f (∑ i ∈ Finset.range r, (f^i) u) = ∑ i ∈ Finset.range r, (f^i) u := by
  have t := (Finset.sum_range_succ' (fun i => (f^i) u) r).symm.trans
    (Finset.sum_range_succ (fun i => (f^i) u) r)
  rw [h,pow_zero,Module.End.one_apply] at t
  rw [map_sum]
  simpa only [pow_succ',Module.End.mul_apply] using add_right_cancel t

/-- The functional reads one nonzero bracket coordinate in the first factor.
Terms from other factors and brackets between factors vanish in this coordinate. -/
def Separated (f : Module.End ℂ L) (r : ℕ) (u v : L) :=
  ∃ p : L →ₗ[ℂ] ℂ, p ⁅u,v⁆ ≠ 0 ∧
    ∀ i < r, ∀ j < r, i ≠ 0 ∨ j ≠ 0 → p ⁅(f^i) u,(f^j) v⁆ = 0

theorem orbit_noncomm (f : Module.End ℂ L) {r : ℕ} (pos : 0 < r) {u v : L}
    (sep : Separated f r u v) (hu : (f^r) u = u) (hv : (f^r) v = v)
    (comm : ∀ a b, f a = a → f b = b → ⁅a,b⁆ = 0) : False := by
  obtain ⟨p,ne,off⟩ := sep
  have t := congrArg p (comm _ _ (orbit_fixed f u r hu) (orbit_fixed f v r hv))
  rw [sum_lie] at t
  simp only [lie_sum,map_sum,map_zero] at t
  have mem : 0 ∈ Finset.range r := Finset.mem_range.mpr pos
  rw [Finset.sum_eq_single_of_mem 0 mem (by
    intro i hi ni
    exact Finset.sum_eq_zero (fun j hj => off i (Finset.mem_range.mp hi) j
      (Finset.mem_range.mp hj) (.inl ni)))] at t
  rw [Finset.sum_eq_single_of_mem 0 mem (by
    intro j hj nj
    exact off 0 pos j (Finset.mem_range.mp hj) (.inr nj))] at t
  exact ne (by simpa using t)

variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}

theorem fixed_comm_of_comm {B : Type} [AddCommGroup B] [Module ℂ B]
    {W : VertexOperatorAlgebra B} {g : Aut V} (e : ExtendsFixed g W) (comm : Comm W)
    (u v : V.grading 1) (hu : currentAction g u = u) (hv : currentAction g v = v) :
    ⁅u,v⁆ = 0 := by
  let x : (orbifold (Subgroup.zpowers g)).carrier :=
    ⟨u, fixed_mem g (congrArg Subtype.val hu)⟩
  let y : (orbifold (Subgroup.zpowers g)).carrier :=
    ⟨v, fixed_mem g (congrArg Subtype.val hv)⟩
  have h := comm ⟨e.f x,e.grade 1 (a := x) u.property⟩
    ⟨e.f y,e.grade 1 (a := y) v.property⟩
  have t := congrArg Subtype.val h
  change W.smul (e.f x) 0 (e.f y) = 0 at t
  rw [← e.hom.map_smul,← e.f.map_zero] at t
  have eq := congrArg Subtype.val (e.inj t)
  exact Subtype.ext eq

theorem fixed_comm {g : Aut V} (e : ExtendsFixed g leechVOA)
    (u v : V.grading 1) (hu : currentAction g u = u) (hv : currentAction g v = v) :
    ⁅u,v⁆ = 0 := fixed_comm_of_comm e leech_comm u v hu hv

/-- One cycle of simple factors of length r. On returning to the first
factor the opposite root spaces have eigenvalues given by a torus element
of denominator k. No lower bound on r or k beyond positivity is assumed. -/
def ToralCycle (g : Aut V) :=
  let f := (currentAction g).toLieHom.toLinearMap
  ∃ (r k : ℕ) (w : E) (z : ℂˣ), 0 < r ∧ 0 < k ∧ r*k ∣ orderOf g ∧ orderOf z = k ∧
    ∀ a : E, B a a = 2 → ∃ u v, Separated f r u v ∧
      (f^r) u = ((z ^ (B w a) : ℂˣ) : ℂ) • u ∧
      (f^r) v = ((z ^ (-B w a) : ℂˣ) : ℂ) • v

theorem cycle_labels_of_comm {B' : Type} [AddCommGroup B'] [Module ℂ B']
    {W : VertexOperatorAlgebra B'} {g : Aut V} (e : ExtendsFixed g W) (comm : Comm W) (t : ToralCycle g) :
    ∃ r : ℕ, ∃ a : Route.Labels, 0 < r ∧ r * Route.period a ∣ orderOf g := by
  obtain ⟨r,k,w,z,hr,hk,hd,hz,pairs⟩ := t
  have reg : Regular k w := by
    intro a ha dvd
    obtain ⟨u,v,sep,hu,hv⟩ := pairs a ha
    rw [← hz,orderOf_dvd_iff_zpow_eq_one] at dvd
    rw [dvd,Units.val_one,one_smul] at hu
    rw [zpow_neg,dvd,inv_one,Units.val_one,one_smul] at hv
    exact orbit_noncomm _ hr sep hu hv (fixed_comm_of_comm e comm)
  obtain ⟨l,eq⟩ := labels hk ⟨w,reg⟩
  exact ⟨r,l,hr,by rw [eq]; exact hd⟩

theorem cycle_labels {g : Aut V} (e : ExtendsFixed g leechVOA) (t : ToralCycle g) :
    ∃ r : ℕ, ∃ a : Route.Labels, 0 < r ∧ r * Route.period a ∣ orderOf g :=
  cycle_labels_of_comm e leech_comm t

#print axioms fixed_comm
#print axioms cycle_labels
end MonsterRoute
