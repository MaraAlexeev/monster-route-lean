import PrimeReadRows

/-! Derive pre-type readiness, all required lift data and positivity
from one and the same ordinary row description. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra Products Fractional Module
open scoped Classical
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {X F : Obj} {g : Aut X.V}
    {I : FixedCopy F.V g} {L : Label n → LWModule F.V}

/-- Source spectrum before the type has been detected. -/
def PrimeTables : Prop :=
  ∀ (F X : Obj) (p : ℕ) [NeZero p], Positive F → Good X → p.Prime →
    ∀ (g : Aut X.V), orderOf g = p → ∀ I : FixedCopy F.V g,
      ∃ (L : Label p → LWModule F.V), Nonempty (RowList I L) ∧
        ∃ t < p, ∀ i j : ℕ, i < p → j < p → ∃ b : ℤ,
          ((p:ℂ)^2) * ((L (i,j)).h - b) = ((p*i*j+i^2*t:ℕ):ℂ)

theorem prime_spectrum (tables : PrimeTables) : PrimeSpectrum := by
  intro F X p pos hx hp g ord I
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨L,⟨R⟩,t,lt,h⟩ := tables F X p pos hx hp g ord I
  refine ⟨⟨t,lt,fun i j => L (i,j),fun _ _ _ _ => R.simple _,?_,h,?_,?_⟩⟩
  · intro M ir
    obtain ⟨x,e⟩ := R.full M ir
    exact ⟨x.1.val,x.1.val_lt,x.2.val,x.2.val_lt,by simpa using e⟩
  · intro k _
    rw [Nat.cast_zero]
    let j : H p p := ⟨(0,k),source.mpr rfl⟩
    exact ⟨R.src.put j,R.src.injective j,fun u m v =>
      (R.src.act j u m v).trans (by rw [R.base])⟩
  · intro i pi hi s
    obtain ⟨a,c⟩ := R.rows i pi hi
    have per : (g^i)^p = 1 := by rw [← pow_mul,mul_comm,pow_mul,← ord,pow_orderOf_eq_one,one_pow]
    obtain ⟨j,eq⟩ := c.bottom R.simple (one_twist hx hp.pos per s a)
    refine ⟨i,hi,j.val,j.val_lt,?_,?_⟩
    · simpa using eq
    · rw [ZMod.natCast_zmod_val]
      apply R.missing
      change (i:ZMod p) ≠ 0
      exact fun e => (Nat.not_dvd_of_pos_of_lt pi hi) ((ZMod.natCast_eq_zero_iff ..).mp e)

namespace RowList
variable (R : RowList I L)

theorem into_old {j : H n n} {w v} (m : v ∈ (L j.val).isMod.weight w) :
    R.src.put j v ∈ (adjointModule X.V).weight w := by
  apply eigenvector_mem_weight
  have t := R.src.act j F.V.conformalVector 1 v
  rw [R.src.j.conformal,(L j.val).isMod.L0_weight _ _ m,map_smul] at t
  exact t.symm

include R in
theorem positive_weight (adm : AdmissibleTurn X g n) (x : Label n) (w : ℂ)
    (live : (L x).isMod.weight w ≠ ⊥) (low : w.re ≤ 0) : x = 0 ∧ w = 0 := by
  by_cases old : x.1 = 0
  · let j : H n n := ⟨x,source.mpr old⟩
    obtain ⟨v,m,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
    have h := R.into_old (j:=j) m
    have nz : R.src.put j v ≠ 0 := fun e => nv (R.src.injective j (e.trans (map_zero _).symm))
    obtain ⟨k,hk⟩ := Heat.adj_low X.V w (fun e => nz (e.le h))
    rw [zero_add] at hk
    have z : k = 0 := by
      rw [hk,Complex.natCast_re] at low
      exact_mod_cast le_antisymm low (Nat.cast_nonneg k)
    rw [z,Nat.cast_zero] at hk
    change R.src.put j v ∈ adjWeight X.V w at h
    rw [hk,show adjWeight X.V 0 = X.V.grading 0 by simpa using adjWeight_cast X.V 0,
      X.V.vacuum_grade,Submodule.mem_span_singleton] at h
    obtain ⟨a,e⟩ := h
    have fx : g (R.src.put j v) = R.src.put j v := by rw [← e,map_smul,g.map_vacuum]
    have one := smul_left_injective ℂ nz ((R.phase j v).symm.trans (fx.trans (one_smul ℂ _).symm))
    have d := (primitive (NeZero.pos n)).dvd_of_pow_eq_one _ one
    have zero : x.2 = 0 := by simpa using (ZMod.natCast_eq_zero_iff ..).mpr (show n ∣ x.2.val from d)
    exact ⟨Prod.ext old zero,hk⟩
  · have pi : 0 < x.1.val := Nat.pos_of_ne_zero (fun e => old (by
      rw [← ZMod.natCast_zmod_val x.1,e,Nat.cast_zero]))
    obtain ⟨s,c⟩ := R.rows _ pi x.1.val_lt
    have h := c.lowest R.simple x.2
    rw [ZMod.natCast_zmod_val,Prod.mk.eta] at h
    obtain ⟨k,rfl⟩ := (L x).isLow _ live
    rw [Complex.add_re,Complex.natCast_re] at low
    have a := adm.2.2.1 _ pi x.1.val_lt s
    exfalso
    linarith [Nat.cast_nonneg (α:=ℝ) k]

include R in
theorem ordinary (adm : AdmissibleTurn X g n)
    (res : ∀ x w, (L x).isMod.weight w ≠ ⊥ → ∃ k : ℤ, w = ((x.1*x.2).val:ℂ)/n + k) :
    Ordinary F L := by
  refine ⟨R.simple,R.full,?_,res,fun x h => (R.positive_weight adm x _ (L x).realized h).1⟩
  rintro x y ⟨e⟩
  obtain ⟨v,_,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (L x).realized
  exact R.dis x y e.toLinearEquiv.toLinearMap e.intertwine_mode
    ⟨v,fun h => nv (e.toLinearEquiv.injective (h.trans (map_zero _).symm))⟩
end RowList

#print axioms prime_spectrum
#print axioms RowList.positive_weight
#print axioms RowList.ordinary
end MonsterRoute.Canonical.Subdivision
