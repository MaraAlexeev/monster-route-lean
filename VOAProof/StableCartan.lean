import FixedTorus

/-! The centralizer of the abelian fixed algebra is a stable Cartan
subalgebra. Induct on the cyclic degree. Iterated brackets first
crossing degree zero land in an earlier, already central, degree. -/
noncomputable section
namespace MonsterRoute.Periodic
open Module LieAlgebra
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  (g : L ≃ₗ⁅ℂ⁆ L) {n : ℕ}
set_option maxHeartbeats 800000

omit [FiniteDimensional ℂ L] [IsKilling ℂ L] in
theorem stable {x : L} (hx : x ∈ fixedCentralizer g) : g x ∈ fixedCentralizer g := by
  intro h e
  exact (show ⁅g x,h⁆ = g ⁅x,h⁆ by rw [g.map_lie,e]).trans
    ((congrArg g (hx h e)).trans (map_zero g))

private def restricted : End ℂ (fixedCentralizer g) where
  toFun x := ⟨g x,stable g x.property⟩
  map_add' _ _ := Subtype.ext (map_add g _ _)
  map_smul' _ _ := Subtype.ext (map_smul g _ _)

private theorem lower (n i j : ℕ) (hi : 0 < i) (hj : j < n) :
    ∃ k r, r < i ∧ j+k*i = n+r := by
  let q := (n-j-1)/i
  have b : q*i ≤ n-j-1 := Nat.div_mul_le_self _ _
  have d : n-j-1 < (q+1)*i := by
    rw [mul_comm]
    exact Nat.lt_mul_div_succ _ hi
  rw [Nat.succ_mul] at d
  refine ⟨q+1,j+(q+1)*i-n,?_,?_⟩ <;> rw [Nat.succ_mul] <;> omega

omit [FiniteDimensional ℂ L] [IsKilling ℂ L] in
private theorem ss_zero {x y : L} (ss : (ad ℂ L x).IsSemisimple)
    (k : ℕ) (e : (ad ℂ L x ^ k) y = 0) : ⁅x,y⁆ = 0 := by
  have h : y ∈ (ad ℂ L x).maxGenEigenspace 0 :=
    (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨k,by simpa using e⟩
  rw [ss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
    Module.End.mem_eigenspace_iff,zero_smul] at h
  exact h

variable (hn : 0 < n) (per : g.toLieHom.toLinearMap^n = 1)
  (abelian : ∀ x y : L, g x = x → g y = y → ⁅x,y⁆ = 0)

omit [IsKilling ℂ L] in
include hn per in
private theorem homogeneous_induction (z : ℂ) (prim : IsPrimitiveRoot z n)
    (P : L → Prop) (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (step : ∀ i < n, ∀ x ∈ fixedCentralizer g, g x = z^i • x → P x)
    (x : L) (cx : x ∈ fixedCentralizer g) : P x := by
  have rp : restricted g ^ n = 1 := by
    have t (k : ℕ) (y : fixedCentralizer g) :
        ((restricted g ^ k) y : L) = (g.toLieHom.toLinearMap ^ k) y.val := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,← ih]
        rfl
    apply LinearMap.ext
    intro y
    exact Subtype.ext ((t n y).trans (by rw [per]; rfl))
  have mem : (⟨x,cx⟩ : fixedCentralizer g) ∈ ⨆ b, (restricted g).eigenspace b := by
    rw [(finite_period_ss _ hn rp).iSup_eigenspace_eq_top]; trivial
  refine Submodule.iSup_induction _ (motive := fun y => P y.val) mem ?_ zero
    (fun u v => add u.val v.val)
  intro b y hy
  by_cases h : y = 0
  · subst y; exact zero
  have eig : (restricted g).HasEigenvector b y := ⟨hy,h⟩
  have e := eig.pow_apply n
  rw [rp,Module.End.one_apply] at e
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i,hi,rfl⟩ := prim.eq_pow_of_pow_eq_one
    (smul_left_injective ℂ h (e.symm.trans (one_smul ℂ y).symm))
  exact step i hi y.val y.property (congrArg Subtype.val eig.apply_eq_smul)

include hn per in
theorem centralizer_comm (x y : L) (cx : x ∈ fixedCentralizer g)
    (cy : y ∈ fixedCentralizer g) : ⁅x,y⁆ = 0 := by
  let z := Complex.exp (2 * ↑Real.pi * Complex.I / ↑n)
  have prim : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n hn.ne'
  have main (i : ℕ) : ∀ u ∈ fixedCentralizer g, g u = z^i • u →
      ∀ v ∈ fixedCentralizer g, ⁅u,v⁆ = 0 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro u cu gu v cv
      by_cases zero : i = 0
      · rw [zero,pow_zero,one_smul] at gu
        rw [← lie_skew u v,cv u gu,neg_zero]
      have ss := centralizer_semisimple g hn per (pow_ne_zero i (Complex.exp_ne_zero _)) gu cu
      refine homogeneous_induction g hn per z prim (fun w => ⁅u,w⁆ = 0)
        (lie_zero _) (fun a b ha hb => by rw [lie_add,ha,hb,zero_add]) ?_ v cv
      intro j hj w cw gw
      let D := ad ℂ L u
      have t (k : ℕ) : (D^k) w ∈ fixedCentralizer g ∧
          g ((D^k) w) = z^(j+k*i) • (D^k) w := by
        induction k with
        | zero => simpa using And.intro cw gw
        | succ k prev =>
          rw [pow_succ',Module.End.mul_apply]
          refine ⟨(fixedCentralizer g).lie_mem cu prev.1,?_⟩
          change g ⁅u,(D^k) w⁆ = _ • ⁅u,(D^k) w⁆
          rw [g.map_lie,gu,prev.2,smul_lie,lie_smul,smul_smul,Nat.succ_mul,← add_assoc,
            pow_add z (j+k*i),mul_comm]
      obtain ⟨k,r,hr,e⟩ := lower n i j (by omega) hj
      obtain ⟨ck,gk⟩ := t k
      rw [e,pow_add,prim.pow_eq_one,one_mul] at gk
      apply ss_zero ss (k+1)
      rw [pow_succ',Module.End.mul_apply,ad_apply,← lie_skew]
      exact neg_eq_zero.mpr (ih r hr _ ck gk u cu)
  exact homogeneous_induction g hn per z prim (fun u => ⁅u,y⁆ = 0)
    (zero_lie _) (fun a b ha hb => by rw [add_lie,ha,hb,zero_add])
    (fun i _ u cu gu => main i u cu gu y cy) x cx

include hn per abelian in
theorem stable_cartan : (fixedCentralizer g).IsCartanSubalgebra := by
  let H := fixedCentralizer g
  have : IsLieAbelian H :=
    ⟨fun x y => Subtype.ext (centralizer_comm g hn per _ _ x.property y.property)⟩
  refine ⟨inferInstance,le_antisymm ?_ ?_⟩
  · intro x hx h e
    have hh : h ∈ H := fun v hv => abelian h v e hv
    have t := (H.mem_normalizer_iff' x).mp hx h hh
    have q : ⁅⁅h,x⁆,h⁆ = 0 := t h e
    have v := ss_zero (fixed_semisimple g hn per abelian e) (y := x) 2 (by
      rw [pow_two,Module.End.mul_apply,ad_apply,ad_apply,← lie_skew h ⁅h,x⁆,q,neg_zero])
    rw [← lie_skew x h,v,neg_zero]
  intro x hx
  exact (H.mem_normalizer_iff x).mpr (fun _ hy => H.lie_mem hx hy)

#print axioms centralizer_comm
#print axioms stable_cartan
end MonsterRoute.Periodic
