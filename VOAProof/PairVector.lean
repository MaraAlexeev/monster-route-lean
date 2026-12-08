import PairFits
import ReturnWeights

/-! Remove the fourth state by nondegeneracy on the correct weight
and charge. This retains the bound independent of the output degree. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}


open VOA.LogTensor VOA.LogSkew VOA.Huang.LiRegular VOA.TwistedReduction
variable {e : ExtendsFixed g W} {pos : 0 < n}
variable (Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g))
    (O : IntertwiningOperator (along e) (fixedSource g) (fixedRow s pos))
    (R : B →ₗ[ℂ] A)
open Fractional.Jet (J Short)

theorem avg_second (iv : F.IsFullyInvariant) (pos : 0 < n)
    {x : A} (ax : x ∈ part g a⁻¹) (v : A) :
    F.form x (avg g n a v) = F.form x v := by
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have e (i : ℕ) : (a^i)⁻¹ * F.form x ((g^i) v) = F.form x v := by
    have t := DoubleCover.invariant iv (g^i) x v
    rwa [power ax,inv_pow,map_smul,LinearMap.smul_apply,smul_eq_mul] at t
  simp only [avg_val,map_sum,map_smul,smul_eq_mul,e,sum_const,card_range,nsmul_eq_mul,
    inv_mul_cancel_left₀ nn]

theorem jet_in (S : Submodule ℂ A) (k t : ℂ) {f : ℕ → A} (hf : Short f)
    (mem : ∀ j, f j ∈ S) : J k t f ∈ S := by
  obtain ⟨d,h⟩ := hf
  rw [Jet.box _ _ _ d h]
  exact S.sum_mem (fun j _ => S.smul_mem _ (mem j))

theorem outgoing_weight {t c : ℤ} {w : B} {u : A}
    (tw : w ∈ W.grading t) (cu : u ∈ V.grading c) (m : ℂ) :
    O.val m w u ∈ s.twist.weight ((t:ℂ)+c-m-1) := by
  have a : w ∈ adjWeight W (t:ℂ) := by rwa [adjWeight_cast]
  have b : u ∈ adjWeight V (c:ℂ) := by rwa [adjWeight_cast]
  exact VOA.Huang.FusionTop.mem_weight O.property (α := t) (β := c) a b m

theorem pair_vector (iv : F.IsFullyInvariant) (rd : F.leftRadical = ⊥)
    (per : g^n = 1) {h : ℂ} (nh : h ≠ 0) (rh : h^n = 1)
    (comm : ∀ m x, R (W.L m x) = V.L m (R x))
    {y w : B} {u : A} {a t c : ℤ}
    (ay : y ∈ W.grading a) (tw : w ∈ W.grading t) (cu : u ∈ V.grading c)
    (bu : u ∈ part g h⁻¹)
    (charge : ∀ q m, Z.val q y (O.val m w u) ∈ part g h⁻¹)
    (neutral : ∀ r, R (W.smul y r w) ∈ part g 1)
    {j : ℕ} (test : ∀ d v, v ∈ V.grading d → v ∈ part g h →
      PairMatch Z O R F j y w u v a t c d)
    (l p K : ℤ) (ok : (K+j)%n = 0) (high : (a+c)*(n:ℤ) ≤ K) :
    J l (-1) (fun i => Z.val ((K:ℂ)/n+l-i) y (O.val (p-(K:ℂ)/n+i) w u)) =
      J ((K:ℂ)/n) 1 (fun i => V.smul (R (W.smul y (l+i) w)) (p-i) u) := by
  let d := a+t+c-2-l-p
  let k := (K:ℂ)/n
  let f := fun i : ℕ => Z.val (k+l-i) y (O.val (p-k+i) w u)
  let q := fun i : ℕ => V.smul (R (W.smul y (l+i) w)) (p-i) u
  obtain ⟨N,top⟩ := O.property.truncation w u (p-k)
  have cf (i : ℕ) (hi : N.toNat ≤ i) : f i = 0 := by
    have t := top i (by omega)
    rw [Int.cast_natCast] at t
    simp only [f,t,map_zero]
  obtain ⟨M,stop⟩ := W.toPreVertexAlgebra.smul_eventually_zero y w
  have cq (i : ℕ) (hi : (M-l).toNat ≤ i) : q i = 0 := by
    simp only [q,stop (l+i) (by omega),map_zero,PreVertexAlgebra.smul_zero_left]
  have df (i) : f i ∈ V.grading d := by
    have x := return_weight Z ay (outgoing_weight O tw cu ((p:ℂ)-k+i)) (k+l-i)
    rwa [show (a:ℂ)+((t:ℂ)+c-(p-k+i)-1)-(k+l-i)-1 = (d:ℂ) by unfold d;push_cast;ring,
      adjWeight_cast] at x
  have dq (i) : q i ∈ V.grading d := by
    have x : R (W.smul y (l+i) w) ∈ V.grading (a+t-(l+i)-1) := by
      rw [Deform.grading_eq_L_zero_eigenspace,End.mem_eigenspace_iff,← comm,
        W.L_zero_grading _ (W.smul_mem_grading ay tw _),map_smul]
    have v := V.smul_mem_grading x cu (p-i)
    rwa [show a+t-(l+(i:ℤ))-1+c-(p-i)-1 = d by unfold d;omega] at v
  have bf := jet_in (part g h⁻¹) l (-1) (f := f) ⟨_,cf⟩ (fun _ => charge _ _)
  have bq := jet_in (part g h⁻¹) k 1 (f := q) ⟨_,cq⟩ (fun i => by
    simpa only [one_mul] using multiply (neutral (l+i)) bu (p-i))
  refine same_grade rd (jet_in _ _ _ ⟨_,cf⟩ df) (jet_in _ _ _ ⟨_,cq⟩ dq) fun v dv => ?_
  rw [← avg_second iv pos bf v,← avg_second iv pos bq v]
  let x := avg g n h v
  change F.form.flip x (J l (-1) f) = F.form.flip x (J k 1 q)
  rw [Jet.map _ _ _ _ _ cf,Jet.map _ _ _ _ _ cq]
  exact test d x (avg_grade dv _ _ _) (avg_mem per nh rh _) l p K ok high (by unfold d;omega)

#print axioms pair_vector
end MonsterRoute.PowerSectors.Desc
end
