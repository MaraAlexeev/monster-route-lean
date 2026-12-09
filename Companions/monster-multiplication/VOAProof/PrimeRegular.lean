import PrimeExtension
import WeightCoset

/-! For a divisor box, the integral links of an arbitrary simple
extension module can start only on the box itself. Some link therefore
reaches the actual vacuum. This proves regularity and holomorphicity. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra Module Products Products.Clifford ZhuTest
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {n d : ℕ} [NeZero n] {U X : Obj} {L : Label n → LWModule U.V}

def FusionSupport (U : Obj) (L : Label n → LWModule U.V) : Prop :=
  ∀ x y z, ∀ I : ↥(intertwiningSpace (L x).isMod (L y).isMod (L z).isMod),
    I ≠ 0 → z = x+y

private theorem transfer {B M N P Q : LWModule U.V}
    (e : ModuleEquiv U.V M.isMod P.isMod) (f : ModuleEquiv U.V N.isMod Q.isMod)
    (h : IntegralLink B M N) : IntegralLink B P Q := by
  obtain ⟨I,k,u,v,ne⟩ := h
  obtain ⟨J,a⟩ := Channels.restrict_arrow I.property
    (show Channels.Respects B.isMod B.isMod LinearMap.id from fun _ _ _ => rfl)
    (show Channels.Respects P.isMod M.isMod e.symm.toLinearEquiv.toLinearMap from e.symm.intertwine_mode)
    (show Channels.Respects Q.isMod N.isMod f.symm.toLinearEquiv.toLinearMap from f.symm.intertwine_mode)
    f.symm.toLinearEquiv.injective (fun _ _ _ => f.symm.toLinearEquiv.surjective _)
  refine ⟨J,k,u,e.toLinearEquiv v,fun z => ne ?_⟩
  have r := a k u (e.toLinearEquiv v)
  rw [z,map_zero] at r
  change (0:N.carrier) = I.val k u (e.toLinearEquiv.symm (e.toLinearEquiv v)) at r
  rwa [LinearEquiv.symm_apply_apply,eq_comm] at r

theorem integral_pair (ord : Ordinary U L) (fusion : FusionSupport U L)
    {x y z} (h : IntegralLink (L x) (L y) (L z)) : z = x+y ∧ pair x y = 0 := by
  obtain ⟨I,m,u,v,ne⟩ := h
  have eq := fusion x y z I (fun e => ne (by rw [e];rfl))
  obtain ⟨k,hk⟩ : (m:ℂ) ∈ Set.range (fun k : ℤ => (L x).h+(L y).h-(L z).h-k-1) :=
    Classical.byContradiction fun a => ne (Channels.weight_coset I.property m a u v)
  obtain ⟨a,ea⟩ := ord.residue x _ (L x).realized
  obtain ⟨b,eb⟩ := ord.residue y _ (L y).realized
  obtain ⟨c,ec⟩ := ord.residue z _ (L z).realized
  let q (t : Label n) := t.1*t.2
  have r : ((q x).val:ℤ)+(q y).val-(q z).val = (m+k+1-a-b+c)*(n:ℤ) := by
    have nn : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rw [ea,eb,ec] at hk
    field_simp at hk
    unfold q
    exact_mod_cast (show ((x.1*x.2).val:ℂ)+(y.1*y.2).val-(z.1*z.2).val =
      ((m:ℂ)+k+1-a-b+c)*n by linear_combination hk)
  have t := congrArg (fun a : ℤ => (a:ZMod n)) r
  simp [q,eq] at t
  refine ⟨eq,?_⟩
  unfold pair
  linear_combination -t

theorem orbit_of_box (hd : d ∣ n) (ord : Ordinary U L) (fusion : FusionSupport U L)
    (A : Copy U X L (H n d)) (nz : U.V.vacuum ≠ 0) :
    IntegralOrbit (fun i : H n d => L i.val) := by
  intro M ir Y simple links
  obtain ⟨x,⟨e⟩⟩ := ord.full M ir
  have step (i : H n d) : LWModule.Iso U.V (Y i) (L (i.val+x)) ∧ pair i.val x = 0 := by
    obtain ⟨y,⟨f⟩⟩ := ord.full (Y i) (simple i)
    obtain ⟨eq,t⟩ := integral_pair ord fusion (transfer e f (links i))
    exact ⟨eq ▸ (show LWModule.Iso U.V (Y i) (L y) from ⟨f⟩),t⟩
  have hx := (self_dual hd).mp (fun y hy => (step ⟨y,hy⟩).2)
  let i : H n d := ⟨-x,(H n d).neg_mem hx⟩
  have h := (step i).1
  rw [show i.val+x = 0 from neg_add_cancel _] at h
  obtain ⟨f⟩ := h
  obtain ⟨a,act⟩ := A.neutral
  let b := f.toLinearEquiv.trans a
  obtain ⟨v,hv⟩ := b.surjective U.V.vacuum
  refine ⟨i,v,fun z => nz (hv.symm.trans (by rw [z,map_zero])),b.injective ?_⟩
  have t := (congrArg a (f.intertwine_mode U.V.conformalVector 0 v)).trans (act _ _ _)
  change b _ = U.V.smul _ _ (b v) at t
  rw [hv,U.V.smul_vacuum_zero] at t
  exact t.trans (map_zero b).symm

theorem good_box (hd : d ∣ n) (su : StronglyFinite U.V) (ord : Ordinary U L)
    (fusion : FusionSupport U L) (A : Copy U X L (H n d)) (simple : X.V.IsSimple) : Good X := by
  have nz := su.vacuum_ne_zero
  have sx : StronglyFinite X.V := ⟨simple,A.self_dual su simple,A.finite su.c2Cofinite ord.simple⟩
  exact ⟨sx.vacuum_ne_zero,(A.graded simple).regular (A.models simple) sx
    (orbit_of_box hd ord fusion A nz)⟩

#print axioms integral_pair
#print axioms orbit_of_box
#print axioms good_box
end MonsterRoute.Canonical.Subdivision
