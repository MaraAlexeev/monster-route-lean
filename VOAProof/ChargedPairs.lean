import ChargedLead
import RoomConditions
import RoomLaws

/-! Dressing a truncated three-point operator gives honest bilinear
integer modes. Each sum is finite for the indicated inputs. -/
noncomputable section
namespace MonsterRoute.Oscillators
open VOA Module PowerSectors

variable {X Y A M : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]

def Bounded (f : ℤ → A) := ∃ d, ∀ k, d ≤ k → f k = 0

theorem dressed_add (h : ℕ → End ℂ M) (L : A →ₗ[ℂ] M) (k : ℤ)
    {f g : ℤ → A} (hf : Bounded f) (hg : Bounded g) :
    dressed 1 h L (fun j => f j + g j) k = dressed 1 h L f k + dressed 1 h L g k := by
  unfold dressed
  rw [← finsum_add_distrib (finite_dressing 1 (by decide) h L f hf k)
    (finite_dressing 1 (by decide) h L g hg k)]
  simp only [map_add]

theorem dressed_smul (h : ℕ → End ℂ M) (L : A →ₗ[ℂ] M) (k : ℤ)
    (f : ℤ → A) (c : ℂ) :
    dressed 1 h L (fun j => c • f j) k = c • dressed 1 h L f k := by
  unfold dressed
  rw [smul_finsum]
  simp only [map_smul]

theorem dressed_cut (h : ℕ → End ℂ M) (L : A →ₗ[ℂ] M)
    {f : ℤ → A} (hf : Bounded f) : Bounded (dressed 1 h L f) := by
  obtain ⟨d,hd⟩ := hf
  refine ⟨d,fun k hk => finsum_eq_zero_of_forall_eq_zero fun j => ?_⟩
  rw [hd _ (by push_cast;omega),map_zero,map_zero]

def dressModes (h : ℕ → End ℂ M) (L : A →ₗ[ℂ] M)
    (J : ℤ → X →ₗ[ℂ] Y →ₗ[ℂ] A) (cut : ∀ x y, Bounded (fun j => J j x y))
    (k : ℤ) : X →ₗ[ℂ] Y →ₗ[ℂ] M where
  toFun x :=
    { toFun := fun y => dressed 1 h L (fun j => J j x y) k
      map_add' := by
        intro u v
        simp only [map_add]
        exact dressed_add h L k (cut x u) (cut x v)
      map_smul' := by
        intro c y
        simp only [map_smul,RingHom.id_apply]
        exact dressed_smul h L k _ c }
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro y
    change dressed 1 h L (fun j => J j (u+v) y) k =
      dressed 1 h L (fun j => J j u y) k + dressed 1 h L (fun j => J j v y) k
    simp only [map_add,LinearMap.add_apply]
    exact dressed_add h L k (cut u y) (cut v y)
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro y
    change dressed 1 h L (fun j => J j (c • x) y) k = c • dressed 1 h L (fun j => J j x y) k
    simp only [map_smul,LinearMap.smul_apply]
    exact dressed_smul h L k _ c

#print axioms dressModes
#print axioms dressed_cut
end MonsterRoute.Oscillators
end

/-! On opposite column phases the row product lands in the common
fixed algebra. Its placement therefore has no dependence on an
extension of the neutral embedding off that subspace. -/
noncomputable section
namespace MonsterRoute.Oscillators
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Reflection
open PowerSectors PowerSectors.Desc
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {n : ℕ} [NeZero n] {e : ExtendsFixed g W}
    (T : ReturnGrid e n)

open MonsterRoute.Opposite
variable (m : T.MatchedForms) (P : Neutral T) {i : Fin n}
    (I : Identification (T.rows i).X (T.rows (-i)).X)
local notation "J" => oppositeIO _ _ I T.per (sourceForm g m.iv m.rd)

def Neutral.extendMap : A →ₗ[ℂ] Room T := Classical.choose (Neutral.extend T P)

theorem Neutral.on_fixed (u : (orbifold (Subgroup.zpowers g)).carrier) :
    Neutral.extendMap T P u.val = P.map u := Classical.choose_spec (Neutral.extend T P) u

theorem bare_fixed (rot : Rotates I (T.rows i).R (T.rows (-i)).R)
    (j : Fin n) (x : T.cell (-j) i) (y : T.cell j (-i)) (b : ℂ) :
    (J).val b x.val y.val ∈ (orbifold (Subgroup.zpowers g)).carrier := by
  have a := (product_phase I T.per (T.rows i).law.row (T.rows (-i)).law.row
    m.iv m.rd rot (End.mem_eigenspace_iff.mp x.property) (End.mem_eigenspace_iff.mp y.property) b).1
  rw [negative_power (Fractional.primitive T.pos).pow_eq_one j] at a
  exact fixed_mem g (fixed.mp a)

theorem bare_cut (x y) (b : ℂ) :
    Bounded (fun k : ℤ => (J).val (b+k) x y) := by
  obtain ⟨a,ha⟩ := (J).property.truncation x y b
  exact ⟨a+1,fun k hk => ha k (by omega)⟩

def pairedMode (h : ℕ → End ℂ (Room T)) (b : ℂ) (k : ℤ) :=
  dressModes h (Neutral.extendMap T P) (fun l => (J).val (b+l))
    (fun x y => bare_cut T m I x y b) k

theorem paired_cut (h : ℕ → End ℂ (Room T)) (b : ℂ) (x y) :
    Bounded (fun k => pairedMode T m P I h b k x y) :=
  dressed_cut h _ (bare_cut T m I x y b)

theorem paired_eq (rot : Rotates I (T.rows i).R (T.rows (-i)).R)
    (j : Fin n) (x : T.cell (-j) i) (y : T.cell j (-i))
    (L : A →ₗ[ℂ] Room T) (agree : ∀ u : (orbifold (Subgroup.zpowers g)).carrier, L u.val = P.map u)
    (h : ℕ → End ℂ (Room T)) (b : ℂ) (k : ℤ) :
    pairedMode T m P I h b k x.val y.val =
      dressed 1 h L (fun l : ℤ => (J).val (b+l) x.val y.val) k := by
  change dressed 1 h (Neutral.extendMap T P) (fun l : ℤ => (J).val (b+l) x.val y.val) k = _
  apply finsum_congr
  intro l
  apply congrArg (creationSeries h l)
  let u : (orbifold (Subgroup.zpowers g)).carrier :=
    ⟨_,bare_fixed T m I rot j x y (b + ((k+(1:ℕ)*(l:ℤ):ℤ):ℂ))⟩
  exact (Neutral.on_fixed T P u).trans (agree u).symm

#print axioms bare_fixed
#print axioms paired_cut
#print axioms paired_eq
end MonsterRoute.Oscillators
end

/-! Every nonzero pair has a nonzero charged product on the actual
space. Injectivity on the neutral algebra suffices. -/
noncomputable section
namespace MonsterRoute.Oscillators
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Reflection
open PowerSectors PowerSectors.Desc
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {n : ℕ} [NeZero n] {e : ExtendsFixed g W}
    (T : ReturnGrid e n)

open MonsterRoute.Opposite
variable (m : T.MatchedForms) (P : Neutral T) {i : Fin n}
    (I : Identification (T.rows i).X (T.rows (-i)).X)
local notation "J" => oppositeIO _ _ I T.per (sourceForm g m.iv m.rd)

theorem paired_live (hn : 1 < n) (rot : Rotates I (T.rows i).R (T.rows (-i)).R)
    (j : Fin n) {p q : ℤ}
    (left : label n p q i.val (-j).val ∈ glue n)
    (right : label n (-p) (-q) (-i).val j.val ∈ glue n)
    (x : T.cell (-j) i) (y : T.cell j (-i)) (nx : x ≠ 0) (ny : y ≠ 0)
    (h : ℕ → End ℂ (Room T)) :
    ∃ k, Leads (fun l => pairedMode T m P I h (dot n p q (-p) (-q)) l x.val y.val) k := by
  have neg : (i.val : ZMod n) + ((-i).val : ZMod n) = 0 := by
    rw [Fin.val_neg']
    rw [ZMod.natCast_mod, Nat.cast_sub (show i.val ≤ n from i.isLt.le),ZMod.natCast_self]
    ring
  let b := dot n p q (-p) (-q)
  obtain ⟨k,lead⟩ := integer_lead I T.per (sourceForm g m.iv m.rd)
    (show x.val ≠ 0 from fun e => nx (Subtype.ext e))
    (show y.val ≠ 0 from fun e => ny (Subtype.ext e)) b
    (fun _ ne => charged_support hn neg (T.rows i).law.row (T.rows (-i)).law.row left right _
      (End.mem_eigenspace_iff.mp x.property) (End.mem_eigenspace_iff.mp y.property) ne)
  let f := fun l : ℤ => (J).val (b+l) x.val y.val
  change ∃ k, Leads (dressed 1 h (Neutral.extendMap T P) f) k
  refine ⟨k,?_,fun l hl => finsum_eq_zero_of_forall_eq_zero fun a => ?_⟩
  · rw [dressed_lead (by decide) h _ (show Leads f k from lead)]
    let u : (orbifold (Subgroup.zpowers g)).carrier := ⟨f k,bare_fixed T m I rot j x y (b+k)⟩
    intro z
    have eq : u = 0 := P.inj ((Neutral.on_fixed T P u).symm.trans (z.trans (map_zero _).symm))
    exact lead.1 (congrArg Subtype.val eq)
  rw [show f (l+((1:ℕ):ℤ)*(a:ℤ)) = 0 from lead.2 _ (by push_cast;omega),map_zero,map_zero]

#print axioms paired_live
end MonsterRoute.Oscillators
end

/-! Each coefficient of the two-color creation exponential raises
energy by its degree. This exactly cancels the shift in the bare mode. -/
noncomputable section
namespace MonsterRoute.Oscillators
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Reflection
open PowerSectors PowerSectors.Desc
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {n : ℕ} [NeZero n] {e : ExtendsFixed g W}
    (T : ReturnGrid e n)

open MonsterRoute.Opposite
variable (m : T.MatchedForms) (P : Neutral T) {i : Fin n}
    (I : Identification (T.rows i).X (T.rows (-i)).X)
local notation "J" => oppositeIO _ _ I T.per (sourceForm g m.iv m.rd)

def creators (p q : ℤ) (r : ℕ) : End ℂ (Room T) :=
  ((p:ℂ)/(2*n)) • axisMode T false (-(r:ℤ)) +
    ((q:ℂ)/(2*n*factor n)) • axisMode T true (-(r:ℤ))

theorem creators_grade (p q : ℤ) (r : ℕ) {x k} (hx : x ∈ grade T k) :
    creators T p q r x ∈ grade T (k+r) := by
  have a (c) := current_grade T hx c (-(r:ℤ))
  simp only [sub_neg_eq_add] at a
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (a false)) (Submodule.smul_mem _ _ (a true))

theorem series_grade (p q : ℤ) (r : ℕ) {x k} (hx : x ∈ grade T k) :
    creationSeries (creators T p q) r x ∈ grade T (k+r) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero => simpa [creationSeries] using hx
    | succ r =>
      rw [creationSeries,LinearMap.smul_apply,LinearMap.sum_apply]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun l hl => ?_)
      have h := Finset.mem_range.mp hl
      have a := creators_grade T p q (l+1) (ih (r-l) (by omega))
      rw [show k + ((r-l:ℕ):ℤ) + ((l+1:ℕ):ℤ) = k + ((r+1:ℕ):ℤ) by omega] at a
      exact a

theorem dress_grade (p q : ℤ) (L : A →ₗ[ℂ] Room T) (f : ℤ → A) (a : ℤ)
    (hf : ∀ k, L (f k) ∈ grade T (a-k-1)) (l : ℤ) :
    dressed 1 (creators T p q) L f l ∈ grade T (a-l-1) := by
  unfold dressed
  exact VOA.Huang.BottomRecovery.finsum_mem_submodule _ _ fun r => by
    have h := series_grade T p q r (hf (l+((1:ℕ):ℤ)*(r:ℤ)))
    rw [show a-(l+((1:ℕ):ℤ)*(r:ℤ))-1+(r:ℤ) = a-l-1 by push_cast;omega] at h
    exact h

omit [NeZero n] in
theorem fixed_weight (u : (orbifold (Subgroup.zpowers g)).carrier) (k : ℤ)
    (h : u.val ∈ V.grading k) : u ∈ (fixedTheory g).grading k := by
  rw [Deform.grading_eq_L_zero_eigenspace,End.mem_eigenspace_iff]
  exact Subtype.ext (V.L_zero_grading u.val h)

open VOA.LogTensor

theorem paired_grade (hn : 1 < n) (rot : Rotates I (T.rows i).R (T.rows (-i)).R)
    (j : Fin n) (x : T.cell (-j) i) (y : T.cell j (-i)) {a b : ℂ}
    (hx : x.val ∈ (T.rows i).X.twist.weight a) (hy : y.val ∈ (T.rows (-i)).X.twist.weight b)
    (p q : ℤ) (u v : ℤ) (ex : PowerSectors.total n p q a = u)
    (ey : PowerSectors.total n (-p) (-q) b = v) (l : ℤ) :
    pairedMode T m P I (creators T p q) (dot n p q (-p) (-q)) l x.val y.val ∈
      grade T (u+v-l-1) := by
  let d := dot n p q (-p) (-q)
  refine dress_grade T p q (Neutral.extendMap T P) (fun k : ℤ => (J).val (d+k) x.val y.val) (u+v) ?_ l
  intro k
  let z : (orbifold (Subgroup.zpowers g)).carrier := ⟨_,bare_fixed T m I rot j x y (d+k)⟩
  change Neutral.extendMap T P z.val ∈ _
  rw [Neutral.on_fixed,neutral_grade T hn P]
  apply fixed_weight
  have h := VOA.Huang.FusionTop.mem_weight (J).property
    (show x.val ∈ (fixedRow (T.rows i).X T.pos).weight a from hx)
    (show y.val ∈ (fixedRow (T.rows (-i)).X T.pos).weight b from hy) (d+k)
  change z.val ∈ adjWeight V (a+b-(d+k)-1) at h
  have eq : a+b-(d+k)-1 = ((u+v-k-1:ℤ):ℂ) := by
    push_cast
    rw [← ex,← ey]
    simp [d,dot,PowerSectors.total]
    ring
  rwa [eq,adjWeight_cast] at h

#print axioms series_grade
#print axioms paired_grade
end MonsterRoute.Oscillators
end
