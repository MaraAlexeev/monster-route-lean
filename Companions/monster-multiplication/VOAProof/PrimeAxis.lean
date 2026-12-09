import PrimeRotation
import PrimeCopies
import PrimeSum
import MixedAdmissible

/-! Build the exact sector witnesses on the vertical axis, including
nonprimitive rows. Only one fixed summand per twist must be identified. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra Products Fractional Module
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {X Y : Obj} {g : Aut X.V} {n i : ℕ}

structure LiftRow (X : Obj) (g : Aut X.V) (n i : ℕ) (M : LWModule (fixedTheory g)) where
  s : Sample (g^i) n
  r : End ℂ s.carrier
  period : r^n = 1
  lift : ∀ u k x, r (s.twist.YM u k x) = s.twist.YM (g u) k (r x)
  put : M.carrier →ₗ[ℂ] s.carrier
  inj : Function.Injective put
  act : ∀ u k x, put (mode (M.isMod.YM u) k x) =
    s.twist.YM u.val ((n:ℤ)*k) (put x)
  fixed : ∀ x, x ∈ LinearMap.range put ↔ r x = x

private theorem power_apply {A : Type} [AddCommGroup A] [Module ℂ A]
    {r : End ℂ A} {x : A} {z : ℂ} (h : r x = z • x) (m : ℕ) :
    (r^m) x = z^m • x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ',End.mul_apply,ih,map_smul,h,smul_smul,pow_succ]

private theorem spectrum (s : Sample (g^i) n) (hn : 0 < n) (pos : 0 < s.w.re)
    (r : End ℂ s.carrier) (per : r^n = 1)
    (rotates : ∀ w x, x ∈ s.twist.weight w → (r^i) x = rot w • x) :
    ∃ a : ℕ, 0 < a ∧ s.twist.weight ((a:ℂ)/n) ≠ ⊥ ∧
      ∀ w, s.twist.weight w ≠ ⊥ → ∃ d : ℕ, w = (a:ℂ)/n + (d:ℂ)/n := by
  have grid (w) (h : s.twist.weight w ≠ ⊥) : ∃ k : ℤ, w = (k:ℂ)/n := by
    obtain ⟨x,m,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    have a := power_apply (rotates w x m) n
    rw [pow_right_comm,per,one_pow,End.one_apply] at a
    exact rot_grid hn (smul_left_injective ℂ nx (a.symm.trans (one_smul ℂ x).symm))
  have real (k : ℤ) : ((k:ℂ)/n).re = (k:ℝ)/n := by
    rw [show (k:ℂ)/n = ((k:ℝ)/n : ℝ) by push_cast;rfl,Complex.ofReal_re]
  have live : s.twist.weight s.w ≠ ⊥ := fun e => s.ne (e.le s.mem)
  obtain ⟨k,hk⟩ := grid _ live
  rw [hk,real] at pos
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  have pk : 0 < k := by exact_mod_cast (div_pos_iff_of_pos_right nn).mp pos
  have eq : (k.toNat:ℂ) = k := by rw [← Int.cast_natCast,Int.toNat_of_nonneg pk.le]
  refine ⟨k.toNat,by omega,by rwa [eq,← hk],fun w h => ?_⟩
  obtain ⟨l,hl⟩ := grid w h
  have low := s.low w h
  rw [hk,hl,real,real,div_le_div_iff_of_pos_right nn] at low
  have le : k ≤ l := by exact_mod_cast low
  have sub : ((l-k).toNat:ℂ) = (l:ℂ)-k := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr le),Int.cast_sub]
  exact ⟨(l-k).toNat,by rw [eq,sub,← add_div,add_sub_cancel,hl]⟩

private theorem selected (s : Sample (g^i) n) (hn : 1 < n)
    (r : End ℂ s.carrier) (per : r^n = 1)
    (lift : ∀ u k x, r (s.twist.YM u k x) = s.twist.YM (g u) k (r x))
    (rotates : ∀ w x, x ∈ s.twist.weight w → (r^i) x = rot w • x)
    (S : Submodule ℂ s.carrier) (fix : ∀ x, x ∈ S ↔ r x = x)
    (into : S ≤ integral s.twist) : Selected g s.twist S := by
  refine ⟨fun cop => le_antisymm into (iSup_le fun k x hx => ?_),fun _ =>
    ⟨r,per,lift,rotates,fix⟩⟩
  obtain ⟨b,hb⟩ := undo_unit hn cop per
  have e := power_apply (rotates _ x hx) b
  rw [rot_int,one_pow,one_smul,hb] at e
  exact (fix _).mpr e

variable [NeZero n] {L : Label n → LWModule (fixedTheory g)}
    (B : Copy (pack (fixedTheory g)) Y L (H n 1))

def axisLabel (n i : ℕ) : H n 1 := ⟨(i,0),target.mpr rfl⟩

theorem target_sum : FaithfulSum (H n 1) := by
  have h := swapped_sum (dvd_refl n) (source_sum (n := n))
  rwa [Nat.div_self (NeZero.pos n)] at h

theorem axis_sector (adm : AdmissibleTurn X g n) (hi : 0 < i) (lt : i < n)
    (R : LiftRow X g n i (L (i,0))) :
    Sector n i (g := g) B.j (B.gr.turn (addBoth _)) (Fractional.root n ^ i) := by
  let a := axisLabel n i
  let w := addBoth (H n 1)
  let f := R.put.comp (B.get a)
  have e : (w a).val = i := by
    change ((i:ZMod n)+0).val = i
    rw [add_zero,ZMod.val_natCast,Nat.mod_eq_of_lt lt]
  have per : g^n = 1 := by rw [← adm.2.1,pow_orderOf_eq_one]
  have pn := NeZero.pos n
  have act (u k y) : f (Y.V.smul (B.j.f u) k y) = R.s.twist.YM u.val ((n:ℤ)*k) (f y) := by
    erw [LinearMap.comp_apply,B.read]
    exact R.act u k _
  have grade (d : ℤ) (y) (h : y ∈ Y.V.grading d) : f y ∈ R.s.twist.weight d := by
    rw [weight_iff]
    have t := act (fixedTheory g).conformalVector 1 y
    erw [B.j.conformal,Int.mul_one,show Y.V.smul Y.V.conformalVector 1 y = (d:ℂ) • y from
      Y.V.L_zero_grading y h,map_smul] at t
    exact t.symm
  have into : LinearMap.range f ≤ integral R.s.twist := by
    rintro _ ⟨y,rfl⟩
    exact DoubleCover.by_grade Y.V (fun x => f x ∈ integral R.s.twist)
      (fun d x h => le_iSup (fun k : ℤ => R.s.twist.weight (k:ℂ)) d (grade d x h))
      (fun _ _ h k => by rw [map_add];exact Submodule.add_mem _ h k) y
  have fix (x) : x ∈ LinearMap.range f ↔ R.r x = x := by
    rw [← R.fixed]
    exact ⟨fun ⟨y,h⟩ => ⟨B.get a y,h⟩,fun ⟨y,h⟩ =>
      ⟨B.put a y,by erw [LinearMap.comp_apply,B.left];exact h⟩⟩
  have phase (y) : B.gr.turn w y = Fractional.root n ^ i • y ↔ B.gr.toBlocks.In a y := by
    have h := B.gr.single w (target_sum (n:=n)).1 a y
    rw [e,mem] at h
    exact h
  have inj (y) (h : B.gr.turn w y = Fractional.root n ^ i • y) (z : f y = 0) : y = 0 := by
    have t := R.inj (z.trans (map_zero R.put).symm)
    exact ((phase y).mp h).symm.trans (by erw [← B.right,t,map_zero])
  obtain ⟨y,m,ny⟩ := B.gr.live a
  have ph := (phase y).mpr m
  have nz : f y ≠ 0 := fun z => ny (inj y ph z)
  have seed : ∃ d : ℤ, ∃ x, x ∈ R.s.twist.weight d ∧ x ≠ 0 ∧ R.r x = x := by
    by_contra no
    apply nz
    apply DoubleCover.by_grade Y.V (fun v => f v = 0) _ (fun _ _ h k => by rw [map_add,h,k,add_zero])
    exact fun d v h => Classical.byContradiction fun ne => no ⟨d,f v,grade d v h,ne,(fix _).mp ⟨v,rfl⟩⟩
  have rot := rotate R.s pn per R.r R.lift seed
  refine ⟨R.s.carrier,_,_,R.s.twist,f,R.s.simple,
    spectrum R.s pn (adm.2.2.1 i hi lt R.s) R.r R.period rot,act,?_,inj,⟨y,ph,nz⟩,into,
    selected R.s adm.1 R.r R.period R.lift rot _ fix into⟩
  intro x
  have t := (B.gr.line w).projection (primitive pn) (w a) x
  rw [e] at t
  have r := B.gr.read w a (w a)
  have z : B.gr.p a (B.gr.turn w x) = Fractional.root n ^ i • B.gr.p a x := by
    have v := congrArg (B.gr.p a) t
    change B.gr.p a (B.gr.gather w (w a) (B.gr.turn w x)) =
      B.gr.p a (Fractional.root n ^ i • B.gr.gather w (w a) x) at v
    simpa only [map_smul,r,ite_true] using v
  simp only [← B.right,← map_smul] at z
  exact (congrArg R.put ((B.injective a) z)).trans (map_smul f _ _)

theorem axis_cyclic (adm : AdmissibleTurn X g n)
    (rows : ∀ i : ℕ, 0 < i → i < n → Nonempty (LiftRow X g n i (L (i,0)))) :
    Cyclic n (g := g) B.j := by
  have h := target_sum (n:=n)
  exact ⟨adm.1,adm.2.1,_,_,primitive (NeZero.pos n),B.gr.order _ adm.1 h.2,
    (B.fixed _ h.1).range,fun i a b => axis_sector B adm a b (rows i a b).some⟩

#print axioms axis_sector
#print axioms axis_cyclic
end MonsterRoute.Canonical.Subdivision
