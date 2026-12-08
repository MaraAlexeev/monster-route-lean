import ColumnGrading

/-! Each leaf of the finite recursion reads a product with the probe.
Its charge already forces the projection on the moving input. -/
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


open Fractional.Recovery
variable {e : ExtendsFixed g W} {j : Fin n}
namespace ReturnGrid
variable (T : ReturnGrid e n)

theorem probe_average (i k : Fin n) {u : B} (hu : u ∈ part T.z (T.a^i.val)⁻¹)
    (v : B) (l : ℤ) :
    avg T.z n (T.a^k.val)⁻¹ (W.smul u l v) =
      W.smul u l (avg T.z n (T.a^i.val/T.a^k.val) v) := by
  change _ = mode (W.Y u) l (avg T.z n (T.a^i.val/T.a^k.val) v)
  rw [avg_val,avg_val,map_smul,map_sum]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  rw [(T.z^d).map_smul',power hu,W.smul_smul_left,map_smul,smul_smul,inv_pow,inv_inv,
    inv_pow,div_pow,inv_div,div_eq_mul_inv]
  rfl

theorem expand_congr (R : B → ℤ → A) (u v w : B)
    (same : ∀ l q, R (W.smul u l v) q = R (W.smul u l w) q)
    (a K b : ℤ) (d : ℕ) (l q : ℤ) :
    expand W n R u v a K b d l q = expand W n R u w a K b d l q := by
  induction d generalizing l q with
  | zero => rfl
  | succ d ih =>
    rw [expand,expand]
    split
    · rfl
    congr 1
    · exact sum_congr rfl fun t _ => congrArg _ (same _ _)
    · exact sum_congr rfl fun t _ => congrArg _ (ih _ _)

namespace Column
variable {T} (C : T.Column j)

theorem projected_reading (i k : Fin n) (v : B) (x : T.cell j k)
    (a top b m q : ℤ) :
    bounded W n ((C.probe i).index*C.c) (singles (T.rows k).Z T.z (T.a^k.val))
        (C.probe i).u a top b m q (avg T.z n (T.a^i.val/T.a^k.val) v) x.val =
    bounded W n ((C.probe i).index*C.c) (singles (T.rows k).Z T.z (T.a^k.val))
        (C.probe i).u a top b m q v x.val := by
  unfold bounded
  split
  · rw [eval_expand,eval_expand]
    apply expand_congr
    intro l p
    have rt : (T.a^i.val/T.a^k.val)^n = 1 := by
      rw [div_pow,T.root_eq,T.root_eq,div_one]
    have nz := div_ne_zero (T.nz i) (T.nz k)
    simp only [singles,LinearMap.comp_apply,T.probe_average i k (C.probe i).phase,
      avg_self T.pos nz (avg_mem T.period nz rt v)]
  · rfl

theorem unprojected (i k : Fin n) (v : B) (x : T.cell j k) (q : ℤ) :
    C.arrow i k q v x =
      (C.probe i).interior (T.rows k).X C.c 0
        (singles (T.rows k).Z T.z (T.a^k.val)) q v x.val := by
  let L := (C.probe i).interior (T.rows k).X C.c 0
    (singles (T.rows k).Z T.z (T.a^k.val)) q
  let p := avg T.z n (T.a^i.val/T.a^k.val)
  change L (p v) x.val = L v x.val
  refine T.by_cell k (fun y : T.cell j k => L (p v) y.val = L v y.val) ?_
    (fun _ _ a b => by rw [Submodule.coe_add,map_add,map_add,a,b]) x
  intro h y hy
  refine DoubleCover.by_grade W (fun w => L (p w) y.val = L w y.val) ?_
    (fun _ _ a b => by rw [map_add,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,a,b]) v
  intro d w dw
  unfold L
  rw [(C.probe i).on_weight _ _ _ _ (avg_grade dw T.z n (T.a^i.val/T.a^k.val)) hy,
    (C.probe i).on_weight _ _ _ _ dw hy]
  let E := (C.probe i).window (h+d-q/n-1)
  apply congrArg ((sliceAt (T.rows i).X (T.rows i).R j _).subtype.comp E.decode)
  funext t
  exact C.projected_reading i k w y _ _ _ _ _

#print axioms unprojected
end Column
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
