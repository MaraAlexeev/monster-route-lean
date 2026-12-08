import GridOpposites
import FrickePoles

/-! The same calibrated operator that recovers all first-row returns
has the required charged singular part. Only the inverse ground vector
is rescaled in the pole normalization. -/
noncomputable section
namespace MonsterRoute.Opposite
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Module Fractional Canonical
open PowerSectors PowerSectors.Desc Products
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {g : Aut VnatVOA} {Y : Obj} {e : ExtendsFixed g Y.V}

def FitsFricke (G : ReturnGrid e n) (m : G.MatchedForms) (k : Fin n)
    (D : Identification (G.rows k).X (G.rows (-k)).X) : Prop :=
  let S := G.rows k
  let T := G.rows (-k)
  let F := sourceForm g m.iv m.rd
  let J := oppositeIO S.X T.X D G.per F
  Rotates D S.R T.R ∧
  (∀ w ∈ part G.z (G.a^k.val)⁻¹, ∀ q x,
    (turned D G.per F).val q (T.L w) x = S.Z.val q w x) ∧
  S.R S.X.x = (Fractional.root n)⁻¹ • S.X.x ∧
  ∃ y ∈ T.X.twist.weight T.X.w, y ≠ 0 ∧ T.R y = Fractional.root n • y ∧
    shifted n (fun q => J.val q S.X.x y) 1 = VnatVOA.vacuum ∧
    ∀ (B : Type) [AddCommGroup B] [Module ℂ B] (h : ℕ → End ℂ B)
      (put : Vnat →ₗ[ℂ] B) (l : ℤ), 0 ≤ l →
      dressed (M := Vnat) 1 h put (shifted n (fun q => J.val q S.X.x y)) l =
        if l = 0 then h 1 (put VnatVOA.vacuum) else if l = 1 then put VnatVOA.vacuum else 0

theorem compatible_poles (hy : Good Y) (cy : Cyclic n e) (fr : Modular.fricke g)
    (G : ReturnGrid e n) (m : G.MatchedForms) :
    ∃ D, FitsFricke G m ⟨1,cy.1⟩ D := by
  let k : Fin n := ⟨1,cy.1⟩
  let S := G.rows k
  let T := G.rows (-k)
  have hn := cy.1
  have neg : (-k).val = n-1 := by
    rw [Fin.val_neg']
    exact Nat.mod_eq_of_lt (by change n-1 < n;omega)
  have cop : (-k).val.Coprime n := by
    rw [neg]
    exact (Nat.coprime_self_sub_left (show 1 ≤ n by omega)).mpr (Nat.coprime_one_left n)
  have ws := generator_weight hy cy fr (show k.val.Coprime n from Nat.coprime_one_left n) S.X
  have wt := generator_weight hy cy fr cop T.X
  obtain ⟨D,rot,_,reads,_⟩ := grid_opposites moon_good G m k
  let F := sourceForm g m.iv m.rd
  let J := oppositeIO S.X T.X D G.per F
  obtain ⟨y,hy',ny,c,nc,h⟩ := pole S.X T.X D G.per F
  let v := c⁻¹ • y
  have dv : v ∈ T.X.twist.weight S.X.w := (T.X.twist.weight _).smul_mem _ hy'
  have hit : shifted n (fun q => J.val q S.X.x v) 1 = VnatVOA.vacuum := by
    unfold shifted
    rw [show ((1:ℤ):ℂ)-2/n = 2*S.X.w-1 by rw [ws];push_cast;ring]
    change J.val _ S.X.x (c⁻¹ • y) = _
    rw [map_smul,show J.val (2*S.X.w-1) S.X.x y = _ from h,inv_smul_smul₀ nc]
  refine ⟨D,rot,reads,?_,v,?_,smul_ne_zero (inv_ne_zero nc) ny,?_,hit,
    fun _ _ _ h put l hl => singular VnatVOA_grading_one (bare S.X T.X J ws dv) hit h put l hl⟩
  · have z := S.law.row.lift.spin _ S.X.x S.X.mem
    rw [ws,ground_turn,show S.R ^ k.val = S.R from pow_one S.R] at z
    exact z
  · change v ∈ T.X.twist.weight T.X.w
    rwa [wt,← ws]
  · have z := congrArg T.R (T.law.row.lift.spin _ v dv)
    rw [ws,ground_turn,show T.R ^ (-k).val = T.R ^ (n-1) from congrArg (fun l : ℕ => T.R^l) neg,← End.mul_apply,← pow_succ',Nat.sub_add_cancel (by omega),
      T.law.row.lift.period,End.one_apply,map_smul] at z
    change T.R v = Fractional.root n • v
    conv_rhs => rhs;rw [z]
    rw [smul_smul,mul_inv_cancel₀ ((Fractional.primitive (NeZero.pos n)).ne_zero (NeZero.ne n)),one_smul]

theorem realized_poles (hy : Good Y) (cy : Cyclic n e) (fr : Modular.fricke g) :
    ∃ G : ReturnGrid e n, PositiveRows G ∧ ∃ m : G.MatchedForms, ∃ D, FitsFricke G m ⟨1,cy.1⟩ D := by
  have copy := cy
  obtain ⟨hn,ord,z,c,pr,oz,fx,edges⟩ := copy
  obtain ⟨G,h,_,_,m⟩ := matched_rows moon_good.2.1 hy.2.1 hn ord pr oz fx edges
  exact ⟨G,h,m,compatible_poles hy cy fr G m⟩

#print axioms compatible_poles
#print axioms realized_poles
end MonsterRoute.Opposite
end
