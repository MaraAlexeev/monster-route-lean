import GiveSummands

/-! The charged multiplication need only realize the computed
opposite product up to a nonzero sector scalar. Its partner, the pole
and the energy and charge tests then follow on the explicit space. -/
noncomputable section
namespace MonsterRoute.Oscillators
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Module Products Fractional Canonical Reflection Gluing
open PowerSectors PowerSectors.Desc MonsterRoute.Opposite
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
variable {g : Aut VnatVOA} {n : ℕ} [NeZero n] {Y : Obj} {e : ExtendsFixed g Y.V}
    {T : ReturnGrid e n}

def forward (T : ReturnGrid e n) (hn : 1 < n) :=
  insertRow T (1,-1) (res_one hn) (res_minus hn)

def backward (T : ReturnGrid e n) (hn : 1 < n) :=
  insertRow T (-1,1) (res_minus hn) (res_one hn)

def make (T : ReturnGrid e n) (j : ℕ) : End ℂ (Room T) :=
  (n:ℂ)⁻¹ • axisMode T false (-(j:ℤ))

variable [Fintype (glue n)] {P : Neutral T} {D : Fields (glue n) (Room T)} {C : Conformal D}

/-- A restriction of the fields on two specified charge spaces.
The bare intertwiner is constructed by the grid theorem. -/
def Matches (P : Neutral T) (D : Fields (glue n) (Room T)) (hn : 1 < n) (m : T.MatchedForms)
    (I : Identification (T.rows ⟨1,hn⟩).X (T.rows (-⟨1,hn⟩)).X) : Prop :=
  let k : Fin n := ⟨1,hn⟩
  let J := oppositeIO _ _ I T.per (sourceForm g m.iv m.rd)
  ∃ (L : Vnat →ₗ[ℂ] Room T) (c : ℂ), c ≠ 0 ∧
    (∀ u : (orbifold (Subgroup.zpowers g)).carrier, L u.val = P.map u) ∧
    ∀ x ∈ T.cell (-k) k, ∀ y ∈ T.cell k (-k), ∀ l : ℤ,
      mode (D.Y (forward T hn x)) l (backward T hn y) =
        c • dressed 1 (make T) L (shifted n (fun q => J.val q x y)) l

theorem build_pair (hy : Good Y) (cy : Cyclic n e) (fr : Modular.fricke g)
    (m : T.MatchedForms) (I : Identification (T.rows ⟨1,cy.1⟩).X (T.rows (-⟨1,cy.1⟩)).X)
    (fit : FitsFricke T m ⟨1,cy.1⟩ I) (H : OnRoom T P D C)
    (compat : Matches P D cy.1 m I) :
    Nonempty (PairData D C (T.rows ⟨1,cy.1⟩).X) := by
  let k : Fin n := ⟨1,cy.1⟩
  let S := T.rows k
  let U := T.rows (-k)
  have hn := cy.1
  obtain ⟨_,_,ex,y,wy,_,ey,_,sing⟩ := fit
  have mx : S.X.x ∈ T.cell (-k) k := End.mem_eigenspace_iff.mpr (by rw [minus_phase hn];exact ex)
  have my : y ∈ T.cell k (-k) := End.mem_eigenspace_iff.mpr
    (by rw [show Fractional.root n ^ k.val = Fractional.root n from pow_one _];exact ey)
  have neg : (-k).val = n-1 := by
    rw [Fin.val_neg']
    exact Nat.mod_eq_of_lt (by change n-1 < n;omega)
  have cop : (-k).val.Coprime n := by
    rw [neg]
    exact (Nat.coprime_self_sub_left (show 1 ≤ n by omega)).mpr (Nat.coprime_one_left n)
  have w := generator_weight hy cy fr cop U.X
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have current : backward T hn y ∈ C.grading 1 := by
    refine H.placed_grade (-1,1) (res_minus hn) (res_one hn) y my wy 1 ?_
    change PowerSectors.total n _ _ U.X.w = _
    rw [w]
    norm_num [PowerSectors.total,first,second]
    field_simp
    ring
  obtain ⟨L,c,nc,left,h⟩ := compat
  have hit : mode (D.Y (forward T hn S.X.x)) 1 (backward T hn y) ≠ 0 := by
    rw [h _ mx _ my,sing _ (make T) L 1 (by decide),ite_eq_right (by decide),ite_eq_left rfl]
    have unit : L VnatVOA.vacuum = Neutral.vac T P := extends_unit left
    rw [unit]
    exact smul_ne_zero nc (neutral_live moon_good.2.1.simple P)
  obtain ⟨L',inj,all,act⟩ := twisted_at T hn
  refine ⟨⟨L',fun x hx => (all _).mpr ⟨x,hx,rfl⟩,inj,act,forward T hn,
    insert_peak T hn (1,-1) (res_one hn) (res_minus hn) _,?_,⟨_,current⟩,
    insert_peak T hn (-1,1) (res_minus hn) (res_one hn) y,hit⟩⟩
  exact insert_energy hn (1,-1) (res_one hn) (res_minus hn) S.X.x mx

#print axioms build_pair
end MonsterRoute.Oscillators
end
