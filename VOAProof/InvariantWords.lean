import CurrentDescent

/-! Every ground reading on an oscillator word of charge in
(g−1)Λ is the same in all normalized samples. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products Canonical VOA.LatGen VOA.Moonshine
open VOA.IntegralLattice HeisenbergN
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
local notation "V" => leechVOA
local notation "L" => leech
local notation "E" => latChargeGen leech
local notation "Λ" => leech.carrier
local notation "wt" => VOA.LatGen.halfNorm leech
local notation "bigr" => bigradα leech
variable {g : Aut leechVOA} {N : ℕ} {I : Type} [Fintype I] (D : I → Sample g N)
local notation "P" => Tuple D

local notation "deg" => wordDegLatGen leech
local notation "word" => wordStateLatGen leech

omit [Fintype I] in
theorem charge_block (pos : 0 < N) (per : g^N = 1) (free : FreeCurrents g)
    (a : Λ) (S : Submodule ℂ (I → ℂ)) (base : chargeRead D a ∈ S)
    (s : ℤ) : bigr (s,a) ≤ S.comap (Z D (s+wt a)) := by
  obtain ⟨F⟩ := leech_frame
  obtain ⟨G,r,ph⟩ := eigenframe F pos per free
  induction s using WellFounded.induction (measure Int.toNat).wf with
  | h s ih =>
    apply Twist.by_word
    intro l hl
    change Z D _ _ ∈ S
    rw [← hl]
    cases l with
    | nil => exact base
    | cons i l =>
      let m := -(i.1:ℤ)-1
      let B : (V).grading 1 →ₗ[ℂ] (I → ℂ) :=
        { toFun u := Z D (deg l a-m) ((V).smul u m (word l a))
          map_add' := by intros; simp [PreVertexAlgebra.smul_add_left]
          map_smul' := by intros; simp [PreVertexAlgebra.smul_smul_left] }
      have all (k) : B (G.b k) ∈ S := by
        apply strip D pos per (G.b k).property (Twist.word_grade l a) (ph k).2.2
          (ph k).1 (ph k).2.1 m (by unfold m; omega) S
        intro j hj
        have t := Twist.block_product (current_block (G.b k).property) (Twist.word_block l a) (m+j)
        rw [halfNorm_zero,zero_add] at t
        rw [wordDegLatGen_cons] at hl
        have lo : wt a ≤ deg l a := by rw [wordDegLatGen_eq_sum]; omega
        have eq : deg l a-m = s+wt a := by unfold m; omega
        have z : (V).smul (G.b k) (m+j) (word l a) ∈ bigr (s-j,a) := by
          convert t using 2; congr 1; omega
        rw [show deg l a-m-j = s-j+wt a by omega]
        exact ih (s-j) (show (s-j).toNat < s.toNat by omega) z
      have t := G.on_basis (S.mkQ.comp B)
        (fun k => (Submodule.Quotient.mk_eq_zero S).mpr (all k)) ⟨_,Twist.boson_grade i⟩
      rw [Twist.cons_mode,wordDegLatGen_cons,show (i.1:ℤ)+1+deg l a = deg l a-m by unfold m; omega]
      exact (Submodule.Quotient.mk_eq_zero S).mp t

theorem invariant_word (pos : 0 < N) (per : g^N = 1) (free : FreeCurrents g)
    (a : Λ) (l : List Twist.Letter) (k : ℤ) :
    read D (op D (word l (Lifts.image g a-a)) k (tuple D)) ∈ ℂ ∙ (1 : I → ℂ) := by
  let b := Lifts.image g a-a
  by_cases eq : k = (deg l b-1)*N
  · rw [eq]
    have t := charge_block D pos per free b _ (invariant_charge D pos per free a) _ (Twist.word_block l b)
    rw [sub_add_cancel] at t
    exact t
  · have z : read D (op D (word l b) k (tuple D)) = 0 :=
      funext fun i => (D i).read_off pos per (Twist.word_grade l b) k eq
    rw [z]; exact Submodule.zero_mem _

#print axioms invariant_word
end MonsterRoute.Fractional
