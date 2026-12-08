import VOA.Foundations.Lattices
import Mathlib.Tactic.Linarith

namespace MonsterRoute
variable (L M : VOA.IntegralLattice.{0}) {I : Type}

theorem extend_gram (p : M.PosDef) (s : I → L.carrier) (t : I → M.carrier)
    (span : ∀ U : Submodule ℤ L.carrier, (∀ i, s i ∈ U) → ∀ x, x ∈ U)
    (gram : ∀ i j, L.form (s i) (s j) = M.form (t i) (t j)) :
    ∃ f : L.carrier →ₗ[ℤ] M.carrier, (∀ x y, M.form (f x) (f y) = L.form x y) ∧
      ∀ i, f (s i) = t i := by
  let G := Submodule.span ℤ (Set.range fun i => (s i,t i))
  have gen (i) : (s i,t i) ∈ G := Submodule.subset_span ⟨i,rfl⟩
  have lift (x) : ∃ y, (x,y) ∈ G := by
    obtain ⟨⟨a,b⟩,h,rfl⟩ := span (G.map (LinearMap.fst ℤ _ _))
      (fun i => ⟨_,gen i,rfl⟩) x
    exact ⟨b,h⟩
  have row (v : L.carrier × M.carrier)
      (h : ∀ i, L.form v.1 (s i) = M.form v.2 (t i))
      (w) (hw : w ∈ G) : L.form v.1 w.1 = M.form v.2 w.2 := by
    induction hw using Submodule.span_induction with
    | mem _ hm => obtain ⟨i,rfl⟩ := hm; exact h i
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha,hb]
    | smul _ _ _ ha => simp only [Prod.smul_fst,Prod.smul_snd,map_smul,ha]
  have eq (v w) (hv : v ∈ G) (hw : w ∈ G) : L.form v.1 w.1 = M.form v.2 w.2 := by
    apply row v _ w hw
    intro i
    rw [L.isSymm.eq,M.isSymm.eq]
    exact row (s i,t i) (gram i) v hv
  have uniq {x y z} (h : (x,y) ∈ G) (k : (x,z) ∈ G) : y = z := by
    by_contra ne
    have e := eq _ _ (G.sub_mem h k) (G.sub_mem h k)
    change L.form (x-x) (x-x) = M.form (y-z) (y-z) at e
    rw [sub_self,map_zero] at e
    exact (p _ (sub_ne_zero.mpr ne)).ne e
  choose f hf using lift
  let F : L.carrier →ₗ[ℤ] M.carrier :=
    { toFun := f
      map_add' := fun x y => uniq (hf _) (G.add_mem (hf x) (hf y))
      map_smul' := fun a x => uniq (hf _) (G.smul_mem a (hf x)) }
  exact ⟨F,fun x y => (eq _ _ (hf x) (hf y)).symm,fun i => uniq (hf _) (gen i)⟩
#print axioms extend_gram
end MonsterRoute
