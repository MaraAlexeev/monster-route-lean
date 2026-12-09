import ReadGrades
import TracePieces
import ThreeExtensions

/-! A sufficient condition for the required holomorphic trace sums,
stated entirely on finite grades. No analytic identities occur in the
data of a decomposition. -/
noncomputable section
namespace MonsterRoute.Three
open VOA Canonical
variable {I J K : Type}

structure Layers (I : Type) where
  power : I → ℂ
  block : I → Block

def Layers.terms (a : Layers I) : Terms I := ⟨a.power, fun i => (a.block i).tr⟩

def Layers.product (a : Layers I) (b : Layers J) : Layers (I × J) :=
  ⟨fun i => a.power i.1 + b.power i.2, fun i => (a.block i.1).tensor (b.block i.2)⟩

theorem Layers.terms_product (a : Layers I) (b : Layers J) :
    (a.product b).terms = a.terms.product b.terms := by
  unfold terms product Terms.product
  simp only [Block.tr_tensor]

variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {U : VertexOperatorAlgebra A}

def single (N : OrdVModule U M) (h : ℂ) (v : A) : Layers ℕ where
  power n := h-U.centralCharge/24+n
  block n :=
    let w := h-U.centralCharge/24+n+U.centralCharge/24
    { space := N.weight w
      fd := N.finrank w
      op := weightBlock N (oMod N v) w }

theorem single_terms (N : OrdVModule U M) (h : ℂ) (v : A) :
    (single N h v).terms = pieces (torusOnePoint N v) (h-U.centralCharge/24) := rfl

theorem single_sum (fin : C2Cofinite U) (N : OrdVModule U M) {h : ℂ}
    (cw : HasConformalWeight N h) (v : A) (z : UpperHalfPlane) :
    (single N h v).terms.Sums z
      (qEvalAt (torusOnePoint N v) (h-U.centralCharge/24) z) := by
  rw [single_terms]
  apply pieces_sum
  exact qSummableAt_of_subexponential _ _
    (onePointSubexp_of_c2 U N cw (vacuumGradeZero_holds U) fin v) z

variable [Fintype K]

structure Decomposition (a : K → Layers I) (n : ℕ) where
  E : Obj
  sr : StronglyRational E.V
  hol : Holomorphic E.V
  v : E.A
  wt : v ∈ sqWeightSpace E.V (n:ℂ)
  degree : K → I → ℕ
  align : ∀ k i, (a k).power i = 0-E.V.centralCharge/24+degree k i
  finite : ∀ k m, Fintype ((degree k) ⁻¹' {m})
  piecesAt : ∀ m,
    letI : ∀ k, Fintype ((degree k) ⁻¹' {m}) := fun k => finite k m
    BlocksAt ((single (adjointModule E.V) 0 v).block m)
      (fun x : Σ k, ((degree k) ⁻¹' {m}) => (a x.1).block x.2.val)

theorem Decomposition.realized {a : K → Layers I} {n : ℕ} (D : Decomposition a n)
    (f : K → ℂ → ℂ) (s : ∀ k (z : UpperHalfPlane), (a k).terms.Sums z (f k z)) :
    Realized n (fun z => ∑ k, f k z) := by
  refine ⟨D.E,D.sr,D.hol,D.v,D.wt,fun z => ?_⟩
  unfold insertion
  apply read_grades (fun k => (a k).terms) _ (fun k => s k z) D.degree D.align
  intro m
  let : ∀ k, Fintype ((D.degree k) ⁻¹' {m}) := fun k => D.finite k m
  have e := (D.piecesAt m).trace
  rw [Fintype.sum_sigma] at e
  simp only [Terms.total,tsum_fintype]
  exact e

#print axioms Layers.terms_product
#print axioms single_sum
#print axioms Decomposition.realized
end MonsterRoute.Three
