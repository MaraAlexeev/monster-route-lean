import ReadingRigidity
import VOA.Modules.FiniteGenerationProof

/-! One scalar matrix coefficient on a single homogeneous vector
suffices. Only degree-preserving modes of fixed states enter the test. -/
noncomputable section
namespace MonsterRoute.Products.FixedCopy
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 850000
variable {A B C : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C] {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
  {R : VertexOperatorAlgebra C} {g : Aut V} {z : Aut W} {n : ℕ} {a : ℂ}
  (I : FixedCopy R g) (J : FixedCopy R z)
local notation "P" => A × B
local notation "Space" => Submodule ℂ (A × B)

def SameCoefficient (I : FixedCopy R g) (W : VertexOperatorAlgebra B) (n : ℕ)
    (a : ℂ) (x : A) (d : ℤ) (f : A →ₗ[ℂ] ℂ) : Prop :=
  ∃ (z : Aut W) (J : FixedCopy R z) (y : B) (q : B →ₗ[ℂ] ℂ),
    z^n = 1 ∧ y ∈ part z a ∧ y ∈ W.grading d ∧ q y = 1 ∧
    ∀ b : ℤ, ∀ u ∈ R.grading b,
      f (V.smul (I.j.f u) (b-1) x) = q (W.smul (J.j.f u) (b-1) y)

theorem all_modes {x : A} {y : B} {d : ℤ} (hx : x ∈ V.grading d) (hy : y ∈ W.grading d)
    (f : A →ₗ[ℂ] ℂ) (q : B →ₗ[ℂ] ℂ)
    (read : ∀ b : ℤ, ∀ u ∈ R.grading b,
      f (V.smul (I.j.f u) (b-1) x) = q (W.smul (J.j.f u) (b-1) y))
    (u k) :
    (f.comp (piHom V d)) (V.smul (I.j.f u) k x) =
    (q.comp (piHom W d)) (W.smul (J.j.f u) k y) := by
  let L : C →ₗ[ℂ] ℂ :=
    { toFun := fun t => f (piHom V d (V.smul (I.j.f t) k x)) - q (piHom W d (W.smul (J.j.f t) k y))
      map_add' := by intros; simp [PreVertexAlgebra.smul_add_left]; ring
      map_smul' := by intros; simp [PreVertexAlgebra.smul_smul_left]; ring }
  have top : ⊤ ≤ LinearMap.ker L := by
    rw [← R.isInternal.submodule_iSup_eq_top]
    refine iSup_le fun b v hv => LinearMap.mem_ker.mpr (sub_eq_zero.mpr ?_)
    have l := V.smul_mem_grading (I.j.grade b hv) hx k
    have r := W.smul_mem_grading (J.j.grade b hv) hy k
    by_cases eq : b+d-k-1 = d
    · rw [eq] at l r
      rw [piHom_of_mem V l,piHom_of_mem W r,show k = b-1 by omega]
      exact read b v hv
    · rw [piHom_of_mem_ne V (by omega) l,piHom_of_mem_ne W (by omega) r,map_zero,map_zero]
  exact sub_eq_zero.mp (show L u = 0 from top trivial)

theorem same_coefficient_iff (v : StronglyRational V) (w : StronglyRational W)
    (hn : 1 < n) (per : g^n = 1) (pr : IsPrimitiveRoot a n)
    {x : A} {d : ℤ} (hx : x ∈ part g a) (grade : x ∈ V.grading d)
    (f : A →ₗ[ℂ] ℂ) (norm : f x = 1) :
    SameCoefficient I W n a x d f ↔ ∃ j : Inclusion V W, Function.Bijective j.f := by
  constructor
  · rintro ⟨z,J,y,q,ord,hy,gy,ny,read⟩
    have nx : x ≠ 0 := by intro e; simp [e] at norm
    apply compare_readings I J v w hn per ord pr hx hy nx
      (f.comp (piHom V d)) (q.comp (piHom W d)) _ (all_modes I J grade gy f q read)
    simp [piHom_of_mem W gy,ny]
  rintro ⟨j,bij⟩
  let K : FixedCopy R (j.push bij g) :=
    { j := j.comp I.j
      range := by
        intro y
        obtain ⟨u,rfl⟩ := bij.2 y
        rw [j.push_apply,j.inj.eq_iff,I.range]
        exact ⟨fun ⟨v,e⟩ => ⟨v,congrArg j.f e⟩,fun ⟨v,e⟩ => ⟨v,j.inj e⟩⟩ }
  let l := LinearEquiv.ofBijective j.f bij
  let q := f.comp l.symm.toLinearMap
  have back (t) : q (j.f t) = f t := congrArg f (l.symm_apply_apply t)
  refine ⟨_,K,j.f x,q,?_,?_,j.grade d grade,(back x).trans norm,?_⟩
  · change (j.pushHom bij g)^n = 1
    rw [← map_pow,per,map_one]
  · rw [mem,j.push_apply,mem.mp hx,map_smul]
  · intro b u _
    rw [← back (V.smul _ _ _),j.hom.map_smul]
    rfl

#print axioms same_coefficient_iff
#check same_coefficient_iff
end MonsterRoute.Products.FixedCopy
