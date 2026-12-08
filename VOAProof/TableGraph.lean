import TableClosure
import DoubleRigidity

/-! A matching table gives a simultaneous subalgebra. Its vacuum
coefficient agrees on the two sides. Simplicity excludes a kernel on
the first side and equality of graded dimensions gives the other. -/
noncomputable section
namespace MonsterRoute.Tables
open VOA VOA.VertexOperatorAlgebra Products Module
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (V : VertexOperatorAlgebra A) (W : VertexOperatorAlgebra B)
local notation "P" => A × B
local notation "Space" => Submodule ℂ (A × B)
local notation "m" => act V W
local notation "vac" => (V.vacuum,W.vacuum)

variable {V W} {U : ℤ → Set (A × B)}
local notation "R" => layer V W U
local notation "T" => (⨆ i, layer V W U i)

theorem Seeds.mult (s : Seeds V W U)
    (sing : ∀ i j x y k, x ∈ U i → y ∈ U j → 0 ≤ k →
      m x k y ∈ R (i+j-k-1)) : join V W T T ≤ T := by
  apply Products.bound
  intro x hx y hy k
  have inc : T ≤ (T).comap (right V W y k) := by
    apply iSup_le
    intro i u hu
    have sub : T ≤ (T).comap (left V W u k) := by
      apply iSup_le
      intro j v hv
      exact (le_iSup R _) (s.closed sing hu hv k)
    exact sub hy
  exact inc hx

theorem Seeds.no_vac (s : Seeds V W U) (v : StronglyRational V) (w : StronglyRational W) :
    (V.vacuum,0) ∉ T ∧ (0,W.vacuum) ∉ T := by
  obtain ⟨F,_,_,p⟩ := DoubleCover.normalized v
  obtain ⟨G,_,_,q⟩ := DoubleCover.normalized w
  let f := (F.form V.vacuum).comp (LinearMap.fst ℂ A B) -
    (G.form W.vacuum).comp (LinearMap.snd ℂ A B)
  have inc : T ≤ LinearMap.ker f := by
    apply iSup_le
    intro i x hx
    rw [LinearMap.mem_ker]
    change F.form V.vacuum x.1 - G.form W.vacuum x.2 = 0
    by_cases e : i = 0
    · subst i
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (s.ground hx)
      simp [p,q]
    obtain ⟨a,b⟩ := s.graded hx
    rw [F.orthogonal_of_ne (Ne.symm e) V.vacuum_mem a,G.orthogonal_of_ne (Ne.symm e) W.vacuum_mem b,sub_self]
  constructor <;> intro h <;> have t := LinearMap.mem_ker.mp (inc h) <;> simp [f,p,q] at t

theorem Seeds.identify (s : Seeds V W U) (v : StronglyRational V) (w : StronglyRational W)
    (dim : ∀ i, finrank ℂ (V.grading i) = finrank ℂ (W.grading i))
    (sing : ∀ i j x y k, x ∈ U i → y ∈ U j → 0 ≤ k →
      m x k y ∈ R (i+j-k-1))
    (onto : ∀ i x, x ∈ V.grading i → ∃ y, (x,y) ∈ R i)
    (unit : vac ∈ U 0) (omegaPair : (V.conformalVector,W.conformalVector) ∈ U 2) :
    ∃ j : Inclusion V W, Function.Bijective j.f := by
  have mul := s.mult sing
  obtain ⟨no,no'⟩ := s.no_vac v w
  have fst : ∀ x, ∃ y, (x,y) ∈ T := by
    apply DoubleCover.by_grade V
    · intro i x hx
      obtain ⟨y,h⟩ := onto i x hx
      exact ⟨y,le_iSup R i h⟩
    · rintro x y ⟨a,h⟩ ⟨b,k⟩
      exact ⟨a+b,(T).add_mem h k⟩
  let K := (T).comap (LinearMap.inl ℂ A B)
  have bot : K = ⊥ := (v.simple.2 K (by
    intro y u k hu
    obtain ⟨x,hx⟩ := fst y
    have t := mul (basic V W hx (show (u,0) ∈ T from hu) k)
    change (V.smul y k u,W.smul x k 0) ∈ T at t
    rw [W.smul_zero_right] at t
    exact t)).resolve_right (fun h => no (show V.vacuum ∈ K by rw [h]; trivial))
  apply graph_iso v.simple w.simple T fst _
    (le_iSup R 0 (Word.atom unit)) (le_iSup R 2 (Word.atom omegaPair)) mul no no'
  apply DoubleCover.by_grade W
  · intro i y hy
    let a : R i →ₗ[ℂ] V.grading i :=
      ((LinearMap.fst ℂ A B).comp (R i).subtype).codRestrict _ (fun u => (s.graded u.property).1)
    let b : R i →ₗ[ℂ] W.grading i :=
      ((LinearMap.snd ℂ A B).comp (R i).subtype).codRestrict _ (fun u => (s.graded u.property).2)
    have sur : Function.Surjective a := by
      intro x
      obtain ⟨z,h⟩ := onto i x.val x.property
      exact ⟨⟨_,h⟩,rfl⟩
    have inj : Function.Injective b := by
      rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
      rintro ⟨⟨x,z⟩,h⟩ e
      have eq : z = 0 := congrArg Subtype.val e
      subst z
      have t : x ∈ K := le_iSup R i h
      rw [bot,Submodule.mem_bot] at t
      subst x
      rfl
    let _ := V.finrank i
    let _ := W.finrank i
    let _ := FiniteDimensional.of_injective b inj
    have d := LinearMap.finrank_le_finrank_of_surjective sur
    rw [dim i] at d
    have eq := le_antisymm (LinearMap.finrank_le_finrank_of_injective inj) d
    obtain ⟨⟨⟨x,z⟩,h⟩,e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp inj ⟨y,hy⟩
    have t : z = y := congrArg Subtype.val e
    subst z
    exact ⟨x,le_iSup R i h⟩
  · rintro x y ⟨a,h⟩ ⟨b,k⟩
    exact ⟨a+b,(T).add_mem h k⟩

#print axioms Seeds.identify
end MonsterRoute.Tables
