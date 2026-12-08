import ChargeLattice
import Isometry
import VOA.Moonshine.AutLeechSpan

/-! Reduce recognition of the integral lattice to a finite configuration
problem. A Gram-preserving assignment on the shortest Leech vectors
extends uniquely. Surjectivity uses the perfect Leech pairing. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine Neighbour
abbrev Minimal (L : VOA.IntegralLattice.{0}) := {x : L.carrier // L.form x x = 4}

def ShellMatch (L : VOA.IntegralLattice.{0}) : Prop :=
  ∃ f : Minimal leech → Minimal L,
    ∀ x y, L.form (f x).val (f y).val = leech.form x.val y.val

private theorem leech_perfect (f : leech.carrier →ₗ[ℤ] ℤ) :
    ∃ w, ∀ v, leech.form w v = f v := by
  obtain ⟨w,h⟩ := perfect (f.comp leechIsometry.toLinearMap)
  refine ⟨leechIsometry w,?_⟩
  intro v
  obtain ⟨x,rfl⟩ := leechIsometry.surjective v
  exact (isometry_form w x).trans (h x)

/-- Any integer relation on the generators is respected because a
vector of norm zero is zero. Work in the span of the graph to avoid
choosing expressions for all the lattice elements in advance. -/
theorem extend_shell (L : VOA.IntegralLattice.{0}) (pos : L.PosDef) (rank : L.rank = 24)
    (f : Minimal leech → Minimal L)
    (matchGram : ∀ x y, L.form (f x).val (f y).val = leech.form x.val y.val) :
    ∃ e : leech.carrier ≃ₗ[ℤ] L.carrier,
      (∀ x y, L.form (e x) (e y) = leech.form x y) ∧
      (∀ a, e a.val = (f a).val) ∧
      ∀ d : leech.carrier →ₗ[ℤ] L.carrier, (∀ a, d a.val = (f a).val) → d = e.toLinearMap := by
  let g := fun a : Minimal leech => (a.val,(f a).val)
  let S := Submodule.span ℤ (Set.range g)
  have gen (a) : g a ∈ S := Submodule.subset_span (Set.mem_range_self a)
  have total (x : leech.carrier) : ∃ y, (x,y) ∈ S := by
    refine LeechSpan.leech_induction (fun x => ∃ y, (x,y) ∈ S) ⟨0,S.zero_mem⟩ ?_ ?_ x
    · rintro z a ha ⟨w,hw⟩
      exact ⟨_,S.add_mem hw (gen ⟨a,ha⟩)⟩
    · rintro z a ha ⟨w,hw⟩
      exact ⟨_,S.sub_mem hw (gen ⟨a,ha⟩)⟩
  have pair (x y : leech.carrier × L.carrier) (hx : x ∈ S) (hy : y ∈ S) :
      L.form x.2 y.2 = leech.form x.1 y.1 := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a,rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨b,rfl⟩ := hy; exact matchGram a b
      | zero => simp
      | add _ _ _ _ i j => simp only [Prod.snd_add,Prod.fst_add,map_add,i,j]
      | smul k z _ i =>
        change L.form (g a).2 (k • z.2) = leech.form (g a).1 (k • z.1)
        rw [map_smul,map_smul,i]
    | zero => simp
    | add _ _ _ _ i j =>
      simp only [Prod.snd_add,Prod.fst_add,map_add,LinearMap.add_apply,i,j]
    | smul k z _ i =>
      change L.form (k • z.2) y.2 = leech.form (k • z.1) y.1
      rw [map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,i]
  have unique {x y z} (h : (x,y) ∈ S) (k : (x,z) ∈ S) : y = z := by
    by_contra ne
    have t := pair _ _ (S.sub_mem h k) (S.sub_mem h k)
    change L.form (y-z) (y-z) = leech.form (x-x) (x-x) at t
    rw [sub_self,map_zero] at t
    exact (pos _ (sub_ne_zero.mpr ne)).ne' t
  choose j hj using total
  let m : leech.carrier →ₗ[ℤ] L.carrier :=
    { toFun := j
      map_add' := fun x y => unique (hj _) (S.add_mem (hj x) (hj y))
      map_smul' := fun a x => unique (hj _) (S.smul_mem a (hj x)) }
  have iso (x y) : L.form (m x) (m y) = leech.form x y := pair _ _ (hj x) (hj y)
  have onto := onto_of_perfect leech L leech_posDef leech_perfect (leech_rank.trans rank.symm) m iso
  have inj := VOA.LatGen.isometry_injective leech L m leech_posDef iso
  have agrees (a) : m a.val = (f a).val := unique (hj _) (gen a)
  refine ⟨LinearEquiv.ofBijective m ⟨inj,onto⟩,iso,agrees,?_⟩
  intro d hd
  apply LinearMap.ext
  refine LeechSpan.leech_induction (fun x => d x = m x) (by simp) ?_ ?_
  · intro x a ha h
    rw [map_add,map_add,h,hd ⟨a,ha⟩,agrees ⟨a,ha⟩]
  · intro x a ha h
    rw [map_sub,map_sub,h,hd ⟨a,ha⟩,agrees ⟨a,ha⟩]

theorem charge_isometry {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    (F : Frame V) (sr : StronglyRational V) (hol : Holomorphic V) (c : V.centralCharge = 24)
    (matchShell : ShellMatch (F.lattice sr hol c)) :
    ∃ e : leech.carrier ≃ₗ[ℤ] (F.lattice sr hol c).carrier,
      ∀ x y, (F.lattice sr hol c).form (e x) (e y) = leech.form x y := by
  obtain ⟨f,h⟩ := matchShell
  have g := F.lattice_geometry sr hol c
  obtain ⟨e,t,_⟩ := extend_shell _ g.2.2.1 g.1 f h
  exact ⟨e,t⟩

#print axioms extend_shell
#print axioms charge_isometry
#check charge_isometry
end MonsterRoute.Canonical
