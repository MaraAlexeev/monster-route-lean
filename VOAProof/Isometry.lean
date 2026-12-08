import Identify
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.LinearAlgebra.Dimension.Free

noncomputable section
namespace MonsterRoute.Neighbour
open VOA VOA.Moonshine VOA.LatGen

theorem onto_of_perfect (L M : VOA.IntegralLattice.{0}) (p : L.PosDef)
    (rep : ∀ f : L.carrier →ₗ[ℤ] ℤ, ∃ w, ∀ v, L.form w v = f v)
    (r : L.rank = M.rank) (j : L.carrier →ₗ[ℤ] M.carrier)
    (iso : ∀ x y, M.form (j x) (j y) = L.form x y) : Function.Surjective j := by
  have inj : Function.Injective L.form := by
    intro x y h
    by_contra ne
    have z := p (x-y) (sub_ne_zero.mpr ne)
    have t : L.form (x-y) = 0 := by rw [map_sub,h,sub_self]
    rw [t,LinearMap.zero_apply] at z
    exact lt_irrefl _ z
  have sur : Function.Surjective L.form := by
    intro f
    obtain ⟨w,h⟩ := rep f
    exact ⟨w,LinearMap.ext h⟩
  let b := LinearEquiv.ofBijective L.form ⟨inj,sur⟩
  let back : M.carrier →ₗ[ℤ] L.carrier :=
    b.symm.toLinearMap.comp ((LinearMap.lcomp ℤ ℤ j).comp M.form)
  have left (x) : back (j x) = x := by
    change b.symm ((M.form (j x)).comp j) = x
    have t : (M.form (j x)).comp j = b x := LinearMap.ext (iso x)
    rw [t,b.symm_apply_apply]
  obtain ⟨e⟩ : Nonempty (M.carrier ≃ₗ[ℤ] L.carrier) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq r.symm
  have bi := IsNoetherian.injective_of_surjective_of_injective e.toLinearMap back
    e.injective (fun x => ⟨j x,left x⟩)
  exact fun y => ⟨back y,bi (left _)⟩

theorem onto : Function.Surjective toLeech :=
  onto_of_perfect lattice leech pos perfect (rank.trans leech_rank.symm) toLeech preserves

def leechIsometry : lattice.carrier ≃ₗ[ℤ] leech.carrier :=
  LinearEquiv.ofBijective toLeech ⟨isometry_injective lattice leech toLeech pos preserves,onto⟩

theorem isometry_form (x y) :
    leech.form (leechIsometry x) (leechIsometry y) = lattice.form x y := preserves x y

theorem voa_bijective : Function.Bijective intoLeech.f := by
  refine ⟨intoLeech.inj,fun y => ?_⟩
  exact (mem_range_latMorph_iff lattice leech toLeech pos leech_posDef preserves
    (rank.trans leech_rank.symm) y).mpr (fun a ha => (ha (onto a)).elim)

#print axioms leechIsometry
#print axioms isometry_form
#print axioms voa_bijective
end MonsterRoute.Neighbour
