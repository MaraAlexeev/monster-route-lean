import MirrorStress
import MirrorDilation

/-! Assemble §4 directly from analytic field data on the two tensor
lists. The ordinary objects, gradings and all normalized identities
are constructed. The uncorrected fields and their comparisons remain
external. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Analytic.Line
open VOA Module Canonical.Subdivision Gluing
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {U X : Obj} {A M : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup M] [Module ℂ M] {L : Label n → LWModule U.V}

/-- Data on the line before the ordinary state algebra has been constructed. -/
structure TensorLine (D : Line n A) (L : Label n → LWModule U.V) where
  f : U.A →ₗ[ℂ] A
  g : Lattice.Lat n →ₗ[ℂ] A
  fixed : ∀ u, D.blocks.In 0 (f u)
  lattice : ∀ b, D.blocks.In 0 (g b)
  states : Packet (family (U := U) L 0) A
  sector : ∀ i x, D.blocks.p i x = states.inc i (states.proj i x)
  even : Restriction (U := U) L 0 states (fun u => mode (D.Y (f u))) (fun b => mode (D.Y (g b)))
  returns : Integral.Returns D.fields
  v : A
  zero : D.blocks.In 0 v
  unit : D.Y v = 1
  create : ∀ x, mode (D.Y x) (-1) v = x ∧ ∀ k : ℤ, 0 ≤ k → mode (D.Y x) k v = 0
  translate : ∀ x, D.Y (mode (D.Y (f U.V.conformalVector + g (rankOne n).conformalVector)) 0 x)
    = deriv (D.Y x)

namespace TensorLine
variable {D : Line n A} (B : TensorLine (U := U) D L)
    {S : AddSubgroup (Label n)} (copy : Canonical.Subdivision.Copy U X L S)
    (s : Grades.Spectrum (U := U) (block (U := U) L 0))

theorem live : B.v ≠ 0 := by
  obtain ⟨u,v,k,_,_,nz⟩ := B.returns 0
  intro e
  have t := (B.create v).1
  rw [e,map_zero] at t
  exact nz (by rw [← t,map_zero])

def state : Conformal D.fields := by
  let ω := B.f U.V.conformalVector + B.g (rankOne n).conformalVector
  have fixed : D.blocks.In 0 ω := by
    change D.blocks.p 0 (B.f _ + B.g _) = _
    rw [map_add,B.fixed,B.lattice]
  exact D.conformal copy B.states B.sector B.f B.g B.even s B.v B.live B.zero B.unit B.create
    ω fixed rfl _ (D.virasoro B.states B.f B.g B.even rfl) B.translate
    (D.degree ω fixed B.translate)

theorem one_coset (R : D.Action (B.state copy s) M)
    (T : Packet (family (U := U) L 1) M)
    (odd : Restriction (U := U) L 1 T (fun u => R.Y (B.f u)) (fun b => R.Y (B.g b)))
    (su : StronglyRational U.V) (grid : SplitFusion (U := U) L) :
    OneCoset (U := U) L := by
  obtain ⟨e,t⟩ := origin copy
  let data : Integral.Data (U := U) L (D.raw (R.graded T B.f B.g odd rfl)) :=
    ⟨D.isotropic,B.returns,B.f,B.g,B.fixed,B.lattice,rfl,B.states,T,B.sector,
     B.even,odd,e,t⟩
  exact data.realized su grid

theorem mirror (R : D.Action (B.state copy s) M)
    (T : Packet (family (U := U) L 1) M)
    (odd : Restriction (U := U) L 1 T (fun u => R.Y (B.f u)) (fun b => R.Y (B.g b)))
    (su : StronglyRational U.V) (grid : SplitFusion (U := U) L)
    (quiet : U.quiet) (weight : (L (1,-1)).isMod.weight (1-1/(n:ℂ)) ≠ ⊥) : Mirror U L :=
  single_mirror grid (B.one_coset copy s R T odd su grid) quiet weight

#print axioms one_coset
#print axioms mirror
end TensorLine
end MonsterRoute.Reflection.Single.Analytic.Line
end
