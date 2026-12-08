import RowPlacement
import AxisLocality
import GridPoles

/-! The neutral embedding and the requirements on a projective
multiplication on the explicit space. These requirements remain open. -/
noncomputable section
namespace MonsterRoute.Oscillators
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Reflection
open PowerSectors PowerSectors.Desc
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {n : ℕ} [NeZero n] {e : ExtendsFixed g W}
    (T : ReturnGrid e n)

open Gluing

structure Neutral where
  map : (orbifold (Subgroup.zpowers g)).carrier →ₗ[ℂ] Room T
  inj : Function.Injective map
  exactImage : ∀ v, AtCharge T (0,0) v ↔ v ∈ LinearMap.range map
  act : ∀ u k w, map ((fixedTheory g).smul u k w) = fixedMode T u k (map w)

theorem neutral_exists (sv : V.IsSimple) (hn : 1 < n) : Nonempty (Neutral T) := by
  obtain ⟨p,h,m,a⟩ := neutral_at T sv hn
  exact ⟨⟨p,h,m,a⟩⟩

def Neutral.vac (P : Neutral T) := P.map (fixedTheory g).vacuum

theorem Neutral.peak (P : Neutral T) (u) : AtCharge T (0,0) (P.map u) :=
  (P.exactImage _).mpr ⟨u,rfl⟩

theorem Neutral.extend (P : Neutral T) :
    ∃ L : A →ₗ[ℂ] Room T, ∀ u : (orbifold (Subgroup.zpowers g)).carrier, L u.val = P.map u := by
  let S := (orbifold (Subgroup.zpowers g)).carrier
  obtain ⟨J,h⟩ := S.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective S))
  exact ⟨P.map.comp J,fun u => congrArg P.map (LinearMap.congr_fun h u)⟩

variable [Fintype (glue n)]
structure OnRoom (P : Neutral T) (D : Fields (glue n) (Room T)) (C : Conformal D) : Prop where
  axesTest : AxisTests C
  vacuum : C.vac = Neutral.vac T P
  fixed : ∀ u k x, mode (D.Y (P.map u)) k x = fixedMode T u k x
  currents : ∀ c k x, mode (D.Y (axisState T (Neutral.vac T P) c)) k x = axisMode T c k x
  project : ∀ d (x : Room T), (∀ t, d ≠ t → x t = 0) → D.proj (axes n d) x = x
  raise : ∀ c w x, x ∈ C.grading w → axisMode T c (-1) x ∈ C.grading (w+1)
  grade : ∀ d (x : fiber T d) h, x.val ∈ (T.rows (residue n d.1)).X.twist.weight h →
    ∀ w : ℤ, PowerSectors.total n (first d) (second n d) h = w →
      put (fiber T) d x ∈ C.grading w
  stress : C.ω = P.map (fixedTheory g).conformalVector +
    (1/(4*(n:ℂ))) • axisMode T false (-1) (axisState T (Neutral.vac T P) false) +
    (1/(4*(n:ℂ)*factor n)) • axisMode T true (-1) (axisState T (Neutral.vac T P) true)

variable {T} {P : Neutral T} {D : Fields (glue n) (Room T)} {C : Conformal D}

theorem OnRoom.peak (H : OnRoom T P D C) (d x) :
    rawPeak D (axisState T (Neutral.vac T P) false) (axisState T (Neutral.vac T P) true)
      (charge (factor n) false d) (charge (factor n) true d) x ↔ AtCharge T d x := by
  unfold rawPeak AtCharge
  simp only [H.currents,axisMode]
  exact ⟨fun h c k hk => by cases c;exact (h k hk).1;exact (h k hk).2,
    fun h k hk => ⟨h false k hk,h true k hk⟩⟩

theorem OnRoom.pure (H : OnRoom T P D C) (hn : 1 < n) (d x) (hx : AtCharge T d x) :
    D.proj (axes n d) x = x := by
  obtain ⟨y,rfl⟩ := (current_peak (fiber T) (n := n) (m := factor n)
    (by exact_mod_cast (NeZero.ne n)) (by exact_mod_cast (factor_pos hn).ne') d x).mp hx
  exact H.project d _ (fun _ ne => off_put _ ne y)

theorem OnRoom.placed_grade (H : OnRoom T P D C) (d : ℤ × ℤ) {i j : Fin n}
    (hi : residue n d.1 = i) (hj : residue n d.2 = j)
    (x) (hx : x ∈ T.cell j i) {h} (wh : x ∈ (T.rows i).X.twist.weight h)
    (w : ℤ) (eq : PowerSectors.total n (first d) (second n d) h = w) :
    insertRow T d hi hj x ∈ C.grading w := by
  rw [insert_eq T d hi hj x hx]
  subst i j
  exact H.grade d ⟨x,hx⟩ h wh w eq

#print axioms neutral_exists
#print axioms OnRoom.placed_grade
end MonsterRoute.Oscillators
end
