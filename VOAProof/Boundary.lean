import MoonshineStep

/-! Why the seven statements cannot be theorems for an arbitrary Family.
These examples diagnose the interface only. They are never used to prove
a minimum or to define the intended universe of orbifolds. -/
noncomputable section
namespace MonsterRoute.Boundary
open VOA VOA.Moonshine VOA.Moonshine.AutMonster VOA.LatGen VOA.CartanLattices

inductive Index where
  | initial (n : ℕ)
  | leechPoint
  | endpoint
  | duplicate

def objects : Index → Obj
  | .initial n => pack (start n)
  | .leechPoint => pack leechVOA
  | .endpoint | .duplicate => pack VnatVOA

def charges : Index → ℕ
  | .initial n => 8*n
  | _ => 24

def exampleFamily (allow : Allowed) : Family Index (pack VnatVOA) where
  obj := objects
  vacuum := by
    intro x
    cases x with
    | initial n => exact state_ne (copies e8 n) one_ne_zero 0
    | leechPoint => exact state_ne leech one_ne_zero 0
    | endpoint | duplicate => exact VnatVOA_vacuum_ne_zero
  charge := charges
  charge_spec := by
    intro x
    cases x with
    | initial n => exact charge_start n
    | leechPoint => simpa [objects,pack,charges] using leechVOA_centralCharge
    | endpoint | duplicate => simpa [objects,pack,charges] using moon_charge
  init := Index.initial
  leech := .leechPoint
  moon := .endpoint
  initial := fun _ => rfl
  lattice := rfl
  endpoint := rfl
  allowed := allow

theorem no_universal_frontier :
    ¬ ∀ d : Family Index (pack VnatVOA), Frontier d inversionEmbedding := by
  intro h
  exact (h (exampleFamily (fun _ _ _ _ => False))).inversionAdmissible

/-- Even for a predicate recognizing inversion, an index equality needs
a faithful choice of representatives. The two labels denote the same VOA. -/
theorem duplicate_obstruction (allow : Allowed)
    (adm : allow (pack leechVOA) (pack VnatVOA) leechTheta inversionEmbedding) :
    ¬ Frontier (exampleFamily allow) inversionEmbedding := by
  intro h
  have s : (exampleFamily allow).step .leechPoint 2 .duplicate :=
    ⟨leechTheta,leechTheta_ne_one,(show 0 < orderOf leechTheta by rw [inversion_period]; decide),inversion_period.symm,
      inversionEmbedding,adm⟩
  have e : Index.duplicate = Index.endpoint := h.fromLeech s VnatVOA_grading_one
  cases e

#print axioms no_universal_frontier
#print axioms duplicate_obstruction
end MonsterRoute.Boundary
