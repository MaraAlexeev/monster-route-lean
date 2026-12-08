import Std

/-!
A shortest cyclic-orbifold route to a finite symmetry group.
Part I is elementary arithmetic. Part II is a conditional theorem.
The fields of Inputs below are mathematical obligations, not proved imports.
Objects in T represent isomorphism classes. No particular VOA library is assumed.
-/
namespace Route

-- Kac labels for an interior point of the E8 alcove, including affine label a₀.
structure Labels where
  a₀ : Nat
  a₁ : Nat
  a₂ : Nat
  a₃ : Nat
  a₄ : Nat
  a₅ : Nat
  a₆ : Nat
  a₇ : Nat
  a₈ : Nat
  positive : 0 < a₀ ∧ 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ 0 < a₄ ∧
    0 < a₅ ∧ 0 < a₆ ∧ 0 < a₇ ∧ 0 < a₈

def period (a : Labels) := a.a₀ + 2*a.a₁ + 3*a.a₂ + 4*a.a₃ + 6*a.a₄ +
  5*a.a₅ + 4*a.a₆ + 3*a.a₇ + 2*a.a₈

def principal : Labels := ⟨1,1,1,1,1,1,1,1,1,by decide⟩

theorem regular_bound (a : Labels) : 30 ≤ period a ∧ (period a = 30 ↔ a = principal) := by
  cases a with
  | mk a b c d e f g h i hp =>
    simp only [period, principal, Labels.mk.injEq]
    omega

-- For the order-30 diagonal shift the ordinary type-zero test reads
-- 2*30 divides m times the squared length of the Weyl vector.
def normRho : Nat := 0^2+1^2+2^2+3^2+4^2+5^2+6^2+23^2
def levelMatches (m : Nat) := (2 * period principal) ∣ m * normRho

theorem obstruction (m : Nat) : levelMatches m ↔ 3 ∣ m := by
  change 60 ∣ m * 620 ↔ 3 ∣ m
  omega

theorem first_matching : levelMatches 3 ∧ ∀ m, 0 < m → levelMatches m → 3 ≤ m := by
  refine ⟨(obstruction 3).mpr (by decide), ?_⟩
  intro m hm matchLevel
  have := (obstruction m).mp matchLevel
  omega

-- One cycle of r permuted simple factors has return map of order period a.
theorem cycle_bound {r n : Nat} (hr : 0 < r) (a : Labels)
    (hn : 0 < n) (hd : r * period a ∣ n) :
    30 ≤ n ∧ (n = 30 → r = 1 ∧ a = principal) := by
  obtain ⟨ha,he⟩ := regular_bound a
  have h := Nat.le_of_dvd hn hd
  have h' := Nat.mul_le_mul_left r ha
  constructor
  · omega
  intro h30
  have one : r = 1 := by omega
  rw [one, Nat.one_mul] at h
  exact ⟨one,he.mp (by omega)⟩

-- A route records its orders in chronological order.
inductive Path {T : Type} (step : T → Nat → T → Prop) : T → List Nat → T → Prop
  | nil (x) : Path step x [] x
  | cons {x y z n ns} : step x n y → Path step y ns z → Path step x (n::ns) z

-- The meanings of these predicates are supplied by the intended interpretation.
-- semisimple = nonzero semisimple weight-one algebra; quiet = zero currents.
structure World (T : Type) where
  start : Nat → T
  leech : T
  moon : T
  charge : T → Nat
  semisimple : T → Prop
  quiet : T → Prop
  finiteSym : T → Prop
  hasMonster : T → Prop
  step : T → Nat → T → Prop

variable {T : Type}

-- Every field below is an explicit hypothesis of the route proof.
structure Inputs (w : World T) : Prop where
  charge_start : ∀ m, w.charge (w.start m) = 8*m
  preserve : ∀ {x n y}, w.step x n y → w.charge y = w.charge x
  nontrivial : ∀ {x n y}, w.step x n y → 2 ≤ n
  small : ∀ x, w.charge x = 8 ∨ w.charge x = 16 → ¬ w.finiteSym x
  finite_quiet : ∀ x, w.charge x = 24 → w.finiteSym x → w.quiet x
  split24 : ∀ x, w.charge x = 24 → w.semisimple x ∨ x = w.leech ∨ w.quiet x
  start_ss : w.semisimple (w.start 3)
  ss_nonzero : ∀ x, w.semisimple x → ¬ w.quiet x
  leech_nonzero : ¬ w.quiet w.leech
  fixed_survives : ∀ {x n y}, w.semisimple x → w.step x n y → ¬ w.quiet y
  leech_zero : ∀ {n y}, w.step w.leech n y → w.quiet y → y = w.moon
  moon_next : ∀ {n y}, w.step w.moon n y → y = w.leech ∨ y = w.moon
  shift : w.step (w.start 3) (period principal) w.leech
  inversion : w.step w.leech 2 w.moon
  -- Restriction to one permutation cycle gives a regular E8 return map.
  return_labels : ∀ {n}, w.step (w.start 3) n w.leech →
    ∃ r : Nat, ∃ a : Labels, 0 < r ∧ r * period a ∣ n
  identification : w.finiteSym w.moon ∧ w.hasMonster w.moon

variable {w : World T}

theorem Path.charge_eq (h : Inputs w) {x y ns} (p : Path w.step x ns y) :
    w.charge y = w.charge x := by
  induction p with
  | nil => rfl
  | cons e _ ih => exact ih.trans (h.preserve e)

-- At charge 24 the only reachable quiet endpoint is Moonshine.
theorem quiet_endpoint (h : Inputs w) {x y ns} (p : Path w.step x ns y)
    (cx : w.charge x = 24) (inv : w.quiet x → x = w.moon) :
    w.quiet y → y = w.moon := by
  induction p with
  | nil => exact inv
  | @cons x z y n ns e _ ih =>
    apply ih ((h.preserve e).trans cx)
    intro qz
    rcases h.split24 x cx with ss | le | qx
    · exact (h.fixed_survives ss e qz).elim
    · subst x; exact h.leech_zero e qz
    · rw [inv qx] at e
      rcases h.moon_next e with l | m
      · subst z; exact (h.leech_nonzero qz).elim
      · exact m

theorem fewest_copies (h : Inputs w) {m y ns} (pos : 0 < m)
    (p : Path w.step (w.start m) ns y) (f : w.finiteSym y) : 3 ≤ m := by
  have eq := (p.charge_eq h).trans (h.charge_start m)
  have ne : ¬ (w.charge y = 8 ∨ w.charge y = 16) := fun h' => h.small y h' f
  omega

theorem at_three (h : Inputs w) {y ns}
    (p : Path w.step (w.start 3) ns y) (f : w.finiteSym y) :
    y = w.moon ∧ w.hasMonster y ∧ 2 ≤ ns.length := by
  have c : w.charge (w.start 3) = 24 := h.charge_start 3
  have q := h.finite_quiet y ((p.charge_eq h).trans c) f
  have eq := quiet_endpoint h p c (fun v => (h.ss_nonzero _ h.start_ss v).elim) q
  refine ⟨eq, eq.symm ▸ h.identification.2, ?_⟩
  cases p with
  | nil => exact (h.ss_nonzero _ h.start_ss q).elim
  | cons e tail =>
    cases tail with
    | nil => exact (h.fixed_survives h.start_ss e q).elim
    | cons => simp

theorem shortest_middle (h : Inputs w) {n b x y}
    (a : w.step (w.start 3) n x) (d : w.step x b y) (f : w.finiteSym y) :
    x = w.leech ∧ 30 ≤ n ∧ 2 ≤ b := by
  have c : w.charge x = 24 := (h.preserve a).trans (h.charge_start 3)
  have q := h.finite_quiet y ((h.preserve d).trans c) f
  have le : x = w.leech := by
    rcases h.split24 x c with ss | le | qx
    · exact (h.fixed_survives ss d q).elim
    · exact le
    · exact (h.fixed_survives h.start_ss a qx).elim
  subst x
  obtain ⟨r,l,hr,hd⟩ := h.return_labels a
  exact ⟨rfl, (cycle_bound hr l (by have := h.nontrivial a; omega) hd).1, h.nontrivial d⟩

-- Any route from a nonquiet charge-24 starting point to zero currents
-- contains a step out of Leech into Moonshine. The prefix need not be shortest.
theorem crossing (h : Inputs w) {x y ns} (p : Path w.step x ns y)
    (cx : w.charge x = 24) (nx : ¬ w.quiet x) (qy : w.quiet y) :
    ∃ before n after, ns = before ++ n :: after ∧
      Path w.step x before w.leech ∧ w.step w.leech n w.moon ∧
      Path w.step w.moon after y := by
  classical
  induction p with
  | nil => exact (nx qy).elim
  | @cons x z y n ns e tail ih =>
    by_cases q : w.quiet z
    · have le : x = w.leech := by
        rcases h.split24 x cx with ss | le | qx
        · exact (h.fixed_survives ss e q).elim
        · exact le
        · exact (nx qx).elim
      subst x
      have mo := h.leech_zero e q
      subst z
      exact ⟨[], n, ns, rfl, .nil _, e, tail⟩
    · obtain ⟨bs,b,rest,eq,p₁,eb,p₂⟩ := ih ((h.preserve e).trans cx) q qy
      exact ⟨n::bs,b,rest,by rw [eq]; rfl,.cons e p₁,eb,p₂⟩

-- Existence and the successive minima, with no assumption of global FLM uniqueness.
theorem shortest_route (w : World T) (h : Inputs w) :
    (Path w.step (w.start 3) [30,2] w.moon ∧ w.finiteSym w.moon) ∧
    (∀ m ns y, 0 < m → Path w.step (w.start m) ns y → w.finiteSym y → 3 ≤ m) ∧
    (∀ ns y, Path w.step (w.start 3) ns y → w.finiteSym y →
      y = w.moon ∧ w.hasMonster y ∧ 2 ≤ ns.length) ∧
    (∀ n b x y, w.step (w.start 3) n x → w.step x b y → w.finiteSym y →
      x = w.leech ∧ 30 ≤ n ∧ 2 ≤ b) :=
  ⟨⟨.cons h.shift (.cons h.inversion (.nil _)),h.identification.1⟩,
    fun _ _ _ => fewest_copies h, fun _ _ => at_three h, fun _ _ _ _ => shortest_middle h⟩

#print axioms regular_bound
#print axioms obstruction
#print axioms first_matching
#print axioms cycle_bound
#print axioms crossing
#print axioms shortest_route
end Route
