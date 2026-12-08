import Recognition
import StartSemisimple
import SimpleRoots

/-! Unconditional lower bounds for reaching Moonshine itself. The final
theorem states precisely the larger class of steps in which the exhibited
two-step chain realizes the minimum. The original all-finite-endpoints
optimization still needs the classification and admissibility results. -/
namespace MonsterRoute
open VOA VOA.Moonshine VOA.Moonshine.AutMonster

/-- Paths on actual VOAs, with no need to choose representatives. -/
inductive Chain (allow : Allowed) : Obj → List ℕ → Obj → Prop where
  | nil (X) : Chain allow X [] X
  | cons {X Y Z n ns} : Step allow X n Y → Chain allow Y ns Z → Chain allow X (n::ns) Z

variable {allow : Allowed} {X Y Z : Obj} {n : ℕ} {ns : List ℕ}

theorem chain_charge (path : Chain allow X ns Y) (nz : Y.V.vacuum ≠ 0) :
    X.V.vacuum ≠ 0 ∧ Y.V.centralCharge = X.V.centralCharge := by
  induction path with
  | nil => exact ⟨nz,rfl⟩
  | cons step _ ih =>
    obtain ⟨g,_,_,_,e,_⟩ := step
    obtain ⟨ne,eq⟩ := ih nz
    refine ⟨?_,eq.trans (preserve e ne)⟩
    intro h
    apply ne
    rw [← e.hom.map_vacuum,show (orbifoldVOA (Subgroup.zpowers g)).vacuum = 0 from Subtype.ext h,map_zero]

theorem quiet_distance (path : Chain allow (pack (start 3)) ns Y) (q : Y.quiet) :
    2 ≤ ns.length := by
  cases path with
  | nil =>
    exact False.elim (lattice_current _ _ _ (by rw [e8_power_rank]; decide)
      (show (start 3).grading 1 = ⊥ from q))
  | cons s rest =>
    cases rest with
    | nil =>
      obtain ⟨g,_,pos,_,e,_⟩ := s
      exact False.elim (no_direct_quiet pos e q)
    | cons => simp

theorem middle_restriction {a b : ℕ} (s : Step allow (pack (start 3)) a X)
    (t : Step allow X b Y) (q : Y.quiet) :
    ¬ X.quiet ∧ ¬ LieAlgebra.IsSemisimple ℂ (X.V.grading 1) := by
  obtain ⟨g,_,pos,_,e,_⟩ := s
  have ne : ¬ X.quiet := no_direct_quiet pos e
  obtain ⟨k,_,pk,_,j,_⟩ := t
  exact ⟨ne,fun ss => semisimple_survives j pk ss ne q⟩

theorem bounds_to_moon {m : ℕ}
    (path : Chain allow (pack (start m)) ns (pack VnatVOA)) :
    m = 3 ∧ 2 ≤ ns.length := by
  have eq : VnatVOA.centralCharge = (start m).centralCharge :=
    (chain_charge path VnatVOA_vacuum_ne_zero).2
  rw [moon_charge,charge_start] at eq
  have t : 24 = 8*m := by exact_mod_cast eq
  have hm : m = 3 := by omega
  subst m
  exact ⟨rfl,quiet_distance path VnatVOA_grading_one⟩

/-- A deliberately explicit comparison class. Each step must have a
dual symmetry and satisfy CommonOnly. Equivalence to cyclic orbifold
admissibility is neither presumed nor asserted. -/
def sharedSteps : Allowed := fun _ _ _ e => SharedFixed e

theorem distance_to_moon :
    Chain sharedSteps (pack (start 3)) [30,2] (pack VnatVOA) ∧
    ∀ (a : Allowed) (m : ℕ) (orders : List ℕ),
      Chain a (pack (start m)) orders (pack VnatVOA) → m = 3 ∧ 2 ≤ orders.length := by
  refine ⟨.cons (Y := pack leechVOA) ?_ (.cons ?_ (.nil _)),fun _ _ _ p => bounds_to_moon p⟩
  · have ne : principalShift ≠ 1 := by
      intro h
      have t := shift_period
      rw [h,orderOf_one] at t
      contradiction
    exact ⟨principalShift,ne,(show 0 < orderOf principalShift by rw [shift_period]; decide),
      shift_period.symm,Neighbour.shiftEmbedding,shift_shared⟩
  · exact ⟨leechTheta,leechTheta_ne_one,(show 0 < orderOf leechTheta by rw [inversion_period]; decide),
      inversion_period.symm,inversionEmbedding,inversion_shared⟩

/-- A reverse fixed algebra embedding follows from the exact fixed space.
This does not assume that the reversed step is itself admissible. -/
theorem reverse_embedding {A B : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} (e : ExtendsFixed g W) (z : Aut W)
    (fix : ∀ x, z x = x ↔ x ∈ LinearMap.range e.f) :
    Nonempty (ExtendsFixed z V) := by
  have inside : ∀ a, (forgetFixed z).f a ∈ LinearMap.range e.f :=
    fun a => (fix _).mp (a.property _ (Subgroup.mem_zpowers _))
  exact ⟨(forgetFixed g).comp (e.factor (forgetFixed z) inside)⟩

/-- Reduce the outgoing Moonshine question to successors with no
currents. Exact dual fixed spaces are required only for outgoing steps. -/
theorem from_moon_of_quiet {T : Type} (d : Family T (pack VnatVOA))
    (split : Split d)
    (dual : ∀ {y n}, d.step d.moon n y →
      ∃ z : Aut (d.obj y).V, 0 < orderOf z ∧ Nonempty (ExtendsFixed z VnatVOA))
    (quiet : ∀ {y n}, d.step d.moon n y → (d.obj y).quiet → y = d.moon)
    {y n} (s : d.step d.moon n y) : y = d.leech ∨ y = d.moon := by
  have c : d.charge d.moon = 24 := by
    apply Nat.cast_injective (R := ℂ)
    rw [← d.charge_spec,d.endpoint]
    exact moon_charge.trans (by norm_num)
  rcases split y ((step_charge d s).trans c) with ss | l | q
  · obtain ⟨z,pos,⟨e⟩⟩ := dual s
    exact (semisimple_survives e pos ss.1 ss.2 VnatVOA_grading_one).elim
  · exact Or.inl l
  · exact Or.inr (quiet s q)

#print axioms reverse_embedding
#print axioms from_moon_of_quiet
#print axioms distance_to_moon
#print axioms middle_restriction
#check distance_to_moon
#check no_direct_quiet
#check cycle_from_lines
end MonsterRoute
