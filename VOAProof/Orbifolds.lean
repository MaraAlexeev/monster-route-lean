import Classes

/-! A twisted-sector formulation of nontrivial positive type-zero cyclic
orbifolds. The denominator n is used uniformly, including for non-generators.
For composite n, taking *all* integral states of every twist would be wrong.
Every generator uses all integral states. For other powers we require the
entire fixed space of a compatible lift, with rotation normalized in the
sign convention of LeanVOA. The dual grades the products in the target. Comparison with other formulations requires
the cyclic orbifold and fusion theorems. -/
namespace MonsterRoute.Canonical
open VOA
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B} {g : Aut V}

/-- With LeanVOA's support convention the eigenvalue of g^i on a field
is exp(2πik/n) for a supported mode k/n. Acting by that mode shifts
weight by an integer minus k/n. Thus the lift to the i-th power acts
by *negative* rotation. For a generator its invariant space is simply
the integral part. For the other powers specify the lift explicitly. -/
def Selected {n i : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
    (g : Aut V) (T : TwistedModule (g^i) n M) (S : Submodule ℂ M) : Prop :=
  (Nat.Coprime i n → S = ⨆ m : ℤ, T.weight (m:ℂ)) ∧
  (¬ Nat.Coprime i n →
    ∃ r : Module.End ℂ M, r^n = 1 ∧
      (∀ u k x, r (T.YM u k x) = T.YM (g u) k (r x)) ∧
      (∀ w x, x ∈ T.weight w → (r^i) x = Complex.exp (-(2 * Real.pi * Complex.I * w)) • x) ∧
      (∀ x, x ∈ S ↔ r x = x))

/-- A genuine irreducible twisted module. The positive lowest weight and
the entire spectrum are in (1/n)ℤ. At i=1 this enforces type zero.
The equivariant projection identifies the degree-i target eigenspace
with the selected summand of this twist. -/
def Sector (n i : ℕ) (e : ExtendsFixed g W) (z : Aut W) (eigen : ℂ) : Prop :=
  ∃ (M : Type) (_add : AddCommGroup M) (_mod : @Module ℂ M _ _add.toAddCommMonoid)
    (T : TwistedModule (g^i) n M) (p : B →ₗ[ℂ] M),
    (∀ S : Submodule ℂ M, (∀ u j x, x ∈ S → T.YM u j x ∈ S) → S = ⊥ ∨ S = ⊤) ∧
    (∃ a : ℕ, 0 < a ∧ T.weight ((a:ℂ)/n) ≠ ⊥ ∧
      ∀ w, T.weight w ≠ ⊥ → ∃ d : ℕ, w = (a:ℂ)/n + (d:ℂ)/n) ∧
    (∀ u j x, p (W.smul (e.f u) j x) = T.YM u.val ((n:ℤ)*j) (p x)) ∧
    (∀ x, p (z x) = eigen • p x) ∧
    (∀ x, z x = eigen • x → p x = 0 → x = 0) ∧
    (∃ x, z x = eigen • x ∧ p x ≠ 0) ∧
    LinearMap.range p ≤ (⨆ m : ℤ, T.weight (m:ℂ)) ∧
    Selected g T (LinearMap.range p)

def Cyclic (n : ℕ) (e : ExtendsFixed g W) : Prop :=
  1 < n ∧ orderOf g = n ∧
  ∃ (z : Aut W) (ζ : ℂ), IsPrimitiveRoot ζ n ∧ orderOf z = n ∧
    (∀ x, z x = x ↔ x ∈ LinearMap.range e.f) ∧
    ∀ i : ℕ, 0 < i → i < n → Sector n i e z (ζ^i)

/-- Both endpoints must be good. Witnesses may be any representatives
of the two classes. No user-supplied predicate decides which edges exist. -/
def Edge (x : Point) (n : ℕ) (y : Point) : Prop :=
  ∃ X Y, Good X ∧ Good Y ∧ point X = x ∧ point Y = y ∧
    ∃ (g : Aut X.V) (e : ExtendsFixed g Y.V), Cyclic n e

def Step (x : Theory) (n : ℕ) (y : Theory) := Edge x.val n y.val

inductive Path : Point → List ℕ → Point → Prop where
  | nil {x} : Member x → Path x [] x
  | cons {x y z n ns} : Edge x n y → Path y ns z → Path x (n::ns) z

variable {x y w : Point} {n : ℕ} {ns : List ℕ}

theorem Edge.members (s : Edge x n y) : Member x ∧ Member y := by
  obtain ⟨X,Y,a,b,h,k,_⟩ := s
  exact ⟨⟨X,a,h⟩,Y,b,k⟩

theorem Edge.order (s : Edge x n y) : 2 ≤ n := by
  obtain ⟨_,_,_,_,_,_,_,_,c⟩ := s
  exact c.1

theorem Path.members (p : Path x ns y) : Member x ∧ Member y := by
  induction p with
  | nil h => exact ⟨h,h⟩
  | cons e _ ih => exact ⟨e.members.1,ih.2⟩

/-- A concrete reverse embedding follows from the dual symmetry, even
before proving the full inverse orbifold theorem. -/
theorem Cyclic.reverse {e : ExtendsFixed g W} (c : Cyclic n e) :
    ∃ z : Aut W, orderOf z = n ∧ Nonempty (ExtendsFixed z V) := by
  obtain ⟨_,_,z,_,_,ord,fix,_⟩ := c
  have inside : ∀ a, (forgetFixed z).f a ∈ LinearMap.range e.f :=
    fun a => (fix _).mp (a.property _ (Subgroup.mem_zpowers _))
  exact ⟨z,ord,⟨(forgetFixed g).comp (e.factor (forgetFixed z) inside)⟩⟩

/-- Every representative sees the forward fixed algebra. This lemma
transports the consequence needed for lower bounds, without postulating
transport of twisted modules. -/
def Witness (X Y : Obj) (n : ℕ) : Prop :=
  ∃ g : Aut X.V, orderOf g = n ∧ Nonempty (ExtendsFixed g Y.V)

theorem Witness.change {X Y X' Y' : Obj} (s : Witness X Y n)
    (a : Iso X X') (b : Iso Y Y') : Witness X' Y' n := by
  obtain ⟨g,o,⟨e⟩⟩ := s
  obtain ⟨j,h⟩ := a
  obtain ⟨k,_⟩ := b
  exact ⟨j.push h g,(j.push_order h g).trans o,⟨k.comp (e.comp (j.backFixed h g))⟩⟩

theorem Edge.both {X Y : Obj} (s : Edge (point X) n (point Y)) :
    Witness X Y n ∧ Witness Y X n := by
  obtain ⟨U,V,_,_,a,b,g,e,c⟩ := s
  exact ⟨Witness.change (X := U) (Y := V) ⟨g,c.2.1,⟨e⟩⟩ (same.mp a) (same.mp b),
    Witness.change (X := V) (Y := U) c.reverse (same.mp b) (same.mp a)⟩

theorem Edge.conserve {X Y : Obj} (s : Edge (point X) n (point Y))
    (nz : Y.V.vacuum ≠ 0) : Y.V.centralCharge = X.V.centralCharge := by
  obtain ⟨g,_,⟨e⟩⟩ := s.both.1
  exact preserve e nz

/-- Every point, even outside the family, has an ambient representative. -/
theorem representative (x : Point) : ∃ X, point X = x := Quotient.exists_rep x

theorem Path.charge (p : Path x ns y) : ∀ X Y, point X = x → point Y = y →
    Y.V.vacuum ≠ 0 → Y.V.centralCharge = X.V.centralCharge := by
  induction p with
  | nil =>
    intro X Y a b nz
    exact ((same.mp (a.trans b.symm)).charge nz).symm
  | cons e rest ih =>
    intro X Y a b nz
    obtain ⟨Z,hz,t⟩ := e.members.2
    rw [← a,← t] at e

    exact (ih Z Y t b nz).trans (e.conserve hz.1)

#print axioms Edge.both
#print axioms Path.charge
end MonsterRoute.Canonical
