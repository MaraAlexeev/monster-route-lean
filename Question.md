# Does minimizing a cyclic orbifold construction single out Moonshine?

> This note records the original question. For the completed proof, see the [final theorem](QuietChecks/MonsterGoal.lean) and [verification guide](QuietChecks/Replay.md).

**A question for expert review** · 8 December 2026 · [Current paper proof](PaperProof.md) · [Proof overview](README.md) · [Comparison with the literature](Comparison.md)

The motivation was Conway's question about why the Monster exists. An OpenAI agent proposed this extremal formulation before the Lean work began, with the classical construction already in view. The mathematical issue is how much of that construction is forced once one specifies the starting family, the legal operations and a stopping condition.

**The most useful criticism would be a reason to change one of those rules.** In particular, does the formal definition admit every competing cyclic construction that a specialist would count? And how much of the result survives if one drops the preference for small symmetry orders?

## The problem without the proposed answer

Work over $\mathbb C$. Begin with the lattice vertex operator algebra $V_{E_8^{\oplus m}}$ for any positive integer $m$. At each step make a nontrivial positive, type-zero cyclic orbifold move as specified below. A route is finite, may have length zero and may revisit a theory. It succeeds if the **full conformal automorphism group of the final VOA is finite**. Even a trivial group would qualify.

1. Minimize $m$ among all successes. At that minimum, minimize the number of moves.
2. Among these shortest routes, can one route simultaneously minimize the order of the symmetry at **every** step? If so, do all routes attaining those minima end at the same conformal isomorphism class? What is its automorphism group?
3. **The detour question.** Keep only the minimum $m$. Can *any* successful route, of any length and any orders, reach another isomorphism class?

The order comparison is componentwise. For example, hypothetical order lists $(3,8)$ and $(4,5)$ would be incomparable. A least list need not exist a priori. No bound on symmetry orders enters the search.

## Why these rules are worth questioning

* **Starting point.** Among positive-definite even unimodular lattices of positive rank, the least rank is eight and [the lattice there is unique](https://people.math.harvard.edu/~elkies/Misc/E8.pdf). Copies give a natural family with central charge $8m$, preserved by every move. This makes the first minimum a question about central charge. The restriction to powers of one lattice matters. Allow the Leech lattice itself as a starting object and a single involution already reaches Moonshine.
* **Operation.** A cyclic orbifold lets one rebuild from a single finite-order symmetry while keeping its fixed algebra. It makes sense to ask what this operation alone can reach. Noncyclic gaugings, arbitrary extensions and changes of central charge lie outside the question.
* **Stopping rule.** Finiteness imposes no preferred group, order, simplicity or character. A substantive [current obstruction](VOAProof/FiniteQuiet.lean) shows that finite symmetry forces the weight-one space to vanish under the project's hypotheses.
* **Cost.** Minimizing the symmetry orders is the most debatable choice. It measures the periods of the moves. A reason to pursue question 3 is that a positive answer would make the destination independent of *both* cost choices after fixing $m$.

## What Lean already forces

The optimum is realized by

$$
V_{E_8^{\oplus 3}} \xrightarrow{30} V_\Lambda \xrightarrow{2} V^\natural ,
$$

where $\Lambda$ is the Leech lattice. The labels are exact automorphism orders. Here is how the conclusions change as restrictions are removed.

| Routes under consideration | Checked conclusion | Lean source |
|---|---|---|
| All positive copy counts and all lengths | The least copy count is three. At three copies the least length is two. The displayed route exists. | [`sharp_route`](VOAProof/OptimalRoute.lean#L31) |
| All successful two-step routes from three copies | The middle VOA is Leech. The orders satisfy $a\ge30$ and $b\ge2$ simultaneously. | [`optimal_pair`](VOAProof/OptimalRoute.lean) |
| Same, with $b=2$ and unrestricted $a$ | The endpoint is Moonshine, up to conformal isomorphism. The automorphisms themselves need not be uniquely specified by this conclusion. | [`optimal_destination`](VOAProof/InversionUnique.lean#L35) |
| **Every** successful route from three copies | The last theory with a nonzero weight-one space is Leech. The endpoint has the Moonshine character, including dimension 196884 in weight two. | [`forced_leech`](VOAProof/CanonicalRoute.lean#L310) and [`endpoint_character`](VOAProof/CanonicalRoute.lean#L167) |

Two features make the result less sensitive to the formulation.

* The bound $b\ge 2$ follows immediately from excluding trivial moves. The bound $a\ge 30$ has real content. [The first-order theorem](VOAProof/UnrestrictedOrder.lean) allows any finite-order automorphism, including permutations of the three factors. It only needs a conformal embedding of its fixed algebra into the Leech theory. Since both bounds are attained together, any cost strictly increasing in each order, such as their sum or product, picks the same pair among shortest successes.
* Even if one rejects order minimization altogether, a successful route from three copies must pass through Leech. The proof [recovers the charge lattice and its shortest shell](VOAProof/ChargeLattice.lean) from the algebra at that stage. A different multiplication with the same character at the endpoint would still be a genuine competitor.

**Question 3 remains conditional in Lean at the revision reviewed here.** A second finite destination reached in two steps with $b>2$, for example, would refute question 3 while leaving all four rows intact.

## The precise move to audit

[`Point`, `Good` and `FinSym`](VOAProof/Classes.lean) use conformal isomorphism classes, nonzero strongly rational holomorphic complex VOAs in [LeanVOA v1.1](https://github.com/Fedor-Popov/Lean_VOA/tree/v1.1), and finiteness of the actual automorphism group. Isomorphism preserves the vacuum, conformal vector and every mode product. Both endpoints of every edge must qualify. There is no catalogue of allowed examples.

The [edge definition](VOAProof/Orbifolds.lean#L20) unfolds into three requirements for a move $V\to W$ of order $n>1$.

1. Choose automorphisms $g$ of $V$ and $z$ of $W$, each of exact order $n$, and a conformal embedding of $U=V^g$ onto $W^z$.
2. Choose a primitive $n$th root $\zeta$. For each $0<i<n$ supply an irreducible $g^i$-twisted $V$-module $T_i$ with a positive lowest weight in $\frac{1}{n}\mathbb Z$ and spectrum on that grid.
3. Identify the nonzero $\zeta^i$-eigenspace of $z$ with the following integral-weight subspace of $T_i$, respecting the full $U$-action.

For $\gcd(i,n)=1$ take **all** integral weights. Otherwise take the full invariant space of a lift $r$ on $T_i$ implementing $g$, with $r^n=1$ and $r^i=e^{-2\pi i L_0}$. The sign follows the library's fractional mode convention. The destination already carries a VOA product. The definition does not assume a simultaneous system of intertwiners on every twisted sector, or a reverse edge.

**A concrete test is order six.** For $i=2$, an integral-weight vector has $r^2=1$ on it, which permits either sign for $r$. Choosing every integral-weight vector could include the wrong summand. A reviewer can check the lift choices for $i=2,3,4$ against the conventional sector labels and ask whether they work with one choice of the dual generator.

There are two different obligations in comparing this rule with [van Ekeren, Möller and Scheithauer, §5](https://arxiv.org/pdf/1507.08142#page=20).

* **Coverage.** Does every intended standard move give an edge, or at least satisfy the weaker fixed-algebra conditions used for a particular lower bound? Omitting competitors could make a minimum artificially high.
* **Realization.** Does an edge yield the standard destination up to conformal isomorphism? For attainment alone one can check the two displayed constructions directly. For general recognition the [primitive-sector argument](Comparison.md) explains why a single matching generator sector can suffice.

A full formal equivalence of conventions is outstanding. An objection to a particular lift rule should be traced to the conclusions that actually use it.

## What would further work add?

The forward construction has substantial precedent. Compare [Chigira, Lam and Miyamoto, Theorem 1.1](https://arxiv.org/pdf/2104.03098#page=2) for the Weyl-vector route to Leech and the classical Frenkel–Lepowsky–Meurman inversion construction of Moonshine. Producing that example alone cannot exclude a shorter competitor or a different destination.

There is also a serious literature argument for the detour question. [Möller and Rayhaun, Remark 5.18](https://arxiv.org/pdf/2410.18166#page=45) explain why a hypothetical second Moonshine-like theory would lie outside the familiar cyclic orbifold component. Relevant inputs include [Carnahan, Theorem 4.5](https://arxiv.org/pdf/1707.02954#page=10) and the Fricke argument in [Paquette, Persson and Volpato, Theorem 1 and §7](https://arxiv.org/pdf/1701.05169#page=14), where the authors describe the VOA argument as a sketch. [Comparison.md](Comparison.md) spells out the proposed transfers. We make no priority claim here.

Thus the case for continuing depends on the aim.

* **For an explanation of inevitability**, decide whether powers of $E_8$ and cyclic moves are independently compelling. The sharp theorem answers a precise extremal question. Even a positive answer for all detours would leave open the possibility of an unreachable theory with the same character.
* **For a paper proof**, the highest-value review is to check the passage between conventions and the exact hypotheses of the Leech and Fricke comparisons. An existing theorem covering those passages would materially shorten the argument.
* **For a self-contained machine proof of the route result**, the central task is recognition with multiplication. The first possible departure from Moonshine after the last Leech stage must be a current-free successor of Leech or of Moonshine. [`FurtherNeighbors`](VOAProof/InversionUnique.lean#L64) isolates sufficient local statements. [ChargedSectors.md](ChargedSectors.md) tracks the attempt to construct compatible products. A proof of the local statements by another method would serve equally well.

## Reading the actual Lean claim

The reference for this review is [`9e89815`](https://github.com/MaraAlexeev/monster-route-lean/tree/9e8981561cc03a7fdf9552eff97c7569325017f0). See the [current proof status](README.md#what-still-needs-proof) for subsequent changes. The early [`Route.lean`](Route.lean) is a conditional outline with configurable predicates. The current [`MonsterRoute.Canonical.Goal`](VOAProof/CanonicalRoute.lean#L424) fixes the graph.

```lean
def Goal (G : Type) [Group G] : Prop :=
  (Path (startAt 3) [30,2] moonPoint ∧ FinSym moonPoint) ∧
  (∀ m ns y, 0 < m → Path (startAt m) ns y → FinSym y → 3 ≤ m) ∧
  (∀ ns y, Path (startAt 3) ns y → FinSym y →
    y = moonPoint ∧ HasGroup y G ∧ 2 ≤ ns.length) ∧
  (∀ a b x y, Edge (startAt 3) a x → Edge x b y → FinSym y →
    x = leechPoint ∧ 30 ≤ a ∧ 2 ≤ b)
```

Read the four conjuncts as attainment, the copy bound, the **all-routes** claim including group identification and length, and the two-step bounds with forced intermediate. `Goal` defines a proposition. Its third conjunct is stronger than uniqueness at the optimum.

The [verification record](VOAProof/verification.txt) distinguishes `sharp_destination` from `full_of_neighbors`. The latter takes both `FurtherNeighbors` and an isomorphism between $G$ and $\mathrm{Aut}(V^\natural)$. Explicit premises remain even when `#print axioms` lists only standard foundations. The [group comparison](VOAProof/Bridge/WithGeneration.lean) and [separate CFSG import](VOAProof/WithCFSG.lean) address the named rational Monster model. At the reference revision the final local check of that import was outstanding.

<details>
<summary>Reproducible Lean check with the destination and winning numbers omitted from the questions</summary>

The definitions through `detours_give_nothing_new` let a reader inspect the optimization independently of the proposed answer. The proof below them uses the repository results. `answer` proves a unique optimal destination. `detour_translation` proves an equivalence to the endpoint part of the remaining question. It leaves that question unresolved.

This standalone check was run locally with the project's compiled imports. To repeat it, copy the block to `QuestionCheck.lean` and run `lean QuestionCheck.lean` in the [project build environment](README.md#reproduce) with the directory containing `InversionUnique.olean` on `LEAN_PATH`. The three axiom reports list `propext`, `Classical.choice` and `Quot.sound`.

```lean
import InversionUnique

/- A check of the question, separate from the research tree.
Read the definitions through unique_best_destination before the proof.
The imported results are used in the proof. This is a reformulation,
not an independent proof of those results. -/

namespace MonsterRoute.Canonical.QuestionCheck

/-- Compare the symmetry orders at corresponding steps of equal-length routes. -/
def noLarger : List Nat → List Nat → Prop
  | [], [] => True
  | a :: as, b :: bs => a ≤ b ∧ noLarger as bs
  | _, _ => False

/-- Use the project's starting family and allowed moves. Any finite
automorphism group qualifies. The route can have any finite length. -/
def succeeds (m : Nat) (steps : List Nat) (y : Point) : Prop :=
  0 < m ∧ Path (startAt m) steps y ∧ FinSym y

/-- First minimize copies, then steps, then require the order at every
step to be as small as possible simultaneously. Such a winner need
not exist in an arbitrary problem with competing objectives. -/
def best (y : Point) : Prop :=
  ∃ m steps, succeeds m steps y ∧
    (∀ k t z, succeeds k t z → m ≤ k) ∧
    (∀ t z, succeeds m t z → steps.length ≤ t.length) ∧
    (∀ t z, succeeds m t z → steps.length = t.length → noLarger steps t)

/-- Does this rule pick out exactly one destination up to conformal isomorphism? -/
def unique_best_destination : Prop := ∃! y : Point, best y

/-- A stronger question. At the minimum number of copies, is every
successful destination also obtainable by an optimal route?
Here there is no restriction on the length or orders of the given route. -/
def detours_give_nothing_new : Prop :=
  ∀ m steps y, succeeds m steps y →
    (∀ k t z, succeeds k t z → m ≤ k) → best y

-- Only below this line do we identify the answer or use numerical bounds.

private theorem two_entries (t : List Nat) (h : t.length = 2) :
    ∃ a b, t = [a,b] := by
  match t with
  | [a,b] => exact ⟨a,b,rfl⟩
  | [] | [_] | _ :: _ :: _ :: _ => simp at h

private theorem bounds {a b : Nat} {y : Point}
    (h : succeeds 3 [a,b] y) : 30 ≤ a ∧ 2 ≤ b := by
  cases h.2.1 with
  | cons s p =>
    cases p with
    | cons t r =>
      cases r with
      | nil => exact (optimal_pair s t h.2.2).2

theorem identify (y : Point) : best y ↔ y = moonPoint := by
  have exampleRoute : succeeds 3 [30,2] moonPoint :=
    ⟨by decide, sharp_route.1, moon_finite⟩
  constructor
  · rintro ⟨m,t,h,copies,steps,orders⟩
    have em := Nat.le_antisymm (copies _ _ _ exampleRoute)
      (copies_bound h.1 h.2.1 h.2.2)
    subst m
    have len : t.length = 2 := Nat.le_antisymm (steps _ _ exampleRoute)
      (minimum_length_bound h.2.1 h.2.2)
    obtain ⟨a,b,rfl⟩ := two_entries t len
    have small : a ≤ 30 ∧ b ≤ 2 ∧ True := orders _ _ exampleRoute rfl
    have large := bounds h
    have ea := Nat.le_antisymm small.1 large.1
    have eb := Nat.le_antisymm small.2.1 large.2
    subst a
    subst b
    exact (sharp_destination y).mp h.2
  · rintro rfl
    refine ⟨3,[30,2],exampleRoute,?_,?_,?_⟩
    · exact fun _ _ _ h => copies_bound h.1 h.2.1 h.2.2
    · exact fun _ _ h => minimum_length_bound h.2.1 h.2.2
    · intro t z h len
      obtain ⟨a,b,rfl⟩ := two_entries t len.symm
      exact ⟨(bounds h).1,(bounds h).2,trivial⟩

theorem answer : unique_best_destination :=
  ⟨moonPoint, (identify _).mpr rfl, fun y hy => (identify y).mp hy⟩

/-- A translation of the open endpoint question. This proves the
equivalence only. The separate group identification is outside it. -/
theorem detour_translation : detours_give_nothing_new ↔
    ∀ t y, Path (startAt 3) t y → FinSym y → y = moonPoint := by
  constructor
  · intro h t y p f
    apply (identify y).mp
    exact h 3 t y ⟨by decide,p,f⟩ (fun _ _ _ s => copies_bound s.1 s.2.1 s.2.2)
  · intro h m t y s minimal
    have ex : succeeds 3 [30,2] moonPoint :=
      ⟨by decide, sharp_route.1, moon_finite⟩
    have em := Nat.le_antisymm (minimal _ _ _ ex)
      (copies_bound s.1 s.2.1 s.2.2)
    subst m
    exact (identify y).mpr (h t y s.2.1 s.2.2)

#print best
#print unique_best_destination
#check identify
#print axioms identify
#print axioms answer
#print detours_give_nothing_new
#check detour_translation
#print axioms detour_translation
end MonsterRoute.Canonical.QuestionCheck
```

</details>
