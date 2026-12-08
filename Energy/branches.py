"""Emit small independent kernel checks and a proof joining all branches."""

from functools import lru_cache
from pathlib import Path
import sys
from check import orders, units

parts = []


@lru_cache(None)
def count(lo, left):
    if left == 0:
        return 1
    return sum(count(d, left-len(units[d])) for d in orders
               if d >= lo and len(units[d]) <= left)


def emit(ds, lo, left):
    name = 'part_' + '_'.join(map(str, ds)) if ds else 'rootCheck'
    lines = []
    todo = count(lo, left)
    cost = todo
    for d in orders:
        if todo <= 550:
            break
        if d < lo or len(units[d]) > left:
            continue
        rest = left - len(units[d])
        n = count(d, rest)
        todo -= n
        if n > 550:
            cost -= n
        child = 'exact ' + emit(ds+[d], d, rest) if n > 550 else 'exact ⟨by decide +kernel⟩'
        lines.extend([f'  apply splitHead {d} (by decide +kernel)', f'  · {child}'])
    proof = [f'theorem {name} : Checked {24-len(ds)} {lo} {left} {ds} := by']
    if lines:
        proof.extend(['  apply branch (by decide)', *lines])
    if ds == [2]:
        proof.insert(0, ODD.rstrip()+'\n')
        proof.append('  exact oddTail _ (by decide +kernel)')
    else:
        proof.append('  exact ⟨by decide +kernel⟩')
    parts.append((cost, '\n'.join(proof)))
    return name


ODD = """/-- Above order two every available block has even degree. Avoid
traversing a large subtree with odd remaining dimension and no leaves. -/
private theorem evenPool :
    pool.all (fun d => decide (2 < d → width d % 2 = 0)) = true := by
  decide +kernel

private theorem oddTree (fuel lo left : ℕ) (ds : List ℕ)
    (large : 2 < lo) (odd : left % 2 = 1) (time : left ≤ fuel) : tree fuel lo left ds = true := by
  have nz : left ≠ 0 := by omega
  induction fuel generalizing lo left ds with
  | zero => omega
  | succ fuel ih =>
    have z : (left == 0) = false := by simp [nz]
    simp only [tree,z,Bool.false_eq_true,↓reduceIte]
    apply List.all_eq_true.mpr
    intro d hd
    obtain ⟨m,p⟩ := List.mem_filter.mp hd
    simp at p
    have h := of_decide_eq_true (List.all_eq_true.mp evenPool d m)
    have e := h (by omega)
    have w := width_positive (d := d) (by omega)
    apply ih <;> omega

private theorem oddTail (xs : List ℕ)
    (valid : xs.all (fun d => decide (2 < d ∧ width d ≤ 23 ∧ width d % 2 = 0)) = true) :
    Forest 22 23 [2] xs := by
  refine ⟨List.all_eq_true.mpr ?_⟩
  intro d hd
  have h := of_decide_eq_true (List.all_eq_true.mp valid d hd)
  have w := width_positive (d := d) (by omega)
  apply oddTree <;> omega
"""

HEADER = """import SpectrumTree

/-! Exhaustive check by reduction in the Lean kernel. The two
propositions keep comparisons between branch indices separate from
evaluation of the search itself. Energy/branches.py generates the
partition. The kernel checks both coverage and every leaf. -/
namespace MonsterRoute.Canonical.Quartic.Enumeration

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 80000000

structure Checked (fuel lo left : ℕ) (ds : List ℕ) : Prop where
  proof : tree fuel lo left ds = true

structure Forest (fuel left : ℕ) (ds xs : List ℕ) : Prop where
  proof : xs.all (fun d => tree fuel d (left-width d) (ds ++ [d])) = true

theorem branch {fuel lo left : ℕ} {ds : List ℕ} (pos : left ≠ 0)
    (h : Forest fuel left ds (choices lo left)) : Checked (fuel+1) lo left ds :=
  ⟨by simpa [tree,pos] using h.proof⟩

theorem splitHead (d : ℕ) {fuel left : ℕ} {ds xs : List ℕ}
    (head : xs.head? = some d)
    (a : Checked fuel d (left-width d) (ds ++ [d]))
    (b : Forest fuel left ds xs.tail) : Forest fuel left ds xs := by
  cases xs with
  | nil => simp at head
  | cons x xs =>
    simp at head
    subst x
    exact ⟨by simpa [a.proof] using b.proof⟩
"""
OPTIONS = """namespace MonsterRoute.Canonical.Quartic.Enumeration

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 80000000
"""

def write(folder):
    emit([], 2, 24)
    groups = [[]]
    size = 0
    for cost, proof in parts:
        if size and size + cost > 2100:
            groups.append([])
            size = 0
        groups[-1].append(proof)
        size += cost
    previous = None
    for i, group in enumerate(groups):
        last = i+1 == len(groups)
        name = 'AllSpectra' if last else f'Spectra{i+1:02}'
        start = f'import {previous}\n\n{OPTIONS}' if previous else HEADER
        end = 'end MonsterRoute.Canonical.Quartic.Enumeration'
        if last:
            end += """

namespace MonsterRoute.Canonical.Quartic

theorem exhausted : tree 24 2 24 [] = true := Enumeration.rootCheck.proof

#print axioms exhausted
end MonsterRoute.Canonical.Quartic"""
        (folder / (name+'.lean')).write_text('\n\n'.join([start.rstrip(), *group, end])+'\n')
        previous = name


if __name__ == '__main__':
    write(Path(sys.argv[1]))
