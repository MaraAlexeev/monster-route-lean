import Std

/-!
Root exclusion in the explicit shift lattice, in integer coordinates.
Each block is a list t = 2x. Membership in E8 requires constant parity and
sum t divisible by four. We scale the shifted coordinates by 60, so a root
would have sum of squares 7200. No VOA or classification hypothesis is used.
-/
namespace Shift

def rho : List Int := [0,1,2,3,4,5,6,23]
def sq (y : Int) := y.natAbs * y.natAbs

def lengthSq (k : Int) : List Int → List Int → Nat
  | a::as, t::ts => sq (30*t + 2*k*a) + lengthSq k as ts
  | _, _ => 0

def dot : List Int → List Int → Int
  | a::as, t::ts => a*t + dot as ts
  | _, _ => 0

def E8 (ts : List Int) : Prop :=
  ts.length = 8 ∧ ts.sum % 4 = 0 ∧
  ∃ p : Nat, p < 2 ∧ ∀ t ∈ ts, t % 2 = (p : Int)

-- For a given shift these seven choices cover every coordinate with square ≤ 7200.
def window (s : Int) : List Int :=
  (List.range 7).map fun (j : Nat) => (-s)/30 + j - 3

theorem covers (t s : Int) (h : sq (30*t+s) ≤ 7200) : t ∈ window s := by
  have hb : (30*t+s).natAbs < 85 := by
    apply Nat.lt_of_not_ge
    intro hn
    have h' : 85 ≤ (30*t+s).natAbs := by omega
    have hh := Nat.mul_le_mul h' h'
    unfold sq at h
    omega
  apply List.mem_map.mpr
  refine ⟨(t - (-s)/30 + 3).toNat, List.mem_range.mpr ?_, ?_⟩ <;> omega

abbrev State := Nat × Int × Int

def push (k a t : Int) (v : State) : State :=
  (sq (30*t+2*k*a) + v.1, a*t + v.2.1, t + v.2.2)

def states (k : Int) (p : Nat) : List Int → List State
  | [] => [(0,0,0)]
  | a::as =>
    let ts := (window (2*k*a)).filter fun t => t % 2 == (p : Int)
    ((states k p as).flatMap fun v => ts.map fun t => push k a t v).filter
      fun v => v.1 ≤ 7200

-- This implication makes the finite search exhaustive for arbitrary integer inputs.
theorem complete (k : Int) (p : Nat) (as ts : List Int)
    (hl : ts.length = as.length) (hp : ∀ t ∈ ts, t % 2 = (p : Int))
    (hb : lengthSq k as ts ≤ 7200) :
    (lengthSq k as ts, dot as ts, ts.sum) ∈ states k p as := by
  induction as generalizing ts with
  | nil =>
    cases ts with
    | nil => simp [lengthSq,dot,states]
    | cons => simp at hl
  | cons a as ih =>
    cases ts with
    | nil => simp at hl
    | cons t ts =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [lengthSq] at hb
      have ht := ih ts hl (fun s hs => hp s (List.mem_cons.mpr (.inr hs))) (by omega)
      rw [states]
      refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_,ht,?_⟩, decide_eq_true hb⟩
      refine List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨covers t _ (by omega),?_⟩,?_⟩
      · exact beq_iff_eq.mpr (hp t (by simp))
      · simp [push,lengthSq,dot]

abbrev Pair := Nat × Int

def recordOf (k : Int) (ts : List Int) : Pair :=
  (lengthSq k rho ts, dot rho ts % 60)

def block (k : Int) : List Pair :=
  ((((List.range 2).flatMap fun p => states k p rho).filter
     fun v => v.2.2 % 4 == 0).map fun v => (v.1,v.2.1 % 60)).eraseDups

theorem in_block {k : Int} {ts : List Int} (e : E8 ts)
    (hb : lengthSq k rho ts ≤ 7200) : recordOf k ts ∈ block k := by
  obtain ⟨hl,hs,p,hp,par⟩ := e
  have m := complete k p rho ts hl par hb
  exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_,List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨p,List.mem_range.mpr hp,m⟩,beq_iff_eq.mpr hs⟩,rfl⟩)

def safe (k : Int) : Bool :=
  let b := block k
  b.all fun x => b.all fun y => b.all fun z =>
    decide (x.1 + y.1 + z.1 ≠ 7200 ∨ (x.2 + y.2 + z.2 + 62*k) % 60 ≠ 0)

-- Keep the kernel reductions separate to bound peak memory. No native code oracle.
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem check0 : safe (0 : Nat) = true := by decide +kernel
private theorem check1 : safe (1 : Nat) = true := by decide +kernel
private theorem check2 : safe (2 : Nat) = true := by decide +kernel
private theorem check3 : safe (3 : Nat) = true := by decide +kernel
private theorem check4 : safe (4 : Nat) = true := by decide +kernel
private theorem check5 : safe (5 : Nat) = true := by decide +kernel
private theorem check6 : safe (6 : Nat) = true := by decide +kernel
private theorem check7 : safe (7 : Nat) = true := by decide +kernel
private theorem check8 : safe (8 : Nat) = true := by decide +kernel
private theorem check9 : safe (9 : Nat) = true := by decide +kernel
private theorem check10 : safe (10 : Nat) = true := by decide +kernel
private theorem check11 : safe (11 : Nat) = true := by decide +kernel
private theorem check12 : safe (12 : Nat) = true := by decide +kernel
private theorem check13 : safe (13 : Nat) = true := by decide +kernel
private theorem check14 : safe (14 : Nat) = true := by decide +kernel
private theorem check15 : safe (15 : Nat) = true := by decide +kernel
private theorem check16 : safe (16 : Nat) = true := by decide +kernel
private theorem check17 : safe (17 : Nat) = true := by decide +kernel
private theorem check18 : safe (18 : Nat) = true := by decide +kernel
private theorem check19 : safe (19 : Nat) = true := by decide +kernel
private theorem check20 : safe (20 : Nat) = true := by decide +kernel
private theorem check21 : safe (21 : Nat) = true := by decide +kernel
private theorem check22 : safe (22 : Nat) = true := by decide +kernel
private theorem check23 : safe (23 : Nat) = true := by decide +kernel
private theorem check24 : safe (24 : Nat) = true := by decide +kernel
private theorem check25 : safe (25 : Nat) = true := by decide +kernel
private theorem check26 : safe (26 : Nat) = true := by decide +kernel
private theorem check27 : safe (27 : Nat) = true := by decide +kernel
private theorem check28 : safe (28 : Nat) = true := by decide +kernel
private theorem check29 : safe (29 : Nat) = true := by decide +kernel

theorem finite_check : (List.range 30).all (fun k => safe k) = true := by
  rw [show List.range 30 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] from by decide]
  simp only [List.all_cons, List.all_nil, Bool.and_self,
    check0, check1, check2, check3, check4, check5,
    check6, check7, check8, check9, check10, check11,
    check12, check13, check14, check15, check16, check17,
    check18, check19, check20, check21, check22, check23,
    check24, check25, check26, check27, check28, check29]

-- The congruence doubles (x,R) + 31k = 0 mod 30 because t = 2x.
theorem no_roots (k : Nat) (hk : k < 30) (x y z : List Int)
    (hx : E8 x) (hy : E8 y) (hz : E8 z)
    (glue : (dot rho x + dot rho y + dot rho z + 62*(k:Int)) % 60 = 0) :
    lengthSq k rho x + lengthSq k rho y + lengthSq k rho z ≠ 7200 := by
  intro ht
  have a := List.all_eq_true.mp finite_check k (List.mem_range.mpr hk)
  change safe k = true at a
  unfold safe at a
  have xb := in_block (k:=k) hx (by omega)
  have yb := in_block (k:=k) hy (by omega)
  have zb := in_block (k:=k) hz (by omega)
  have v := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp a _ xb) _ yb) _ zb
  have vv := of_decide_eq_true v
  simp only [recordOf] at vv
  omega

#print axioms complete
#print axioms finite_check
#print axioms no_roots
end Shift
