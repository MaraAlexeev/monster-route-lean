import VOA.Moonshine.LeechLatticeVOA
import VOA.Foundations.CartanLattices

/-! A certificate of 26 images in LeanVOA's Golay model. The first 24
correspond to simple roots minus the chosen first root, the next to 30
times that first root, the last to R/30 minus 31 times the first root.
The first row is redundant. All code and dot product tests run in the kernel. -/
namespace MonsterRoute.Certificate
open scoped Matrix
open IntegralLattice
abbrev I := Option (Option (Fin 3 × Fin 8))
def rows : Fin 26 → Fin 24 → ℤ :=
  ![![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,-2,2,2,0,0,0,0,2,2,0,0,0,0,0,-2,0,0,0,2,0,0,0,2],
    ![-2,0,0,0,0,0,2,2,2,2,0,0,0,0,0,-4,0,0,0,2,0,0,2,2],
    ![2,0,0,-2,0,0,0,0,2,2,0,0,0,0,0,-2,0,2,0,0,0,2,2,0],
    ![0,2,-2,2,0,0,0,0,2,2,0,0,0,0,0,-2,0,0,0,2,0,0,0,2],
    ![0,-2,0,0,0,0,0,2,2,2,0,0,0,0,2,-2,2,0,0,0,0,0,2,0],
    ![0,2,2,-2,0,0,0,0,2,2,0,0,0,0,0,-2,0,0,0,2,0,0,0,2],
    ![-2,0,0,2,0,0,0,0,2,2,0,0,0,0,0,-2,0,2,0,0,0,2,2,0],
    ![0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,-4,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,2,2,0,0,2,0,0,-2,0,0,2,2,-2,0,2,0],
    ![0,0,0,0,0,0,0,0,0,2,0,0,0,-2,2,-2,0,0,0,2,0,2,2,2],
    ![0,0,0,0,0,0,0,2,2,2,0,0,0,2,0,-2,0,2,-2,0,0,0,0,2],
    ![0,0,0,0,0,0,0,0,2,2,0,0,-2,0,0,-2,0,0,2,2,2,0,2,0],
    ![0,0,0,0,0,0,2,0,2,2,0,0,0,0,0,-2,2,0,0,0,-2,2,0,2],
    ![0,0,0,0,0,0,0,0,2,2,0,0,2,0,0,-2,0,0,-2,2,2,0,2,0],
    ![0,0,0,0,0,0,0,2,2,2,0,0,0,-2,0,-2,0,2,2,0,0,0,0,2],
    ![0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,-4,0,0,0,0,0,0,0,0],
    ![0,0,0,0,-2,2,0,0,2,2,2,0,0,0,0,-2,0,0,0,0,0,0,2,2],
    ![0,0,0,0,0,0,0,0,2,0,0,-2,0,0,0,-2,2,2,0,2,0,0,2,2],
    ![0,0,0,0,0,0,0,2,2,2,-2,2,0,0,0,-2,0,0,0,2,0,2,0,0],
    ![0,0,0,0,2,-2,0,0,2,2,2,0,0,0,0,-2,0,0,0,0,0,0,2,2],
    ![0,0,0,0,-2,0,2,0,2,2,0,0,0,0,2,-2,0,2,0,2,0,0,0,0],
    ![0,0,0,0,2,2,0,0,2,2,-2,0,0,0,0,-2,0,0,0,0,0,0,2,2],
    ![0,0,0,0,0,0,0,2,2,2,2,-2,0,0,0,-2,0,0,0,2,0,2,0,0],
    ![0,0,0,0,0,0,-8,-16,-56,-56,0,0,0,0,-8,64,-8,-16,0,-32,0,-16,-32,-32],
    ![1,1,1,1,1,1,9,17,57,57,1,1,1,1,9,-67,9,17,1,33,1,17,33,33]]

def row : I → Fin 24 → ℤ
  | none => rows 25
  | some none => rows 24
  | some (some (i,j)) => rows ⟨8*i.val+j.val,by omega⟩

def c (a b : Fin 3 × Fin 8) := if a.1 = b.1 then CartanMatrix.E 8 a.2 b.2 else 0
def u (a : Fin 3 × Fin 8) := c a (0,0)
def gram : I → I → ℤ
  | some (some a), some (some b) => c a b - u a - u b + 2
  | some (some a), some none | some none, some (some a) => 30*(u a-2)
  | some (some a), none | none, some (some a) => -31*(u a-2)
  | some none, some none => 1800
  | none, some none | some none, none => -1859
  | none, none => 1922

def odd (v : Fin 24 → ℤ) := v 0 % 2 = 1
instance (v : Fin 24 → ℤ) : Decidable (odd v) := inferInstanceAs (Decidable (v 0 % 2 = 1))
def part (v : Fin 24 → ℤ) := if odd v then v - Leech.uVec else v
def half (v : Fin 24 → ℤ) (i : Fin 24) := part v i / 2
def msg (v : Fin 24 → ℤ) (i : Fin 12) : ZMod 2 := (half v (Fin.castAdd 12 i) : ZMod 2)

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
def valid (v : Fin 24 → ℤ) :=
  (∀ i, 2 * half v i = part v i) ∧ 4 ∣ ∑ i, half v i ∧
  ∀ i, Code.golayEnc (msg v) i = (half v i : ZMod 2)

theorem member (v : Fin 24 → ℤ) (h : valid v) : v ∈ Leech.carrier := by
  have t : part v ∈ Leech.subA2 := by
    apply Leech.mem_subA2.mpr
    refine ⟨half v,⟨Leech.mem_preG.mpr (Code.mem_golay.mpr ⟨msg v,funext h.2.2⟩),h.2.1⟩,?_⟩
    funext i
    exact h.1 i
  unfold part at t
  split at t
  · exact Or.inr t
  · exact Or.inl t

theorem all_valid (i : Fin 26) : valid (rows i) := by
  unfold valid
  fin_cases i <;> decide +kernel

theorem row_mem (i : I) : row i ∈ Leech.carrier := by
  apply member
  match i with
  | none => exact all_valid 25
  | some none => exact all_valid 24
  | some (some (a,b)) => exact all_valid ⟨8*a.val+b.val,by omega⟩

def indices : List I := none :: some none ::
  (List.finRange 3).flatMap (fun i => (List.finRange 8).map (fun j => some (some (i,j))))

theorem covers (a : I) : a ∈ indices := by
  match a with
  | none => simp [indices]
  | some none => simp [indices]
  | some (some (i,j)) => simp [indices]

def checks (a : I) := indices.all fun b => decide (row a ⬝ᵥ row b = 8 * gram a b)

theorem checked (a : I) : checks a = true := by
  match a with
  | none => decide +kernel
  | some none => decide +kernel
  | some (some (i,j)) => fin_cases i <;> fin_cases j <;> decide +kernel

theorem dot_eq (a b : I) : row a ⬝ᵥ row b = 8 * gram a b :=
  of_decide_eq_true (List.all_eq_true.mp (checked a) b (covers b))

def image (a : I) : VOA.Moonshine.leech.carrier := ⟨row a,row_mem a⟩

theorem image_gram (a b : I) : VOA.Moonshine.leech.form (image a) (image b) = gram a b := by
  have h := Leech.eight_mul_lattice_bilin (image a) (image b)
  change 8 * VOA.Moonshine.leech.form (image a) (image b) = row a ⬝ᵥ row b at h
  rw [dot_eq] at h
  omega

#print axioms image_gram
end MonsterRoute.Certificate
