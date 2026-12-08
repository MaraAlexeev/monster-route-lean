import Certificate
import Gram
import SelfDual
import ShiftStep

noncomputable section
namespace MonsterRoute.Neighbour
open VOA VOA.Moonshine Alcove Certificate

abbrev e (a : Idx) : triple.carrier := unitVec a

theorem root_gram (a b : Idx) : F (e a) (e b) = c a b := by
  change (∑ i, B (if a.1 = i then simple a.2 else 0)
    (if b.1 = i then simple b.2 else 0)) = _
  rw [Finset.sum_eq_single a.1]
  · rw [ite_eq_left rfl]
    unfold c
    by_cases h : b.1 = a.1
    · rw [ite_eq_left h,ite_eq_left h.symm,evalB]
      simp [simple]
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h),map_zero]
  · intro i _ h; rw [ite_eq_right (Ne.symm h),map_zero]; rfl
  · simp

theorem root_height (a : Idx) : F diagonal (e a) = 1 := by
  change (∑ i, B rho (if a.1 = i then simple a.2 else 0)) = 1
  rw [Finset.sum_eq_single a.1]
  · rw [ite_eq_left rfl,(data_simple _).2]
  · intro i _ h; rw [ite_eq_right (Ne.symm h),map_zero]
  · simp

theorem rt (a : Idx) : F (e a) testRoot = u a := by
  have eq : testRoot = e (0,0) := by
    funext i
    change (if i = 0 then simple 0 else 0) = if (0:Fin 3) = i then simple 0 else 0
    simp [eq_comm]
  rw [eq]; exact root_gram _ _

theorem tt : F testRoot testRoot = 2 := by
  change (∑ i : Fin 3, B (if i = 0 then simple 0 else 0) (if i = 0 then simple 0 else 0)) = 2
  simp [Fin.sum_univ_three,(data_simple 0).1]

def delta : triple.carrier →ₗ[ℤ] N :=
  let f := (30:ℤ) • ((LinearMap.id : triple.carrier →ₗ[ℤ] triple.carrier) -
    (F diagonal).smulRight testRoot)
  f.codRestrict N (by
    intro x
    refine ⟨x - F diagonal x • testRoot,0,?_,?_⟩
    · unfold glue
      rw [map_sub,map_smul,smul_eq_mul,show F diagonal testRoot = 1 from test_pair]
      simp
    · rw [num,zero_smul,add_zero]; rfl)

def P : N := lift900 testRoot
def Q : N := ⟨num ((-31:ℤ) • testRoot) 1,_,_,by
  unfold glue
  rw [map_smul,smul_eq_mul,show F diagonal testRoot = 1 from test_pair]
  decide,rfl⟩

def source : I → N
  | none => Q
  | some none => P
  | some (some a) => delta (e a)

theorem spans (U : Submodule ℤ N) (h : ∀ i, source i ∈ U) (v : N) : v ∈ U := by
  obtain ⟨x,k,g,eq⟩ := v.property
  obtain ⟨a,ha⟩ := g
  have hd : delta x ∈ U := by
    have t : (∑ i : Idx, x i.1 i.2 • e i) = x := expandTriple x
    rw [← t,map_sum]
    exact Submodule.sum_mem U (fun i _ => by rw [map_smul]; exact U.smul_mem _ (h (some (some i))))
  have d : v = delta x + a • P + k • Q := by
    apply Subtype.ext
    rw [← eq]
    change num x k = (30:ℤ) • (x - F diagonal x • testRoot) +
      a • ((900:ℤ) • testRoot) + k • num ((-31:ℤ) • testRoot) 1
    unfold num
    rw [one_smul,smul_sub,smul_add]
    have r : F diagonal x = 30*a-31*k := by omega
    rw [r]
    module
  rw [d]
  exact U.add_mem (U.add_mem hd (U.smul_mem _ (h (some none)))) (U.smul_mem _ (h none))

theorem source_gram (a b : I) : pair (source a) (source b) = gram a b := by
  have D (i : Idx) : (delta (e i)).val = (30:ℤ) • (e i - testRoot) := by
    change (30:ℤ) • (e i - F diagonal (e i) • testRoot) = _
    rw [root_height,one_smul]
  have hp : P.val = (900:ℤ) • testRoot := rfl
  have hq : Q.val = (30:ℤ) • ((-31:ℤ) • testRoot) + diagonal := by
    change num _ 1 = _
    rw [num,one_smul]
  have tr (i) : F testRoot (e i) = u i := (fsym _ _).trans (rt i)
  have dr (i) : F (e i) diagonal = 1 := (fsym _ _).trans (root_height i)
  have td : F testRoot diagonal = 1 := (fsym _ _).trans test_pair
  apply mul_right_cancel₀ (show (900:ℤ) ≠ 0 by decide)
  rw [scale]
  rcases a with _|(_|a) <;> rcases b with _|(_|b) <;>
    simp only [source,gram,D,hp,hq,map_add,map_sub,map_smul,LinearMap.add_apply,
      LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,root_gram,root_height,dr,tt,tr,rt,
      td,show F diagonal testRoot = 1 from test_pair,
      show F diagonal diagonal = 1860 from diagonal_norm] <;> ring

theorem exists_map : ∃ f : lattice.carrier →ₗ[ℤ] leech.carrier,
    (∀ x y, leech.form (f x) (f y) = lattice.form x y) ∧ ∀ i, f (source i) = image i :=
  extend_gram lattice leech leech_posDef source image spans
    (fun a b => (source_gram a b).trans (image_gram a b).symm)

def toLeech := Classical.choose exists_map
theorem preserves (x y) : leech.form (toLeech x) (toLeech y) = lattice.form x y :=
  (Classical.choose_spec exists_map).1 x y

def intoLeech : Inclusion shiftedVOA leechVOA :=
  isometricInclusion lattice leech toLeech pos leech_posDef preserves even leech_even
    (rank.trans leech_rank.symm)

def shiftEmbedding : ExtendsFixed principalShift leechVOA := intoLeech.comp fixedInShift

#print axioms preserves
#print axioms shiftEmbedding
end MonsterRoute.Neighbour
