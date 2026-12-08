import WeightTable

/-! A dodecad splits the coordinates into two halves. Keep eleven
positions on the first side and one on the second. These twelve
positions determine a codeword and can be prescribed freely. -/
noncomputable section
namespace MonsterRoute.Canonical.Kissing
open Code
open scoped Matrix
abbrev Bit := ZMod 2
abbrev Word := E → Bit
abbrev Bin := Code 2 24

theorem bit (x : Bit) : x = 0 ∨ x = 1 := by revert x; decide
theorem bit_add (x : Bit) : x+x = 0 := by revert x; decide
theorem bit_one {x : Bit} (h : x ≠ 0) : x = 1 := (bit x).resolve_left h

structure Side (W : Bin) where
  good : Extremal W
  d : Word
  mem : d ∈ W
  size : weight d = 12
  a : E
  b : E
  da : d a = 1
  db : d b = 0

namespace Side
variable {W : Bin} (s : Side W)
def opp : Side W where
  good := s.good
  d := s.d + 1
  mem := W.add_mem s.mem s.good.one_mem
  size := by rw [weight_add_one,s.size]
  a := s.b
  b := s.a
  da := by simp [s.db]
  db := by simp [s.da,bit_add]

@[simp] theorem opp_opp : s.opp.opp = s := by
  cases s
  simp [opp,add_one_add_one]

def D := support s.d
def A := s.D.erase s.a

@[simp] theorem mem_D (i) : i ∈ s.D ↔ s.d i = 1 := by
  rw [D,mem_support]; exact ⟨bit_one,by simp_all⟩
@[simp] theorem outside (i) : i ∈ s.opp.D ↔ i ∉ s.D := by
  rw [mem_D,mem_D]
  change s.d i + 1 = 1 ↔ _
  rcases bit (s.d i) with h|h <;> rw [h] <;> decide
@[simp] theorem base : s.a ∈ s.D := (s.mem_D _).mpr s.da
@[simp] theorem other : s.b ∉ s.D := by simp [s.db]
@[simp] theorem card_D : s.D.card = 12 := s.size
@[simp] theorem card_A : s.A.card = 11 := by simp [A,Finset.card_erase_of_mem s.base]
theorem part (x : Word) :
    (support x ∩ s.D).card + (support x ∩ s.opp.D).card = weight x := by
  have u : support x ∩ s.D ∪ support x ∩ s.opp.D = support x := by
    ext i; simp only [Finset.mem_union,Finset.mem_inter,outside]; tauto
  have v : Disjoint (support x ∩ s.D) (support x ∩ s.opp.D) :=
    Finset.disjoint_left.mpr fun i h k => (s.outside i).mp (Finset.mem_inter.mp k).2
      (Finset.mem_inter.mp h).2
  rw [← Finset.card_union_of_disjoint v,u,weight_eq_card_support]

include s in
theorem orth {x y} (hx : x ∈ W) (hy : y ∈ W) : x ⬝ᵥ y = 0 :=
  mem_dual.mp (s.good.dual.isSelfOrthogonal hy) x hx

theorem parity {x} (h : x ∈ W) : 2 ∣ (support x ∩ s.D).card := by
  have t := s.orth h s.mem
  rw [dotProduct_eq_card_inter] at t
  exact (ZMod.natCast_eq_zero_iff _ _).mp t

/-- The only codewords supported inside a dodecad are zero and the dodecad. -/
theorem inside {x} (h : x ∈ W) (sub : support x ⊆ s.D) : x = 0 ∨ x = s.d := by
  by_cases z : x = 0
  · exact Or.inl z
  right
  have a := s.good.minimum _ h z
  have t := weight_add_two_mul_card_inter x s.d
  rw [show support s.d = s.D from rfl,Finset.inter_eq_left.mpr sub,← weight_eq_card_support,s.size] at t
  have e : x + s.d = 0 := by
    by_contra ne
    have b := s.good.minimum _ (W.add_mem h s.mem) ne
    omega
  funext i
  have k : x i + s.d i = 0 := congrFun e i
  exact (show ∀ u v : Bit, u+v=0 → u=v by decide) _ _ k

def info : Finset E := insert s.b s.A
@[simp] theorem card_info : s.info.card = 12 := by
  have n : s.b ∉ s.A := fun h => s.other (Finset.mem_erase.mp h).2
  rw [info,Finset.card_insert_of_notMem n,card_A]

theorem zero_info (x : Word) (hx : x ∈ W) (zero : ∀ i ∈ s.info, x i = 0) : x = 0 := by
  have sub : support x ∩ s.D ⊆ {s.a} := by
    intro i hi
    obtain ⟨m,d⟩ := Finset.mem_inter.mp hi
    by_contra n
    exact (mem_support.mp m) (zero i (Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨fun e => n (Finset.mem_singleton.mpr e),d⟩)))
  have t := Finset.card_le_card sub
  rw [Finset.card_singleton] at t
  have p := s.parity hx
  have empty := Finset.card_eq_zero.mp (show (support x ∩ s.D).card = 0 by omega)
  have outside' : support x ⊆ s.opp.D := by
    intro i hi
    rw [outside]
    exact fun m => by have k := Finset.mem_inter.mpr ⟨hi,m⟩; rw [empty] at k; simp at k
  rcases s.opp.inside hx outside' with z|z
  · exact z
  have e := zero s.b (Finset.mem_insert_self _ _)
  rw [z,show s.b = s.opp.a from rfl,s.opp.da] at e
  contradiction

theorem prescribe (v : E → Bit) : ∃ x ∈ W, ∀ i ∈ s.info, x i = v i := by
  classical
  let f : ↥W.toFinset → (↥s.info → Bit) := fun x i => x.val i.val
  have inj : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply s.zero_info _ (W.sub_mem (mem_toFinset.mp x.property) (mem_toFinset.mp y.property))
    exact fun i m => sub_eq_zero.mpr (congrFun e ⟨i,m⟩)
  have card : Fintype.card ↥W.toFinset = Fintype.card (↥s.info → Bit) := by
    rw [Fintype.card_coe,s.good.card,Fintype.card_fun,Fintype.card_coe,s.card_info,ZMod.card]
    decide
  have sur : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,card⟩ |>.2
  obtain ⟨x,h⟩ := sur (fun i => v i.val)
  exact ⟨x.val,mem_toFinset.mp x.property,fun i m => congrFun h ⟨i,m⟩⟩

/-- Two selected ones on one side force exactly six on the other. -/
theorem six {x} (h : x ∈ W) (two : (support x ∩ s.D).card = 2) : weight x = 8 := by
  have ne : x ≠ 0 := by intro e; simp [e,support] at two
  have lower := s.good.minimum _ h ne
  have upper := s.part x
  have t := weight_add_two_mul_card_inter x s.opp.d
  change weight (x+s.opp.d) + 2*(support x ∩ s.opp.D).card = weight x + weight s.opp.d at t
  rw [s.opp.size] at t
  have nz : x+s.opp.d ≠ 0 := by
    intro e
    have eq : x = s.opp.d := funext fun i =>
      (show ∀ u v : Bit, u+v=0 → u=v by decide) _ _ (congrFun e i)
    have p : support x ∩ s.D = ∅ := by
      rw [eq]
      change s.opp.D ∩ s.D = ∅
      ext i
      simp only [Finset.mem_inter,outside,Finset.notMem_empty]
      tauto
    rw [p,Finset.card_empty] at two
    contradiction
  have m := s.good.minimum _ (W.add_mem h s.opp.mem) nz
  omega

end Side

theorem side_exists {W : Bin} (h : Extremal W) : Nonempty (Side W) := by
  obtain ⟨d,m,n⟩ := h.dodecad
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (support d).card by rw [← weight_eq_card_support,n]; decide)
  have t := weight_add_one d
  rw [n] at t
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (support (d+1)).card from
    (show 0 < weight (d+1) by omega))
  have z : d b = 0 := (bit _).resolve_right (fun e => (mem_support.mp hb) (by simp [e,bit_add]))
  exact ⟨⟨h,d,m,n,a,b,bit_one (mem_support.mp ha),z⟩⟩

#print axioms Side.prescribe
#print axioms Side.six
end MonsterRoute.Canonical.Kissing
