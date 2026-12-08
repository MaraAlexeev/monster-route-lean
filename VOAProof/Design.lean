import Biplane
import Pentagons

/-! Label the ten rows other than a marked row by the ten pairs
of points on it. Each of the six outside columns then draws a pentagon. -/
noncomputable section
namespace MonsterRoute.Canonical.Kissing
open Finset Five

structure Mark (p : Plane) where
  o : E
  mem : o ∈ p.I
  l : V ≃ ↥(p.r o)

namespace Mark
variable {p : Plane} (m : Mark p)
def T := p.I.erase m.o
def U := p.J \ p.r m.o
def atP (k : V) := (m.l k).val
theorem onP (k) : m.atP k ∈ p.r m.o := (m.l k).property
theorem inJ (k) : m.atP k ∈ p.J := p.R.sub _ m.mem (m.onP k)
theorem at_inj : Function.Injective m.atP := fun _ _ e => m.l.injective (Subtype.ext e)
theorem at_sur {j} (h : j ∈ p.r m.o) : ∃ k, m.atP k = j :=
  ⟨m.l.symm ⟨j,h⟩,congrArg Subtype.val (m.l.apply_symm_apply _)⟩
theorem sizeU : m.U.card = 6 := by
  rw [U,card_sdiff_of_subset (p.R.sub _ m.mem),p.cols,p.R.size _ m.mem]
def edge (i : E) := univ.filter fun k => m.atP k ∈ p.r i
@[simp] theorem edge_mem (k i) : k ∈ m.edge i ↔ m.atP k ∈ p.r i := by simp [edge]
theorem edge_size {i} (hi : i ∈ m.T) : (m.edge i).card = 2 := by
  obtain ⟨ne,h⟩ := mem_erase.mp hi
  rw [← p.R.meet i h _ m.mem ne]
  apply card_bij (fun k _ => m.atP k)
  · exact fun k hk => mem_inter.mpr ⟨(m.edge_mem k i).mp hk,m.onP k⟩
  · exact fun _ _ _ _ e => m.at_inj e
  · intro j hj
    obtain ⟨u,v⟩ := mem_inter.mp hj
    obtain ⟨k,rfl⟩ := m.at_sur v
    exact ⟨k,(m.edge_mem k i).mpr u,rfl⟩

theorem edge_inj : Set.InjOn m.edge m.T := by
  intro i hi j hj e
  obtain ⟨a,b,n,h⟩ := card_eq_two.mp (m.edge_size hi)
  have u : a ∈ m.edge i := by simp [h]
  have v : b ∈ m.edge i := by simp [h]
  let S := p.c (m.atP a) ∩ p.c (m.atP b)
  have size : S.card = 2 := p.C.meet _ (m.inJ a) _ (m.inJ b) (m.at_inj.ne n)
  have memS (k) (hk : k ∈ p.I) (x : m.atP a ∈ p.r k) (y : m.atP b ∈ p.r k) :
      k ∈ S := mem_inter.mpr ⟨(p.inc k hk _ (m.inJ a)).mp x,(p.inc k hk _ (m.inJ b)).mp y⟩
  obtain ⟨ni,ii⟩ := mem_erase.mp hi
  obtain ⟨nj,jj⟩ := mem_erase.mp hj
  have eq : ({i,m.o} : Finset E) = S := eq_of_subset_of_card_le
    (insert_subset (memS i ii ((m.edge_mem _ _).mp u) ((m.edge_mem _ _).mp v))
      (singleton_subset_iff.mpr (memS _ m.mem (m.onP a) (m.onP b))))
    (by rw [size,card_pair ni])
  rw [e] at u v
  have t := memS j jj ((m.edge_mem _ _).mp u) ((m.edge_mem _ _).mp v)
  rw [← eq] at t
  exact ((mem_insert.mp t).resolve_right (fun x => nj (mem_singleton.mp x))).symm

theorem is_edge {i} (hi : i ∈ m.T) : m.edge i ∈ edges :=
  mem_powersetCard.mpr ⟨subset_univ _,m.edge_size hi⟩
theorem all_edges : m.T.image m.edge = edges := by
  apply eq_of_subset_of_card_le
  · intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact m.is_edge hi
  · rw [card_image_of_injOn m.edge_inj,T,card_erase_of_mem m.mem,p.rows,
      show edges.card = 10 by decide +kernel]

def trace (j : E) := (p.c j).image m.edge
theorem col {j} (hj : j ∈ m.U) : p.c j ⊆ m.T := by
  obtain ⟨u,v⟩ := mem_sdiff.mp hj
  exact fun i hi => mem_erase.mpr ⟨fun e => v ((p.inc _ m.mem j u).mpr (e ▸ hi)),p.C.sub j u hi⟩
theorem trace_mem {i j} (hi : i ∈ m.T) (hj : j ∈ m.U) :
    m.edge i ∈ m.trace j ↔ j ∈ p.r i := by
  rw [p.inc i (mem_erase.mp hi).2 j (mem_sdiff.mp hj).1]
  constructor
  · intro h
    obtain ⟨k,hk,e⟩ := mem_image.mp h
    exact m.edge_inj (m.col hj hk) hi e ▸ hk
  · exact mem_image_of_mem _
theorem trace_size {j} (hj : j ∈ m.U) : (m.trace j).card = 5 := by
  rw [trace,card_image_of_injOn (m.edge_inj.mono (m.col hj)),p.C.size j (mem_sdiff.mp hj).1]
theorem cycle {j} (hj : j ∈ m.U) : m.trace j ∈ cycles := by
  have a := mem_sdiff.mp hj
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,m.trace_size hj⟩,?_⟩
  · intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact m.is_edge (m.col hj hi)
  · intro k
    have n : j ≠ m.atP k := fun e => a.2 (e.symm ▸ m.onP k)
    have eq : (m.trace j).filter (fun t => k ∈ t) =
        (p.c j ∩ p.c (m.atP k)).image m.edge := by
      rw [trace,filter_image]
      congr 1
      ext i
      simp only [mem_filter,mem_inter,edge_mem]
      exact and_congr_right fun hi => p.inc i (p.C.sub j a.1 hi) _ (m.inJ k)
    rw [eq,card_image_of_injOn (m.edge_inj.mono (inter_subset_left.trans (m.col hj))),
      p.C.meet _ a.1 _ (m.inJ k) n]

theorem meet {j k} (hj : j ∈ m.U) (hk : k ∈ m.U) (n : j ≠ k) :
    (m.trace j ∩ m.trace k).card = 2 := by
  have e : m.trace j ∩ m.trace k = (p.c j ∩ p.c k).image m.edge := by
    ext t
    constructor
    · intro h
      obtain ⟨u,v⟩ := mem_inter.mp h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp u
      have w := (m.trace_mem (m.col hj hi) hk).mp v
      exact mem_image.mpr ⟨i,mem_inter.mpr ⟨hi,(p.inc i (p.C.sub j (mem_sdiff.mp hj).1 hi)
        k (mem_sdiff.mp hk).1).mp w⟩,rfl⟩
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hi).1,mem_image_of_mem _ (mem_inter.mp hi).2⟩
  rw [e,card_image_of_injOn (m.edge_inj.mono (inter_subset_left.trans (m.col hj))),
    p.C.meet _ (mem_sdiff.mp hj).1 _ (mem_sdiff.mp hk).1 n]


theorem trace_inj : Set.InjOn m.trace m.U := by
  intro j hj k hk e
  by_contra n
  have h := m.meet hj hk n
  rw [e,inter_self,m.trace_size hk] at h
  contradiction

def Normal : Prop := m.U.image m.trace = family

theorem normalize (p : Plane) : ∃ m : Mark p, m.Normal := by
  obtain ⟨o,ho⟩ := card_pos.mp (show 0 < p.I.card by rw [p.rows]; decide)
  let l : V ≃ ↥(p.r o) := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe,p.R.size _ ho,Fintype.card_fin])
  let m : Mark p := ⟨o,ho,l⟩
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < m.U.card by rw [m.sizeU]; decide)
  obtain ⟨q,hq⟩ := labels (m.cycle hj)
  let n : Mark p := ⟨o,ho,q.trans l⟩
  have h' : j ∈ n.U := hj
  have first : n.trace j = base := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      rw [← hq]
      refine mem_filter.mpr ⟨n.is_edge (n.col h' hi),?_⟩
      have eq : (n.edge i).image q = m.edge i := by
        ext k
        obtain ⟨x,rfl⟩ := q.surjective k
        rw [mem_image]
        constructor
        · rintro ⟨y,hy,e⟩
          obtain rfl := q.injective e
          exact (m.edge_mem _ _).mpr ((n.edge_mem _ _).mp hy)
        · intro h
          exact ⟨x,(n.edge_mem _ _).mpr ((m.edge_mem _ _).mp h),rfl⟩
      rw [eq]
      exact mem_image_of_mem _ hi
    · rw [n.trace_size h',show base.card = 5 by decide +kernel]
  refine ⟨n,eq_of_subset_of_card_le ?_ ?_⟩
  · intro t ht
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
    refine mem_filter.mpr ⟨n.cycle hk,?_⟩
    rw [← first]
    by_cases e : k = j
    · exact Or.inl (congrArg n.trace e)
    exact Or.inr (n.meet hk h' e)
  · rw [family_card,card_image_of_injOn n.trace_inj,n.sizeU]

end Mark
#print axioms Mark.normalize
end MonsterRoute.Canonical.Kissing
