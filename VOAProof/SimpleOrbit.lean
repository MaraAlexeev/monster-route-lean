import OrbitJacobi
import PhaseJacobi
import OrbitPhase
import CyclicQuotient

/-! Fractional induction on an arbitrary simple. This isolates the
ordinary part of the earlier invertible orbit proof. Neither an inverse
for a translated module nor inequivalence of the translates is used.
All occurrences of an index refer to the same chosen representative. -/
noncomputable section
namespace MonsterRoute
open VOA Fractional Channels Fractional.CyclicQuotient
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 6144
variable {D V : Type} [AddCommGroup D] [Module ℂ D] [AddCommGroup V] [Module ℂ V]
    {W : VertexOperatorAlgebra D} {H : VertexOperatorAlgebra V}
    {G : Type} [AddCommGroup G] [Fintype G] {A : G → LWModule W}

structure SimpleOrbit (A : G → LWModule W) (H : VertexOperatorAlgebra V) where
  split : Channels.Split A V
  base : D →ₗ[ℂ] (A 0).carrier
  vac : split.put 0 (base W.vacuum) = H.vacuum
  stress : split.put 0 (base W.conformalVector) = H.conformalVector
  field : ∀ i j k : G, i+j=k → Arrow (A i) (A j) (A k)
  mul : ∀ i j d p u v (l : ℤ),
    H.smul (split.put i u) l (split.put j v) = split.put d ((field i j d p).val l u v)
  source : ∀ i, (A i).IsIrreducibleLW
  skew : ∀ i j d p q, Channels.Skew (A:=A i) (B:=A j) (P:=A d)
    (field i j d p).val (field j i d q).val
  integral : ∀ i j d p, Channels.Arrow.On (field i j d p) 0
  row : G → LWModule W
  simple : ∀ i, (row i).IsIrreducibleLW
  op : ∀ i j k : G, i+j=k → Arrow (A i) (row j) (row k)
  op_ne : ∀ i j k p, op i j k p ≠ 0
  unit_on : ∀ (i : G) (u : D) (k : ℤ) (x : (row i).carrier),
    (op 0 i i (zero_add _)).val k (base u) x = (row i).isMod.act u k x
  op_assoc : ∀ i j k d e f p q r t, Channels.Arrow.Associates
    (field i j d p) (op d k f r) (op j k e q) (op i e f t)
  char : G → ℂ
  first : char 0 = 1
  add : ∀ i j, char (i+j) = char i * char j
  op_zero : ∀ i j k p n, phase n ≠ char i → ∀ u v, (op i j k p).val n u v = 0

namespace SimpleOrbit
variable (F : SimpleOrbit A H) {N : ℕ} {g : Aut H}

theorem op_on (i j k : G) (p : i+j=k) {q : ℂ} (e : phase q = F.char i) :
    Channels.Arrow.On (F.op i j k p) q := by
  intro n ne
  exact F.op_zero i j k p n (by rw [← e];exact mt (Channels.phase_eq ..).mp ne)

theorem piece_jacobi (c : C2Cofinite W) (i j k d e f g : G)
    (p : i+j=d) (q : j+k=e) (r : d+k=f) (t : i+e=f)
    (v : i+k=g) (w : j+g=f)
    (x : (A i).carrier) (y : (A j).carrier)
    (z : (F.row k).carrier)
    (m n : ℂ) (l : ℤ) (hm : phase m = F.char i) :
    Channels.Arrow.Jacobi (F.field i j d p) (F.op d k f r)
      (F.op j k e q) (F.op i e f t)
      (F.op i k g v) (F.op j g f w) x y z m n l := by
  by_cases hn : phase n = F.char j
  · have s := (add_comm j i).trans p
    exact Channels.Arrow.jacobi c
      (F.source i) (F.source j)
      (F.simple k) (F.simple f)
      (F.op_assoc i j k d e f p q r t) (F.op_assoc j i k d g f s v r w)
      (F.skew i j d p s)
      (F.op_on i e f t hm) (F.op_on j g f w hn)
      (F.integral i j d p) (F.integral j i d s) x y z l
  have hd : phase (m+n) ≠ F.char d := by
    rw [← p,F.add,phase_add,← hm]
    exact fun eq => hn (mul_left_cancel₀ (Complex.exp_ne_zero _) eq)
  unfold Channels.Arrow.Jacobi
  rw [finsum_eq_zero_of_forall_eq_zero (fun u => by
        have h : phase (n+u) = phase n := (phase_eq ..).mpr ⟨-u-1,by push_cast;ring⟩
        rw [Channels.Arrow.front,F.op_zero j k e q _ (h.symm ▸ hn),map_zero,smul_zero]),
      finsum_eq_zero_of_forall_eq_zero (fun u => by
        have h : phase (n+l-u) = phase n := (phase_eq ..).mpr ⟨u-l-1,by push_cast;ring⟩
        rw [Channels.Arrow.front,F.op_zero j g f w _ (h.symm ▸ hn),smul_zero]),
      finsum_eq_zero_of_forall_eq_zero (fun u => by
        have h : phase (m+n-u) = phase (m+n) := (phase_eq ..).mpr ⟨(u:ℤ)-1,by push_cast;ring⟩
        rw [Channels.Arrow.rear,F.op_zero d k f r _ (h.symm ▸ hd),smul_zero]),
      smul_zero,sub_self]

def modes (N : ℕ) := F.split.modes F.op N

section
variable (N : ℕ)
theorem integral_on (pos : 0 < N) (u : D) (k : ℤ) (i : G)
    (x : (F.row i).carrier) :
    F.modes N (F.split.put 0 (F.base u)) (k*N) (RowSum.put (F.row) i x) =
      RowSum.put (F.row) i ((F.row i).isMod.act u k x) := by
  have p : (N:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [modes,F.split.single _ _ 0 i i (zero_add _),Int.cast_mul,Int.cast_natCast,
    mul_div_cancel_right₀ _ p,F.unit_on]

theorem ordinary (pos : 0 < N) (u : D) (k : ℤ) (x : RowSum.Space F.row) (i : G) :
    F.modes N (F.split.put 0 (F.base u)) (k*N) x i =
      (F.row i).isMod.act u k (x i) := by
  nth_rw 1 [← RowSum.total _ x]
  rw [map_sum,Finset.sum_apply,Finset.sum_eq_single i]
  · rw [F.integral_on N pos,RowSum.same]
  · intro j _ ne
    rw [F.integral_on N pos,RowSum.off _ ne.symm]
  · simp

theorem vacuum (pos : 0 < N) (k : ℤ) :
    F.modes N H.vacuum k = if k = -(N:ℤ) then 1 else 0 := by
  have p : (N:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [← F.vac]
  by_cases h : phase ((k:ℂ)/N) = 1
  · obtain ⟨l,t⟩ := (phase_integral _).mp h
    have e : k = l*N := by exact_mod_cast (div_eq_iff p).mp t
    have q : l*(N:ℤ) = -(N:ℤ) ↔ l = -1 := by
      rw [← neg_one_mul (N:ℤ),mul_left_inj' (by omega : (N:ℤ) ≠ 0)]
    rw [e,if_congr q rfl rfl]
    apply LinearMap.ext
    intro x
    funext i
    rw [F.ordinary N pos,WeakModule.act_def,(F.row i).isMod.vacuum_YM,mode_one]
    split <;> rfl
  have ne : k ≠ -(N:ℤ) := fun e => h ((phase_integral _).mpr ⟨-1,by rw [e];push_cast;field_simp⟩)
  have zero : F.char 0 = 1 := F.first
  rw [ite_eq_right ne]
  apply LinearMap.ext
  intro x
  rw [← RowSum.total _ x,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [modes,F.split.single _ _ 0 i i (zero_add _),F.op_zero _ _ _ _ _
    (by rw [zero];exact h),map_zero]

end

def Aligned (g : Aut H) (N : ℕ) : Prop :=
  ∀ j u, u ∈ g.twistedEigenspace N j → ∀ i, F.split.get i u ≠ 0 →
    F.char i = phase (-(j:ℂ)/N)

theorem support (pos : 0 < N) (match_phase : F.Aligned g N)
    (j : ℕ) (u) (h : u ∈ g.twistedEigenspace N j) (k : ℤ)
    (ne : (k+j)%(N:ℤ) ≠ 0) : F.modes N u k = 0 := by
  apply LinearMap.ext
  intro x
  rw [modes,Channels.Split.apply_modes]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun t _ => ?_
  by_cases e : F.split.get i u = 0
  · rw [e,map_zero,LinearMap.zero_apply,map_zero]
  rw [F.op_zero _ _ _ _ _ (by
    rw [match_phase j u h i e];exact mt (phase_index pos j k).mp ne),map_zero]

theorem jacobi (c : C2Cofinite W) (pos : 0 < N) (match_phase : F.Aligned g N)
    (j : ℕ) (u) (h : u ∈ g.twistedEigenspace N j) (v) (x : RowSum.Space F.row)
    (l k m : ℤ) (hk : (k+j)%(N:ℤ) = 0) :
    Identity H (F.modes N) N u v x l k m := by
  apply F.split.assemble H (F.op) N pos
  intro i ne b t
  have r : i+b+t = i+(b+t) := add_assoc ..
  have w : b+(i+t) = i+(b+t) := add_left_comm ..
  exact F.split.on_pieces H (F.field) (F.op) N pos F.mul
    i b t (i+b) (b+t) (i+(b+t)) (i+t) rfl rfl r rfl rfl w _ _ _ _ _ _
    (F.piece_jacobi c _ _ _ _ _ _ _ rfl rfl r rfl rfl w _ _ _ _ _ _
      (by rw [match_phase j u h i ne];exact (phase_index pos j k).mpr hk))

def twisted (c : C2Cofinite W) (pos : 0 < N) (match_phase : F.Aligned g N) :
    TwistedModule g N (RowSum.Space F.row) where
  YM := F.modes N
  vacuum_YM := F.vacuum N pos
  truncation := F.split.truncated _ _ pos
  support := F.support pos match_phase
  jacobi := F.jacobi c pos match_phase
  weight := RowSum.weight (F.row)
  isInternal := RowSum.internal _
  L0_weight := by
    intro α x h
    have e := (RowSum.eigen _ α x).mp h
    funext i
    rw [← F.stress,← one_mul (N:ℤ),F.ordinary N pos]
    exact congrFun e i
  finrank := RowSum.finite _
  boundedBelow := RowSum.lower _

theorem character_smul (i : G) (n : ℕ) : F.char (n • i) = F.char i ^ n := by
  induction n with
  | zero => rw [zero_smul,F.first,pow_zero]
  | succ n ih => rw [succ_nsmul,F.add,ih,pow_succ]

variable (pos : 0 < N) (period : ∀ i : G, N • i = 0)

include pos period in
theorem coefficient (i j k : G) (p : i+j=k) :
    ∃ m : ℤ, ∃ u v, (F.op i j k p).val ((m:ℂ)/N) u v ≠ 0 := by
  by_contra! z
  apply F.op_ne i j k p
  apply Subtype.ext
  funext n
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  change (F.op i j k p).val n u v = 0
  by_cases e : phase n = F.char i
  · have h : phase ((N:ℂ)*n) = 1 := by
      rw [show phase ((N:ℂ)*n) = phase n ^ N by
        rw [phase,phase,← Complex.exp_nat_mul];congr 1;ring,
        e,← F.character_smul,period,F.first]
    obtain ⟨m,t⟩ := (phase_integral _).mp h
    have eq : (m:ℂ)/N = n := (div_eq_iff (by exact_mod_cast pos.ne' : (N:ℂ) ≠ 0)).mpr
      (t.symm.trans (mul_comm ..))
    rw [← eq]
    exact z m u v
  exact F.op_zero _ _ _ _ _ e u v

variable (c : C2Cofinite W) (match_phase : F.Aligned g N)

theorem full_row (S : Submodule ℂ (RowSum.Space F.row))
    (st : CyclicQuotient.stable (F.twisted c pos match_phase) S) (i : G)
    (x : (F.row i).carrier) (nx : x ≠ 0) (m : RowSum.put F.row i x ∈ S) :
    ∀ y, RowSum.put F.row i y ∈ S := by
  let U := S.comap (RowSum.put F.row i)
  have inv : ∀ u k y, y ∈ U → (F.row i).isMod.act u k y ∈ U := by
    intro u k y h
    change RowSum.put F.row i _ ∈ S
    rw [← F.integral_on N pos]
    exact st _ _ _ h
  have t : U = ⊤ := ((F.simple i).2 ⟨U,fun u k _ => inv u k _⟩).resolve_left
    (fun e => nx (e.le m))
  exact fun y => t.ge trivial

include period in
theorem generates (j : G) (x : (F.row j).carrier) (nx : x ≠ 0) :
    Generates (F.twisted c pos match_phase) (RowSum.put F.row j x) := by
  intro S st m
  apply top_unique
  intro y _
  rw [← RowSum.total F.row y]
  apply Submodule.sum_mem
  intro k _
  have p : k-j+j=k := sub_add_cancel ..
  obtain ⟨l,u,v,nz⟩ := coefficient F pos period _ _ _ p
  have r := st (F.split.put (k-j) u) l _
    (full_row F pos c match_phase S st j x nx m v)
  change F.modes N _ _ (RowSum.put F.row j v) ∈ S at r
  rw [modes,F.split.single _ _ _ _ _ p] at r
  exact full_row F pos c match_phase S st k _ nz r _

variable [NeZero N]

structure Spectrum (F : SimpleOrbit A H) (s : Sample g N) where
  put : ∀ i, (F.row i).carrier →ₗ[ℂ] s.carrier
  inj : ∀ i, Function.Injective (put i)
  act : ∀ i u k x, put i ((F.row i).isMod.act u k x) =
    s.twist.YM (F.split.put 0 (F.base u)) (k*N) (put i x)
  weights : ∀ w, s.twist.weight w ≠ ⊥ ↔ ∃ i, (F.row i).isMod.weight w ≠ ⊥

include period c match_phase in
theorem covering_sample (per : g^N = 1) :
    ∃ (s : Sample g N) (P : F.Spectrum s),
      (⨆ i, LinearMap.range (P.put i)) = ⊤ := by
  have pos := NeZero.pos N
  let T := F.twisted c pos match_phase
  obtain ⟨x,_,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (F.row 0).realized
  have ne : RowSum.put F.row 0 x ≠ 0 := fun h => nx ((RowSum.same _ _ _).symm.trans (congrFun h 0))
  obtain ⟨s,q,live,eq,weights⟩ := CyclicQuotient.sample per _ ne
    (generates F pos period c match_phase 0 x nx)
  have inj (i : G) (y : (F.row i).carrier) (ny : y ≠ 0) : q (RowSum.put F.row i y) ≠ 0 := by
    intro z
    have st : CyclicQuotient.stable T (LinearMap.ker q) := by
      intro u k v m
      rw [LinearMap.mem_ker] at m ⊢
      rw [eq,m,map_zero]
    have all := generates F pos period c match_phase i y ny _ st (LinearMap.mem_ker.mpr z)
    exact live (LinearMap.mem_ker.mp (all.ge trivial))
  have onto : LinearMap.range q = ⊤ := by
    have st : CyclicQuotient.stable s.twist (LinearMap.range q) := by
      rintro u k _ ⟨z,rfl⟩
      exact ⟨_,eq u k z⟩
    exact (s.simple _ st).resolve_left fun h =>
      live (h.le (show q (RowSum.put F.row 0 x) ∈ LinearMap.range q from ⟨_,rfl⟩))
  let put := fun i => q.comp (RowSum.put F.row i)
  have span : (⨆ i, LinearMap.range (put i)) = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨z,rfl⟩ := LinearMap.range_eq_top.mp onto y
    rw [← RowSum.total F.row z,map_sum]
    exact Submodule.sum_mem _ fun i _ =>
      (le_iSup (fun j => LinearMap.range (put j)) i) ⟨z i,rfl⟩
  refine ⟨s,⟨put,?_,?_,?_⟩,span⟩

  · intro i
    apply LinearMap.ker_eq_bot.mp
    exact bot_unique fun y m => Classical.byContradiction fun n => inj i y n (LinearMap.mem_ker.mp m)
  · intro i u k y
    unfold put
    rw [LinearMap.comp_apply,← F.integral_on N pos]
    exact eq _ _ _
  · intro w
    rw [weights]
    constructor
    · intro nz
      obtain ⟨_,⟨y,m,rfl⟩,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
      change y ∈ RowSum.weight F.row w at m
      by_contra! z
      exact ne (by rw [show y=0 from funext fun i => (z i).le (m i),map_zero])
    · rintro ⟨i,nz⟩
      obtain ⟨y,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
      exact fun z => inj i y n (z.le ⟨_,RowSum.put_weight _ i m,rfl⟩)

#print axioms twisted
#print axioms covering_sample
end SimpleOrbit
end MonsterRoute
