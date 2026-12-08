import GeneratorSectors

/-! The cyclic symmetry acts on each power twist. Averaging a single
mode between two phase spaces is the same as averaging its input
state by the quotient character. This works even when several phases
have the same conformal weights. -/
noncomputable section
namespace MonsterRoute.PowerSectors
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Finset
set_option maxHeartbeats 1000000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
  {g : Aut V} {n i : ℕ} {a b : ℂ}

def projects {M : Type} [AddCommGroup M] [Module ℂ M] (r : End ℂ M) (n : ℕ) (b : ℂ) :
    End ℂ M := (n:ℂ)⁻¹ • ∑ j ∈ range n, (b^j)⁻¹ • r^j

theorem apply_proj {M : Type} [AddCommGroup M] [Module ℂ M] (r : End ℂ M) (x : M) :
    projects r n b x = (n:ℂ)⁻¹ • ∑ j ∈ range n, (b^j)⁻¹ • (r^j) x := by
  simp [projects,LinearMap.sum_apply]

theorem keeps {M : Type} [AddCommGroup M] [Module ℂ M] {r : End ℂ M} {x : M}
    (pos : 0 < n) (nz : b ≠ 0) (hx : r x = b • x) : projects r n b x = x := by
  have p (j : ℕ) : (r^j) x = b^j • x := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ',End.mul_apply,ih,map_smul,hx,smul_smul,pow_succ]
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  simp only [apply_proj,p,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ nz),one_smul,
    sum_const,card_range,← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ nn]

variable (s : Sample (g^i) n) (r : End ℂ s.carrier)
def Implements : Prop := ∀ u k x, r (s.twist.YM u k x) = s.twist.YM (g u) k (r x)

theorem average_mode (act : Implements s r) (nb : b ≠ 0)
    {x} (hx : r x = b • x) (a : ℂ) (u : A) (k : ℤ) :
    projects r n (a*b) (s.twist.YM u k x) = s.twist.YM (avg g n a u) k x := by
  have p (j : ℕ) : (r^j) (s.twist.YM u k x) = b^j • s.twist.YM ((g^j) u) k x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',End.mul_apply,ih,map_smul,act _ _ _,hx,map_smul,smul_smul,
        pow_succ' g,Aut.mul_apply,pow_succ]
  let F : A →ₗ[ℂ] s.carrier :=
    { toFun := fun v => s.twist.YM v k x
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  change _ = F (avg g n a u)
  rw [apply_proj,avg_val,map_smul,map_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [p,smul_smul,mul_pow,mul_inv, mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ nb),mul_one,map_smul]
  rfl

theorem phase_modes (pos : 0 < n) (per : g^n = 1) (act : Implements s r)
    (na : a ≠ 0) (nb : b ≠ 0) (ra : a^n = 1)
    {x} (hx : r x = b • x) (ne : x ≠ 0)
    (S : Submodule ℂ s.carrier) (inc : ∀ u ∈ part g a, ∀ k, s.twist.YM u k x ∈ S) :
    r.eigenspace (a*b) ≤ S := by
  have per' : (g^i)^n = 1 := by rw [pow_right_comm,per,one_pow]
  let D : Unit → Sample (g^i) n := fun _ => s
  let seed : Tuple D := fun _ => x
  let F : Tuple D →ₗ[ℂ] s.carrier := LinearMap.proj ()
  have all : Fractional.span D seed ≤ (S.comap (projects r n (a*b))).comap F := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u,k,rfl⟩
    change projects r n (a*b) (s.twist.YM u k x) ∈ S
    rw [average_mode s r act nb hx]
    exact inc _ (avg_mem per na ra _) k
  intro y hy
  obtain ⟨v,hv,eq⟩ := coordinate D (Fractional.span D seed)
    (fun u k _ h => Fractional.stable D pos per' seed u k h) () seed (initial D seed) ne y
  have t : projects r n (a*b) (v ()) ∈ S := all hv
  rwa [show v () = y from eq,keeps pos (mul_ne_zero na nb) (End.mem_eigenspace_iff.mp hy)] at t

theorem fixed_index {u} (hu : g u = u) (k : ℤ) :
    (∃ l : ℤ, k = l*n) ∨ s.twist.YM u k = 0 := by
  have e : u ∈ (g^i).twistedEigenspace n 0 := by
    rw [← phase_eq,pow_zero,fixed,power (fixed.mpr hu),one_pow,one_smul]
  by_cases h : (n:ℤ) ∣ k
  · obtain ⟨l,hl⟩ := h
    exact Or.inl ⟨l,hl.trans (mul_comm _ _)⟩
  exact Or.inr (s.twist.support _ _ e _ (by simpa using mt Int.dvd_of_emod_eq_zero h))

theorem fixed_modes (pos : 0 < n) (per : g^n = 1) (act : Implements s r)
    (nb : b ≠ 0) {x} (hx : r x = b • x) (ne : x ≠ 0)
    (S : Submodule ℂ s.carrier)
    (inc : ∀ u, g u = u → ∀ l : ℤ, s.twist.YM u (l*n) x ∈ S) :
    r.eigenspace b ≤ S := by
  have t := phase_modes s r pos per act (a := 1) one_ne_zero nb (one_pow n) hx ne S
  rw [one_mul] at t
  apply t
  intro u hu k
  rcases fixed_index s (fixed.mp hu) k with ⟨l,rfl⟩|z
  · exact inc _ (fixed.mp hu) l
  rw [z,LinearMap.zero_apply]
  exact S.zero_mem

/-- Schur's lemma here needs finite dimension only at one weight. -/
theorem scalar (f : End ℂ s.carrier)
    (h : ∀ u k v, f (s.twist.YM u k v) = s.twist.YM u k (f v)) :
    ∃ c : ℂ, ∀ v, f v = c • v := by
  let W := s.twist.weight s.w
  let _ : FiniteDimensional ℂ W := s.twist.finrank _
  let _ : Nontrivial W := ⟨⟨⟨s.x,s.mem⟩,0,fun e => s.ne (congrArg Subtype.val e)⟩⟩
  have stable : ∀ v ∈ W, f v ∈ W := by
    intro v hv
    rw [show W = s.twist.weight s.w from rfl,Fractional.weight_iff] at hv ⊢
    rw [← h,hv,map_smul]
  obtain ⟨c,hc⟩ := End.exists_eigenvalue (f.restrict stable)
  obtain ⟨y,hy,ny⟩ := hc.exists_hasEigenvector
  have ey : y.val ∈ f.eigenspace c := End.mem_eigenspace_iff.mpr
    (congrArg Subtype.val (End.mem_eigenspace_iff.mp hy))
  have top : f.eigenspace c = ⊤ := by
    refine (s.simple _ ?_).resolve_left (fun z => ny (Subtype.ext (by
      rwa [z,Submodule.mem_bot] at ey)))
    intro u k v hv
    rw [End.mem_eigenspace_iff,h,End.mem_eigenspace_iff.mp hv,map_smul]
  exact ⟨c,fun v => End.mem_eigenspace_iff.mp (show v ∈ f.eigenspace c by rw [top]; trivial)⟩

/-- On two copies of the same simple twist, a cyclic submodule
whose first projection is injective must be a scalar graph. -/
theorem graph_scalar (pos : 0 < n) (per : g^n = 1)
    (x : Tuple (fun _ : Bool => s)) (nx : x false ≠ 0)
    (ker : ∀ y ∈ Fractional.span (fun _ : Bool => s) x, y false = 0 → y true = 0) :
    ∃ c : ℂ, x true = c • x false := by
  let D := fun _ : Bool => s
  let U := Fractional.span D x
  have per' : (g^i)^n = 1 := by rw [pow_right_comm,per,one_pow]
  have closed := Fractional.stable D pos per' x
  choose lift mem eq using coordinate D U (fun u k _ h => closed u k h) false x (initial D x) nx
  have value (v) (y : Tuple D) (hy : y ∈ U) (e : y false = v) : lift v true = y true := by
    apply sub_eq_zero.mp
    apply ker _ (U.sub_mem (mem v) hy)
    change lift v false - y false = 0
    rw [eq,e,sub_self]
  let f : End ℂ s.carrier :=
    { toFun := fun v => lift v true
      map_add' := fun a b => value _ _ (U.add_mem (mem a) (mem b))
        (show lift a false + lift b false = _ by rw [eq,eq])
      map_smul' := fun c a => value _ _ (U.smul_mem c (mem a))
        (show c • lift a false = _ by rw [eq]) }
  obtain ⟨c,hc⟩ := scalar s f (fun u k v => value _ _ (closed u k (mem v))
    (congrArg (s.twist.YM u k) (eq v)))
  exact ⟨c,(value _ x (initial D x) rfl).symm.trans (hc _)⟩

/-- Even when two phases have coincident spectra, no nonzero
intertwiner of fixed-state modes can carry one into the other. -/
theorem disjoint_phases (pos : 0 < n) (per : g^n = 1) (act : Implements s r)
    (na : a ≠ 0) (nb : b ≠ 0) (ab : a ≠ b) (L : End ℂ s.carrier)
    (image : ∀ x ∈ r.eigenspace a, L x ∈ r.eigenspace b)
    (inter : ∀ u, g u = u → ∀ l : ℤ, ∀ x ∈ r.eigenspace a,
      L (s.twist.YM u (l*n) x) = s.twist.YM u (l*n) (L x)) :
    r.eigenspace a ≤ L.ker := by
  intro x hx
  rw [LinearMap.mem_ker]
  by_contra ny
  have nx : x ≠ 0 := fun e => ny (by rw [e,map_zero])
  have ax := End.mem_eigenspace_iff.mp hx
  have by' := End.mem_eigenspace_iff.mp (image x hx)
  let D := fun _ : Bool => s
  let seed : Tuple D := fun j => if j then L x else x
  let U := Fractional.span D seed
  let p : Tuple D →ₗ[ℂ] s.carrier := LinearMap.proj false
  let q : Tuple D →ₗ[ℂ] s.carrier := LinearMap.proj true
  have rel : U ≤ (L.comp ((projects r n a).comp p) - (projects r n b).comp q).ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u,k,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.sub_apply,sub_eq_zero]
    change L (projects r n a (s.twist.YM u k x)) = projects r n b (s.twist.YM u k (L x))
    have h := average_mode s r act na ax 1 u k
    have t := average_mode s r act nb by' 1 u k
    rw [one_mul] at h t
    rw [h,t]
    have fixed' := fixed.mp (avg_mem per one_ne_zero (one_pow n) u)
    rcases fixed_index s fixed' k with ⟨l,rfl⟩|z
    · exact inter _ fixed' _ x hx
    rw [z,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
  have ker : ∀ y ∈ U, y false = 0 → y true = 0 := by
    intro y hy eq
    by_contra ne
    let K := U ⊓ p.ker
    have per' : (g^i)^n = 1 := by rw [pow_right_comm,per,one_pow]
    have stable : ∀ u k v, v ∈ K → op D u k v ∈ K := by
      intro u k v hv
      refine ⟨Fractional.stable D pos per' seed u k hv.1,LinearMap.mem_ker.mpr ?_⟩
      change s.twist.YM u k (v false) = 0
      rw [show v false = 0 from hv.2,map_zero]
    obtain ⟨v,hv,e⟩ := coordinate D K stable true y ⟨hy,eq⟩ ne (L x)
    have t := sub_eq_zero.mp (LinearMap.mem_ker.mp (rel hv.1))
    change L (projects r n a (v false)) = projects r n b (v true) at t
    rw [show v false = 0 from hv.2,show v true = L x from e,map_zero,map_zero,keeps pos nb by'] at t
    exact ny t.symm
  obtain ⟨c,hc⟩ := graph_scalar s pos per seed nx ker
  change L x = c • x at hc
  have h : r (L x) = a • L x := by rw [hc,map_smul,ax,smul_comm]
  have e : (a-b) • L x = 0 := by rw [sub_smul,← h,by',sub_self]
  exact (smul_ne_zero (sub_ne_zero.mpr ab) ny) e

#print axioms fixed_modes
#print axioms disjoint_phases

/-- A nonzero state cannot annihilate a nonzero vector at every index. -/
theorem visible (pos : 0 < n) (per : g^n = 1) (simple : V.IsSimple)
    {x : s.carrier} (nx : x ≠ 0) (v : A) (h : ∀ k, s.twist.YM v k x = 0) : v = 0 := by
  have per' : (g^i)^n = 1 := by rw [pow_right_comm,per,one_pow]
  let S : Submodule ℂ A :=
    { carrier := {u | ∀ k, s.twist.YM u k x = 0}
      zero_mem' := by intro k; simp
      add_mem' := by intro a b ha hb k; simp [ha k,hb k]
      smul_mem' := by intro c a ha k; simp [ha k] }
  have stable (u w : A) (l : ℤ) (hw : w ∈ S) : V.smul u l w ∈ S := by
    let D : Unit → Sample (g^i) n := fun _ => s
    have z (p q : ℤ) : op D u p (op D w q (fun _ => x)) ∈ (⊥ : Submodule ℂ (Tuple D)) := by
      rw [Submodule.mem_bot]
      funext j
      change s.twist.YM u p (s.twist.YM w q x) = 0
      rw [show s.twist.YM w q x = 0 from hw q,map_zero]
    intro k
    have t := Fractional.iterate D pos per' u w _ _ z l k
    rw [Submodule.mem_bot] at t
    exact congrFun t ()
  rcases simple.2 S stable with e|e
  · have t : v ∈ S := h
    rwa [e,Submodule.mem_bot] at t
  have hv : V.vacuum ∈ S := by rw [e]; trivial
  have t : s.twist.YM V.vacuum (-(n:ℤ)) x = 0 := hv _
  exact (nx (by simpa [s.twist.vacuum_YM] using t)).elim

theorem occupied (pos : 0 < n) (ord : orderOf g = n) (simple : V.IsSimple)
    (pr : IsPrimitiveRoot a n) (act : Implements s r) {x} (nx : x ≠ 0) (fx : r x = x)
    (j : ℕ) : r.eigenspace (a^j) ≠ ⊥ := by
  have per : g^n = 1 := by rw [← ord,pow_orderOf_eq_one]
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Branches.every_phase simple pos ord pr j)
  intro bad
  apply nv
  apply visible s pos per simple nx
  intro k
  have h : s.twist.YM v k x ∈ r.eigenspace (a^j) := by
    rw [End.mem_eigenspace_iff,act _ _ _,mem.mp hv,fx]
    simp
  rwa [bad,Submodule.mem_bot] at h

/-- All phases together exhaust the twist. A single fixed vector suffices. -/
theorem complete (pos : 0 < n) (per : g^n = 1) (pr : IsPrimitiveRoot a n)
    (act : Implements s r) {x} (nx : x ≠ 0) (fx : r x = x) :
    DirectSum.IsInternal (fun j : Fin n => r.eigenspace (a^j.val)) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  have inj : Function.Injective (fun j : Fin n => a^j.val) :=
    fun j k e => Fin.ext (pr.pow_inj j.isLt k.isLt e)
  refine ⟨r.eigenspaces_iSupIndep.comp inj,eq_top_iff.mpr ?_⟩
  let S := ⨆ j : Fin n, r.eigenspace (a^j.val)
  have per' : (g^i)^n = 1 := by rw [pow_right_comm,per,one_pow]
  let D : Unit → Sample (g^i) n := fun _ => s
  let seed : Tuple D := fun _ => x
  let p : Tuple D →ₗ[ℂ] s.carrier := LinearMap.proj ()
  have all : Fractional.span D seed ≤ S.comap p := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u,k,rfl⟩
    let F : A →ₗ[ℂ] s.carrier :=
      { toFun := fun v => s.twist.YM v k x
        map_add' := by intros; simp
        map_smul' := by intros; simp }
    have top : S.comap F = ⊤ := by
      apply phases pos pr per
      intro j v hv
      apply le_iSup (fun t : Fin n => r.eigenspace (a^t.val)) ⟨j%n,Nat.mod_lt _ pos⟩
      change s.twist.YM v k x ∈ r.eigenspace (a^(j%n))
      rw [← pow_eq_pow_mod j pr.pow_eq_one,End.mem_eigenspace_iff,act _ _ _,mem.mp hv,fx]
      simp
    exact (show u ∈ S.comap F by rw [top]; trivial)
  intro y _
  obtain ⟨v,hv,e⟩ := coordinate D (Fractional.span D seed)
    (fun u k _ h => Fractional.stable D pos per' seed u k h) () seed (initial D seed) nx y
  exact (show v () = y from e) ▸ (show v () ∈ S from all hv)

#print axioms occupied
#print axioms complete

end MonsterRoute.PowerSectors
end

/-! On a generator twist the prescribed integral part also comes from
an actual periodic operator. Negative rotation implements the twisting
symmetry. Taking the inverse exponent modulo the order implements the
chosen generator. -/
noncomputable section
namespace MonsterRoute.PowerSectors
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Branches
set_option maxHeartbeats 1200000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
  {V : VertexOperatorAlgebra A} {g : Aut V} {n i : ℕ}

def turn (w : ℂ) := Complex.exp (-(2 * Real.pi * Complex.I * w))

theorem turn_add (v w : ℂ) : turn (v+w) = turn v * turn w := by
  unfold turn
  rw [← Complex.exp_add]
  congr 1
  ring

theorem turn_int (j : ℤ) : turn j = 1 := by
  rw [turn,Complex.exp_eq_one_iff]
  exact ⟨-j,by push_cast; ring⟩

variable (T : TwistedModule g n M)
def rotation : End ℂ M :=
  (DirectSum.toModule ℂ ℂ M (fun w => turn w • (T.weight w).subtype)).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap T.weight) T.isInternal).symm.toLinearMap

theorem rotation_weight {w x} (hx : x ∈ T.weight w) : rotation T x = turn w • x := by
  let b := LinearEquiv.ofBijective (DirectSum.coeLinearMap T.weight) T.isInternal
  let y := DirectSum.lof ℂ ℂ (fun j => ↥(T.weight j)) w ⟨x,hx⟩
  have eq : b y = x := DirectSum.coeLinearMap_lof _ _ _
  change DirectSum.toModule ℂ ℂ M (fun a => turn a • (T.weight a).subtype) (b.symm x) = _
  rw [← eq,b.symm_apply_apply,eq]
  unfold y
  rw [DirectSum.toModule_lof]
  rfl

theorem rotation_strip (w : ℂ) {x} (hx : x ∈ strip T w) : rotation T x = turn w • x := by
  have inc : strip T w ≤ (rotation T - turn w • LinearMap.id).ker := by
    refine iSup_le fun j y hy => LinearMap.mem_ker.mpr ?_
    rw [LinearMap.sub_apply,rotation_weight T hy,turn_add,turn_int,mul_one,
      LinearMap.smul_apply,LinearMap.id_apply,sub_self]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (inc hx))

theorem rotation_covariant (pos : 0 < n) (per : g^n = 1) (u : A) (k : ℤ) (x : M) :
    rotation T (T.YM u k x) = T.YM (g u) k (rotation T x) := by
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have pure (j : ℕ) (v : A) (hv : v ∈ g.twistedEigenspace n j) :
      rotation T (T.YM v k x) = T.YM (g v) k (rotation T x) := by
    have ev := mem.mp ((phase_eq g n j).symm ▸ hv : v ∈ part g (Fractional.root n ^ j))
    by_cases hk : (k+j) % (n:ℤ) = 0
    · obtain ⟨d,hd⟩ := Int.dvd_of_emod_eq_zero hk
      have hd' : (k:ℂ)+j = n*d := by exact_mod_cast hd
      have phase (w : ℂ) : turn (w-k/n) = Fractional.root n ^ j * turn w := by
        have e : w-(k:ℂ)/n = ((j:ℂ)/n+w)+((-d:ℤ):ℂ) := by
          push_cast
          field_simp
          linear_combination -hd'
        rw [e,turn_add,turn_int,mul_one,turn_add,Fractional.root,← Complex.exp_nat_mul,turn]
        congr 2
        ring
      have all : ⊤ ≤ ((rotation T).comp (T.YM v k) - (T.YM (g v) k).comp (rotation T)).ker := by
        rw [← T.isInternal.submodule_iSup_eq_top]
        refine iSup_le fun w y hy => LinearMap.mem_ker.mpr ?_
        have hy' : y ∈ strip T w := le_iSup (fun l : ℤ => T.weight (w+l)) 0 (by simpa using hy)
        rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,
          rotation_strip T _ (mode_strip T pos per w v k hy'),phase,rotation_weight T hy,ev]
        simp [smul_smul,mul_comm]
      exact sub_eq_zero.mp (LinearMap.mem_ker.mp (all (show x ∈ ⊤ from trivial)))
    rw [ev]
    simp [T.support _ _ hv _ hk]
  let F : A →ₗ[ℂ] M :=
    { toFun := fun v => rotation T (T.YM v k x) - T.YM (g v) k (rotation T x)
      map_add' := by intros; simp; abel
      map_smul' := by intros; simp [smul_sub] }
  have top : F.ker = ⊤ := Fractional.split pos per F.ker (fun j v hv =>
    LinearMap.mem_ker.mpr (sub_eq_zero.mpr (pure j v hv)))
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (show u ∈ F.ker by rw [top]; trivial))

theorem rotation_period (pos : 0 < n)
    (grid : ∀ w, T.weight w ≠ ⊥ → ∃ m : ℕ, w = (m:ℂ)/n) : rotation T ^ n = 1 := by
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have all : ⊤ ≤ (rotation T ^ n - 1).ker := by
    rw [← T.isInternal.submodule_iSup_eq_top]
    refine iSup_le fun w x hx => LinearMap.mem_ker.mpr ?_
    by_cases z : T.weight w = ⊥
    · rw [z,Submodule.mem_bot] at hx
      rw [hx,map_zero]
    obtain ⟨m,rfl⟩ := grid w z
    have e : turn ((m:ℂ)/n) ^ n = 1 := by
      rw [turn,← Complex.exp_nat_mul,Complex.exp_eq_one_iff]
      refine ⟨-(m:ℤ),?_⟩
      push_cast
      field_simp
    have p (j : ℕ) : (rotation T ^ j) x = turn ((m:ℂ)/n) ^ j • x := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ',End.mul_apply,ih,map_smul,rotation_weight T hx,smul_smul,pow_succ]
    rw [LinearMap.sub_apply,p,e,one_smul,End.one_apply,sub_self]
  exact LinearMap.ext (fun x => sub_eq_zero.mp (LinearMap.mem_ker.mp (all (show x ∈ ⊤ from trivial))))

#print axioms rotation_covariant
#print axioms rotation_period

variable (s : Sample (g^i) n)

/-- All selected sectors can be described by the same three equations,
including the sectors for generators. -/
structure Lift (r : End ℂ s.carrier) : Prop where
  period : r^n = 1
  act : Implements s r
  spin : ∀ w x, x ∈ s.twist.weight w → (r^i) x = turn w • x

theorem generator_lift (hn : 1 < n) (per : g^n = 1) (cop : Nat.Coprime i n)
    (grid : ∀ w, s.twist.weight w ≠ ⊥ → ∃ m : ℕ, w = (m:ℂ)/n)
    (live : ∃ x ∈ strip s.twist 0, x ≠ 0) :
    ∃ r, Lift s r ∧ ∀ x, x ∈ strip s.twist 0 ↔ r x = x := by
  have pos : 0 < n := by omega
  have per' : (g^i)^n = 1 := by rw [pow_right_comm,per,one_pow]
  obtain ⟨d,_,hd⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop hn
  let t := rotation s.twist
  have tn : t^n = 1 := rotation_period s.twist pos grid
  have gi : (g^i)^d = g := by
    rw [← pow_mul,pow_eq_pow_mod (i*d) per,hd,pow_one]
  have ti : (t^d)^i = t := by
    rw [← pow_mul,mul_comm d i,pow_eq_pow_mod (i*d) tn,hd,pow_one]
  have cov (j : ℕ) (u : A) (k : ℤ) (x : s.carrier) :
      (t^j) (s.twist.YM u k x) = s.twist.YM (((g^i)^j) u) k ((t^j) x) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',End.mul_apply,ih,pow_succ' (g^i),Aut.mul_apply]
      exact rotation_covariant _ pos per' _ _ _
  have act : Implements s (t^d) := fun u k x => by rw [cov,gi]
  refine ⟨t^d,⟨by rw [pow_right_comm,tn,one_pow],act,fun w x hx => by
    rw [ti]; exact rotation_weight _ hx⟩,?_⟩
  have id (x) (hx : x ∈ strip s.twist 0) : (t^d) x = x := by
    have eq : t x = x := by
      change rotation _ x = x
      rw [rotation_strip _ _ hx]
      simp [turn]
    suffices ∀ j : ℕ, (t^j) x = x from this d
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ',End.mul_apply,ih,eq]
  obtain ⟨y,hy,ny⟩ := live
  intro x
  refine ⟨id x,fun hx => ?_⟩
  have inc := fixed_modes s (t^d) pos per act one_ne_zero
    (show (t^d) y = (1:ℂ) • y by rw [id y hy,one_smul]) ny (strip s.twist 0)
    (fun u _ l => integral_mode _ pos per' 0 u l hy)
  exact inc (End.mem_eigenspace_iff.mpr (by rw [one_smul,hx]))

theorem selected_lift (hn : 1 < n) (per : g^n = 1)
    (grid : ∀ w, s.twist.weight w ≠ ⊥ → ∃ m : ℕ, w = (m:ℂ)/n)
    {S : Submodule ℂ s.carrier} (sel : Canonical.Selected g s.twist S)
    (live : ∃ x ∈ S, x ≠ 0) :
    ∃ r, Lift s r ∧ ∀ x, x ∈ S ↔ r x = x := by
  by_cases cop : Nat.Coprime i n
  · have eq : S = strip s.twist 0 := by simp [Branches.strip,sel.1 cop]
    rw [eq] at live ⊢
    exact generator_lift s hn per cop grid live
  obtain ⟨r,p,h,t,f⟩ := sel.2 cop
  exact ⟨r,⟨p,h,t⟩,f⟩

#print axioms selected_lift

end MonsterRoute.PowerSectors
end
/-! Application to the original definition of a cyclic move.
The sign of the phase label is fixed by the support convention:
the eigenvalue exp(-2πij/n) in the i-th twist has weight ij/n mod 1. -/
noncomputable section
namespace MonsterRoute.PowerSectors
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B} {g : Aut V} {n i : ℕ}
  (s : Sample (g^i) n) (r : End ℂ s.carrier)

theorem phase_weight (h : Lift s r) (j : ℕ) {w x}
    (hx : x ∈ s.twist.weight w) (ex : x ∈ r.eigenspace (Fractional.root n ^ j)) (nx : x ≠ 0) :
    ∃ l : ℤ, w = (i:ℂ)*j/n + l := by
  have p (k : ℕ) : (r^k) x = (Fractional.root n ^ j)^k • x := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',End.mul_apply,ih,map_smul,End.mem_eigenspace_iff.mp ex,
        smul_smul,pow_succ]
  have e : turn w = (Fractional.root n ^ j)^i := by
    by_contra ne
    exact smul_ne_zero (sub_ne_zero.mpr ne) nx (by rw [sub_smul,← h.spin w x hx,p,sub_self])
  rw [turn,Fractional.root,← Complex.exp_nat_mul,← Complex.exp_nat_mul] at e
  obtain ⟨l,hl⟩ := Complex.exp_eq_one_iff.mp (show
    Complex.exp (-(2 * Real.pi * Complex.I * w) -
      (i:ℂ) * (j * (-(2 * Real.pi * Complex.I) / n))) = 1 by
      rw [Complex.exp_sub,e,div_self (Complex.exp_ne_zero _)])
  refine ⟨-l,?_⟩
  apply mul_left_cancel₀ (show (2:ℂ)*Real.pi*Complex.I ≠ 0 by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  push_cast
  simp only [div_eq_mul_inv] at *
  linear_combination -hl

def piece (j : Fin n) := r.eigenspace (Fractional.root n ^ j.val)

structure Row : Prop where
  lift : Lift s r
  split : DirectSum.IsInternal (piece s r)
  live : ∀ j, piece s r j ≠ ⊥
  weight : ∀ j w x, x ∈ s.twist.weight w → x ∈ piece s r j → x ≠ 0 →
    ∃ l : ℤ, w = (i:ℂ)*j.val/n + l
  generate : ∀ j x, x ∈ piece s r j → x ≠ 0 → ∀ S : Submodule ℂ s.carrier,
    (∀ u, g u = u → ∀ l : ℤ, s.twist.YM u (l*n) x ∈ S) → piece s r j ≤ S
  distinct : ∀ j k, j ≠ k → ∀ L : End ℂ s.carrier,
    (∀ x ∈ piece s r j, L x ∈ piece s r k) →
    (∀ u, g u = u → ∀ l : ℤ, ∀ x ∈ piece s r j,
      L (s.twist.YM u (l*n) x) = s.twist.YM u (l*n) (L x)) →
    piece s r j ≤ L.ker

theorem row_of_lift (pos : 0 < n) (ord : orderOf g = n) (simple : V.IsSimple)
    (h : Lift s r) {x} (nx : x ≠ 0) (fx : r x = x) : Row s r := by
  have per : g^n = 1 := by rw [← ord,pow_orderOf_eq_one]
  have pr := Fractional.primitive pos
  have nz (j : Fin n) := pow_ne_zero j.val (pr.ne_zero pos.ne')
  exact ⟨h,complete s r pos per pr h.act nx fx,
    fun j => occupied s r pos ord simple pr h.act nx fx j.val,
    fun j _ _ => phase_weight s r h j.val,
    fun j _ hx => fixed_modes s r pos per h.act (nz j) (End.mem_eigenspace_iff.mp hx),
    fun j k ne => disjoint_phases s r pos per h.act (nz j) (nz k)
      (fun e => ne (Fin.ext (pr.pow_inj j.isLt k.isLt e)))⟩

/-- Retain the actual projection and its compatibility with the destination.
The entire selected image is column zero, including for composite order. -/
theorem sector_row_positive (hn : 1 < n) (ord : orderOf g = n) (simple : V.IsSimple)
    {e : ExtendsFixed g W} {z : Aut W} {b : ℂ} (edge : Sector n i e z b) :
    ∃ (t : Sample (g^i) n) (R : End ℂ t.carrier) (P : B →ₗ[ℂ] t.carrier),
      0 < t.w.re ∧ (∀ w, t.twist.weight w ≠ ⊥ → ∃ m : ℕ, w = (m:ℂ)/n) ∧
      Row t R ∧ LinearMap.range P = piece t R ⟨0,by omega⟩ ∧
      (∀ u j x, P (W.smul (e.f u) j x) = t.twist.YM u.val ((n:ℤ)*j) (P x)) ∧
      (∀ x, P (z x) = b • P x) ∧ (∀ x, z x = b • x → P x = 0 → x = 0) := by
  obtain ⟨M,ad,mo,T,P,ir,⟨a,pa,live,all⟩,act,phase,inj,⟨y,_,ny⟩,_,sel⟩ := edge
  have low : Bottom T ((a:ℂ)/n) := by
    intro v hv
    obtain ⟨j,rfl⟩ := all v hv
    rw [Complex.add_re,show (j:ℂ)/n = ((j:ℝ)/n : ℝ) by push_cast; rfl,Complex.ofReal_re]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
  let t : Sample (g^i) n :=
    { carrier := M, twist := T, simple := ir, w := _, low := low, x := x, mem := hx, ne := nx }
  have grid : ∀ w, t.twist.weight w ≠ ⊥ → ∃ m : ℕ, w = (m:ℂ)/n := by
    intro w hw
    obtain ⟨d,rfl⟩ := all w hw
    exact ⟨a+d,by rw [Nat.cast_add,add_div]⟩
  have per : g^n = 1 := by rw [← ord,pow_orderOf_eq_one]
  obtain ⟨R,h,f⟩ := selected_lift t hn per grid (S := LinearMap.range P) sel
    ⟨P y,LinearMap.mem_range_self P y,ny⟩
  have positive : 0 < t.w.re := by
    change 0 < ((a:ℂ)/n).re
    rw [show (a:ℂ)/n = ((a:ℝ)/n : ℝ) by push_cast; rfl,Complex.ofReal_re]
    have pn : 0 < n := by omega
    positivity
  refine ⟨t,R,P,positive,grid,row_of_lift t R (by omega) ord simple h ny
    ((f _).mp (LinearMap.mem_range_self P y)),?_,act,phase,inj⟩
  apply Submodule.ext
  intro v
  change v ∈ LinearMap.range P ↔ v ∈ R.eigenspace (Fractional.root n ^ 0)
  rw [pow_zero,End.mem_eigenspace_iff,one_smul]
  exact f _

theorem sector_row_grid (hn : 1 < n) (ord : orderOf g = n) (simple : V.IsSimple)
    {e : ExtendsFixed g W} {z : Aut W} {b : ℂ} (edge : Sector n i e z b) :
    ∃ (t : Sample (g^i) n) (R : End ℂ t.carrier) (P : B →ₗ[ℂ] t.carrier),
      (∀ w, t.twist.weight w ≠ ⊥ → ∃ m : ℕ, w = (m:ℂ)/n) ∧
      Row t R ∧ LinearMap.range P = piece t R ⟨0,by omega⟩ ∧
      (∀ u j x, P (W.smul (e.f u) j x) = t.twist.YM u.val ((n:ℤ)*j) (P x)) ∧
      (∀ x, P (z x) = b • P x) ∧ (∀ x, z x = b • x → P x = 0 → x = 0) := by
  obtain ⟨t,R,P,_,h⟩ := sector_row_positive hn ord simple edge
  exact ⟨t,R,P,h⟩

theorem sector_row (hn : 1 < n) (ord : orderOf g = n) (simple : V.IsSimple)
    {e : ExtendsFixed g W} {z : Aut W} {b : ℂ} (edge : Sector n i e z b) :
    ∃ (t : Sample (g^i) n) (R : End ℂ t.carrier) (P : B →ₗ[ℂ] t.carrier),
      Row t R ∧ LinearMap.range P = piece t R ⟨0,by omega⟩ ∧
      (∀ u j x, P (W.smul (e.f u) j x) = t.twist.YM u.val ((n:ℤ)*j) (P x)) ∧
      (∀ x, P (z x) = b • P x) ∧ (∀ x, z x = b • x → P x = 0 → x = 0) := by
  obtain ⟨t,R,P,_,h⟩ := sector_row_grid hn ord simple edge
  exact ⟨t,R,P,h⟩

#print axioms phase_weight
#print axioms sector_row
end MonsterRoute.PowerSectors
end
