import FractionalDegree
import VOA.Core.SimpleImage
import TwistSeparation
import GeneratorTest
import FrickeLaw

/-! In a simple algebra every character of a finite cyclic symmetry
actually occurs. Subtract occupied indices using single-mode spanning. -/
noncomputable section
namespace MonsterRoute.Branches
open VOA VOA.VertexOperatorAlgebra Products
set_option maxHeartbeats 800000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
  {g : Aut V} {N : ℕ}

theorem remainder (P : ℕ → Prop) (sub : ∀ i j, j ≤ i → P i → P j → P (i-j))
    {m : ℕ} (pos : 0 < m) (hm : P m) (k : ℕ) (hk : P k) : P (k%m) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases lt_or_ge k m with t|t
    · rwa [Nat.mod_eq_of_lt t]
    rw [Nat.mod_eq_sub_mod t]
    exact ih _ (by omega) (sub k m t hk hm)

theorem every_phase (simple : V.IsSimple) (pn : 0 < N) (ord : orderOf g = N)
    {a : ℂ} (pr : IsPrimitiveRoot a N) (j : ℕ) : part g (a^j) ≠ ⊥ := by
  classical
  have per : g^N = 1 := by rw [← ord,pow_orderOf_eq_one]
  have nz := pr.ne_zero pn.ne'
  let P := fun i : ℕ => part g (a^i) ≠ ⊥
  have vac := simple.vacuum_ne_zero
  have mult (k : ℕ) : P (N*k) := by
    unfold P
    rw [pow_mul,pr.pow_eq_one,one_pow]
    exact fun h => vac (by simpa only [h,Submodule.mem_bot] using fixed.mpr g.map_vacuum)
  have sub (i k : ℕ) (le : k ≤ i) (hi : P i) (hk : P k) : P (i-k) := by
    obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
    intro bad
    have inc : part g (a^(i-k)*a^k) ≤ ⊥ := by
      refine phase_span simple pn per (pow_ne_zero _ nz) (pow_ne_zero _ nz)
        (by rw [pow_right_comm,pr.pow_eq_one,one_pow]) hv nv _ ?_
      intro u hu m
      rw [bad,Submodule.mem_bot] at hu
      rw [hu,V.smul_zero_left]
      exact Submodule.zero_mem _
    rw [← pow_add,Nat.sub_add_cancel le] at inc
    exact hi (le_bot_iff.mp inc)
  have live : ∃ m, 0 < m ∧ P m := ⟨N,pn,by simpa using mult 1⟩
  let m := Nat.find live
  have hm : 0 < m ∧ P m := Nat.find_spec live
  have div (k : ℕ) (hk : P k) : m ∣ k := by
    apply Nat.dvd_of_mod_eq_zero
    by_contra ne
    exact Nat.find_min live (Nat.mod_lt k hm.1)
      ⟨Nat.pos_of_ne_zero ne,remainder P sub hm.1 hm.2 k hk⟩
  obtain ⟨d,hd⟩ := div N (by simpa using mult 1)
  have full : part (g^d) 1 = ⊤ := by
    apply phases pn pr per
    intro i x hx
    by_cases hi : P i
    · obtain ⟨t,rfl⟩ := div i hi
      rw [fixed,power hx,← pow_mul,show m*t*d = N*t by rw [hd]; ring,
        pow_mul,pr.pow_eq_one,one_pow,one_smul]
    unfold P at hi
    rw [not_ne_iff.mp hi,Submodule.mem_bot] at hx
    rw [hx]; exact Submodule.zero_mem _
  have e : g^d = 1 := Aut.ext (LinearEquiv.ext fun u => fixed.mp (by rw [full]; trivial))
  have pd : 0 < d := by
    by_contra! h
    have z : d = 0 := by omega
    rw [z,mul_zero] at hd
    omega
  have nd : N ≤ d := Nat.le_of_dvd pd (by rw [← ord]; exact orderOf_dvd_iff_pow_eq_one.mpr e)
  have one : m = 1 := by
    by_contra h
    have t := Nat.mul_le_mul_right d (show 2 ≤ m by omega)
    omega
  have step : P 1 := one ▸ hm.2
  have lower (i k : ℕ) (le : i ≤ k) (h : P k) : P i := by
    induction k,le using Nat.le_induction with
    | base => exact h
    | succ k _ ih => exact ih (sub (k+1) 1 (by omega) h step)
  exact lower j (N*j) (by simpa using Nat.mul_le_mul_right j (show 1 ≤ N from pn)) (mult j)

#print axioms every_phase
end MonsterRoute.Branches
end

/-! A strip is the sum of weights congruent to w modulo the integers.
Projection to one strip removes exactly the nonintegral modes there. -/
noncomputable section
namespace MonsterRoute.Branches
open VOA VOA.VertexOperatorAlgebra PowerSeries Finset
set_option maxHeartbeats 800000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N : ℕ} (T : TwistedModule g N M)

open Module Fractional Products
def strip (w : ℂ) := ⨆ i : ℤ, T.weight (w+i)

open Classical in
def proj (w : ℂ) : End ℂ M :=
  (DirectSum.toModule ℂ ℂ M (fun z => (if ∃ i : ℤ, z = w+i then (1:ℂ) else 0) •
    (T.weight z).subtype)).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap T.weight) T.isInternal).symm.toLinearMap

open Classical in
theorem proj_weight (w : ℂ) {z x} (hx : x ∈ T.weight z) :
    proj T w x = if ∃ i : ℤ, z = w+i then x else 0 := by
  classical
  let b := LinearEquiv.ofBijective (DirectSum.coeLinearMap T.weight) T.isInternal
  let y := DirectSum.lof ℂ ℂ (fun j => ↥(T.weight j)) z ⟨x,hx⟩
  have eq : b y = x := DirectSum.coeLinearMap_lof _ _ _
  change DirectSum.toModule ℂ ℂ M (fun a => (if ∃ i : ℤ, a = w+i then (1:ℂ) else 0) •
    (T.weight a).subtype) (b.symm x) = _
  rw [← eq,b.symm_apply_apply,eq]
  unfold y
  rw [DirectSum.toModule_lof]
  split <;> simp_all

theorem proj_id (w : ℂ) {x} (hx : x ∈ strip T w) : proj T w x = x := by
  have inc : strip T w ≤ (proj T w - LinearMap.id).ker := by
    refine iSup_le fun i v hv => LinearMap.mem_ker.mpr (sub_eq_zero.mpr ?_)
    exact (proj_weight T w hv).trans (ite_eq_left ⟨i,rfl⟩)
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (inc hx))

theorem mode_strip (pn : 0 < N) (per : g^N = 1) (w : ℂ) (u : A) (k : ℤ) :
    strip T w ≤ (strip T (w-k/N)).comap (T.YM u k) := by
  refine iSup_le fun i x hx => ?_
  let F : A →ₗ[ℂ] M :=
    { toFun := fun v => T.YM v k x
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have all : ⊤ ≤ (strip T (w-k/N)).comap F := by
    rw [← V.isInternal.submodule_iSup_eq_top]
    refine iSup_le fun d v hv => ?_
    apply (le_iSup (fun j : ℤ => T.weight ((w-k/N)+j)) (i+d-1))
    have h := shifts T pn per hv hx k
    rw [show w-(k:ℂ)/N+((i+d-1:ℤ):ℂ) = w+i+d-k/N-1 by push_cast; ring]
    exact h
  exact all (show u ∈ ⊤ from trivial)

theorem integral_mode (pn : 0 < N) (per : g^N = 1) (w : ℂ) (u : A) (l : ℤ) :
    strip T w ≤ (strip T w).comap (T.YM u (l*N)) := by
  have h := mode_strip T pn per w u (l*N)
  have nn : (N:ℂ) ≠ 0 := by exact_mod_cast pn.ne'
  push_cast at h
  rw [mul_div_cancel_right₀ _ nn] at h
  have inc : strip T (w-l) ≤ strip T w := by
    refine iSup_le fun i => ?_
    rw [show w-(l:ℂ)+i = w+((i-l:ℤ):ℂ) by push_cast; ring]
    exact le_iSup (fun j : ℤ => T.weight (w+j)) (i-l)
  exact h.trans (Submodule.comap_mono inc)

theorem fractional_mode (pn : 0 < N) (per : g^N = 1) (w : ℂ) (u : A) (k : ℤ)
    (bad : ¬ (N:ℤ) ∣ k) {x} (hx : x ∈ strip T w) : proj T w (T.YM u k x) = 0 := by
  have inc : strip T (w-k/N) ≤ (proj T w).ker := by
    refine iSup_le fun i y hy => LinearMap.mem_ker.mpr ?_
    rw [proj_weight T w hy,ite_eq_right]
    rintro ⟨j,e⟩
    have nn : (N:ℂ) ≠ 0 := by exact_mod_cast pn.ne'
    have t : (k:ℂ)/N = i-j := by linear_combination -e
    rw [div_eq_iff nn,mul_comm] at t
    exact bad ⟨i-j,by exact_mod_cast t⟩
  exact LinearMap.mem_ker.mp (inc (mode_strip T pn per w u k hx))

#print axioms fractional_mode
end MonsterRoute.Branches
end

/-! One vector generates its whole weight class using only modes
of fixed states. This includes the integral sector used in reflection. -/
noncomputable section
namespace MonsterRoute.Branches
open VOA VOA.VertexOperatorAlgebra PowerSeries Finset
set_option maxHeartbeats 800000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N : ℕ} (T : TwistedModule g N M)

open Module Fractional Products
variable (s : Sample g N)

theorem fixed_span (pn : 0 < N) (per : g^N = 1) (w : ℂ) {x : s.carrier}
    (hx : x ∈ strip s.twist w) (ne : x ≠ 0) (U : Submodule ℂ s.carrier)
    (inc : ∀ u, g u = u → ∀ l : ℤ, s.twist.YM u (l*N) x ∈ U) :
    strip s.twist w ≤ U := by
  have one (k : ℤ) (u : A) : proj s.twist w (s.twist.YM u k x) ∈ U := by
    by_cases dk : (N:ℤ) ∣ k
    · obtain ⟨l,rfl⟩ := dk
      rw [mul_comm (N:ℤ),proj_id _ _ (integral_mode s.twist pn per w u l hx)]
      let F : A →ₗ[ℂ] s.carrier :=
        { toFun := fun v => s.twist.YM v (l*N) x
          map_add' := by intros; simp
          map_smul' := by intros; simp }
      have top : U.comap F = ⊤ := by
        apply Fractional.split pn per
        intro j v hv
        by_cases ok : (l*N+j)%(N:ℤ) = 0
        · have div : N ∣ j := by
            apply Int.natCast_dvd_natCast.mp
            exact (dvd_add_right (dvd_mul_left (N:ℤ) l)).mp (Int.dvd_of_emod_eq_zero ok)
          rw [← phase_eq] at hv
          obtain ⟨b,rfl⟩ := div
          rw [pow_mul,(Fractional.primitive pn).pow_eq_one,one_pow] at hv
          exact inc v (fixed.mp hv) l
        change s.twist.YM v (l*N) x ∈ U
        rw [s.twist.support _ _ hv _ ok,LinearMap.zero_apply]
        exact U.zero_mem
      exact (show u ∈ U.comap F by rw [top]; trivial)
    rw [fractional_mode _ pn per w u k dk hx]
    exact U.zero_mem
  let D : Unit → Sample g N := fun _ => s
  let seed : Tuple D := fun _ => x
  let F : Tuple D →ₗ[ℂ] s.carrier := LinearMap.proj ()
  have inc' : Fractional.span D seed ≤ (U.comap (proj s.twist w)).comap F := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u,k,rfl⟩
    exact one k u
  intro y hy
  obtain ⟨v,hv,eq⟩ := coordinate D (Fractional.span D seed)
    (fun u k _ h => Fractional.stable D pn per seed u k h) () seed (initial D seed) ne y
  have t : proj s.twist w (v ()) ∈ U := inc' hv
  rwa [show v () = y from eq,proj_id _ _ hy] at t

theorem integral_simple (pn : 0 < N) (per : g^N = 1) {x : s.carrier}
    (hx : x ∈ Canonical.integral s.twist) (ne : x ≠ 0) (U : Submodule ℂ s.carrier)
    (inc : ∀ u i, Canonical.firstModes s.twist u i x ∈ U) :
    Canonical.integral s.twist ≤ U := by
  have e : Canonical.integral s.twist = strip s.twist 0 := by simp [Canonical.integral,strip]
  rw [e] at hx ⊢
  apply fixed_span s pn per 0 hx ne
  intro u hu l
  rw [mul_comm l]
  exact inc ⟨u,fixed_mem g hu⟩ l

#print axioms fixed_span
#print axioms integral_simple
end MonsterRoute.Branches
end

/-! Each residue really occurs. In the Fricke case this implies a
nonzero ordinary trace in every progression modulo the order. -/
noncomputable section
namespace MonsterRoute.Branches
open VOA VOA.VertexOperatorAlgebra PowerSeries Finset
set_option maxHeartbeats 800000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N : ℕ} (T : TwistedModule g N M)

open Fractional Products Heat Heat.Twining
variable (s : Sample g N)

theorem every_residue (pn : 0 < N) (ord : orderOf g = N) (sr : StronglyRational V)
    (j : ℕ) : ∃ m : ℕ, (N:ℤ) ∣ (m:ℤ)-j ∧ piece s m ≠ ⊥ := by
  have per : g^N = 1 := by rw [← ord,pow_orderOf_eq_one]
  obtain ⟨u,hu,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (every_phase sr.simple pn ord (Fractional.primitive pn) j)
  rw [phase_eq] at hu
  by_contra bad
  apply nz
  apply visible_on_bottom s pn per sr
  intro k
  by_cases ok : (k+j)%(N:ℤ) = 0
  · let F : A →ₗ[ℂ] s.carrier :=
      { toFun := fun v => s.twist.YM v k s.x
        map_add' := by intros; simp
        map_smul' := by intros; simp }
    have all : ⊤ ≤ LinearMap.ker F := by
      rw [← V.isInternal.submodule_iSup_eq_top]
      refine iSup_le fun d v hv => LinearMap.mem_ker.mpr ?_
      have t := bottom_shift s pn per hv k
      let m := (d-1)*(N:ℤ)-k
      have z : piece s m = ⊥ := by
        by_contra ne
        have nn : 0 ≤ m := le_of_not_gt (fun h => ne (negative s pn h))
        apply bad
        refine ⟨m.toNat,?_,by rwa [Int.toNat_of_nonneg nn]⟩
        rw [Int.toNat_of_nonneg nn,show m-j = (d-1)*(N:ℤ)-(k+j) by unfold m; ring]
        exact dvd_sub (dvd_mul_left _ _) (Int.dvd_of_emod_eq_zero ok)
      change s.twist.YM v k s.x ∈ piece s m at t
      rwa [z,Submodule.mem_bot] at t
    exact all (show u ∈ ⊤ from trivial)
  rw [s.twist.support _ _ hu _ ok]
  rfl

theorem live_strip (pn : 0 < N) (ord : orderOf g = N) (sr : StronglyRational V)
    (j : ℕ) : strip s.twist (s.w+(j:ℂ)/N) ≠ ⊥ := by
  obtain ⟨m,⟨i,d⟩,ne⟩ := every_residue s pn ord sr j
  have e : level s m = s.w+(j:ℂ)/N+i := by
    have nn : (N:ℂ) ≠ 0 := by exact_mod_cast pn.ne'
    have t : (m:ℂ)-j = N*i := by exact_mod_cast d
    unfold level
    push_cast
    field_simp
    linear_combination t
  intro z
  apply ne
  apply le_bot_iff.mp
  rw [← z]
  unfold piece
  rw [e]
  exact le_iSup (fun l : ℤ => s.twist.weight (s.w+(j:ℂ)/N+l)) i

open VOA.Moonshine AutMonster Canonical
set_option synthInstance.maxSize 4096
theorem fricke_support {a : Aut VnatVOA} (F : MonsterRoute.Modular.fricke a)
    (t : Sample a (orderOf a)) (j : ℕ) :
    ∃ m : ℕ, (orderOf a:ℤ) ∣ (m:ℤ)-j ∧
      PowerSeries.coeff m (1 + PowerSeries.X * ConwayNorton.mckayThompson a) ≠ 0 := by
  obtain ⟨m,d,h⟩ := every_residue t (ConwayNorton.M8.autVnat_isOfFinOrder a).orderOf_pos
    rfl moon_good.2.1 j
  rw [occupied_iff,vacuum_level,MonsterRoute.Modular.fricke_dimensions F] at h
  exact ⟨m,d,right_ne_zero_of_mul h⟩

#print axioms every_residue
#print axioms live_strip
#print axioms fricke_support
end MonsterRoute.Branches
end

/-! The generator twist splits into exactly N mutually inequivalent
simple pieces over the fixed algebra. No rationality of that fixed
algebra is needed. -/
noncomputable section
namespace MonsterRoute.Branches
open VOA VOA.VertexOperatorAlgebra PowerSeries Finset
set_option maxHeartbeats 800000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N : ℕ} (T : TwistedModule g N M)

open Fractional Products Heat
variable (s : Sample g N)

def base (a : Fin N) := s.w + (a.val:ℂ)/N
def sector (a : Fin N) := strip s.twist (base s a)

theorem distinct_weights (pn : 0 < N) {a b : Fin N} {i j : ℤ}
    (e : base s a + i = base s b + j) : a = b := by
  have nn : (N:ℂ) ≠ 0 := by exact_mod_cast pn.ne'
  unfold base at e
  have d : ((a.val:ℂ)-b.val)/N = j-i := by rw [sub_div]; linear_combination e
  rw [div_eq_iff nn] at d
  have t : (a.val:ℤ)-b.val = (j-i)*N := by exact_mod_cast d
  apply Fin.ext
  have q := congrArg (fun x : ℤ => x % (N:ℤ))
    (show (a.val:ℤ) = b.val+(j-i)*(N:ℤ) by omega)
  change (a.val:ℤ) % N = (b.val+(j-i)*(N:ℤ)) % N at q
  rw [Int.add_mul_emod_self_right,Int.emod_eq_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (by omega) (by omega)] at q
  omega

theorem shift_sector (pn : 0 < N) (per : g^N = 1) (u : A) (k : ℤ) (a : Fin N) :
    ∃ b, sector s a ≤ (sector s b).comap (s.twist.YM u k) := by
  let l := (a.val:ℤ)-k
  have pos : 0 < (N:ℤ) := by omega
  have non := Int.emod_nonneg l pos.ne'
  have lt := Int.emod_lt_of_pos l pos
  let b : Fin N := ⟨(l%N).toNat,by omega⟩
  refine ⟨b,(mode_strip s.twist pn per (base s a) u k).trans (Submodule.comap_mono ?_)⟩
  refine iSup_le fun i => ?_
  have eq : base s a - k/N+i = base s b + ((l/N+i:ℤ):ℂ) := by
    have nn : (N:ℂ) ≠ 0 := by exact_mod_cast pn.ne'
    have t : (a.val:ℤ)-k = b.val+N*(l/N) := by
      change l = ((l%N).toNat:ℤ)+_
      rw [Int.toNat_of_nonneg non,Int.emod_add_mul_ediv]
    have h : (a.val:ℂ)-k = b.val+(N:ℂ)*((l/N:ℤ):ℂ) := by exact_mod_cast t
    unfold base
    rw [Int.cast_add]
    field_simp
    linear_combination h
  rw [eq]
  exact le_iSup (fun j : ℤ => s.twist.weight (base s b+j)) (l/N+i)

theorem decompose (pn : 0 < N) (per : g^N = 1) : DirectSum.IsInternal (sector s) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro a
    have inc : (⨆ b, ⨆ (_ : b ≠ a), sector s b) ≤ (proj s.twist (base s a)).ker := by
      refine iSup_le fun b => iSup_le fun ne => iSup_le fun i x hx => LinearMap.mem_ker.mpr ?_
      rw [proj_weight _ _ hx,ite_eq_right]
      rintro ⟨j,e⟩
      exact ne (distinct_weights s pn e)
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    exact (proj_id s.twist _ hx).symm.trans (LinearMap.mem_ker.mp (inc hy))
  · let U := ⨆ a, sector s a
    have stable (u k) : U ≤ U.comap (s.twist.YM u k) := by
      refine iSup_le fun a => ?_
      obtain ⟨b,h⟩ := shift_sector s pn per u k a
      exact h.trans (Submodule.comap_mono (le_iSup (sector s) b))
    refine (s.simple U (fun u k _ h => stable u k h)).resolve_left ?_
    intro z
    let a : Fin N := ⟨0,pn⟩
    have t : s.x ∈ sector s a := by
      apply le_iSup (fun j : ℤ => s.twist.weight (base s a+j)) 0
      simpa [base,a] using s.mem
    have mem : s.x ∈ U := le_iSup (sector s) a t
    exact s.ne (by rwa [z,Submodule.mem_bot] at mem)

theorem inequivalent (pn : 0 < N) (ord : orderOf g = N) (sr : StronglyRational V)
    {a b : Fin N} (ne : a ≠ b) (L : Module.End ℂ s.carrier)
    (image : ∀ x ∈ sector s a, L x ∈ sector s b)
    (act : ∀ u, g u = u → ∀ l : ℤ, ∀ x ∈ sector s a,
      L (s.twist.YM u (l*N) x) = s.twist.YM u (l*N) (L x)) :
    sector s a ≤ L.ker := by
  have per : g^N = 1 := by rw [← ord,pow_orderOf_eq_one]
  obtain ⟨m,⟨i,d⟩,live⟩ := every_residue s pn ord sr a.val
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
  have e : level s m = base s a+i := by
    have nn : (N:ℂ) ≠ 0 := by exact_mod_cast pn.ne'
    have t : (m:ℂ)-a.val = N*i := by exact_mod_cast d
    unfold level base
    push_cast
    field_simp
    linear_combination t
  change x ∈ s.twist.weight (level s m) at hx
  rw [e] at hx
  have inc := le_iSup (fun j : ℤ => s.twist.weight (base s a+j)) i
  have h : x ∈ sector s a := inc hx
  have y : L x ∈ s.twist.weight (base s a+i) := by
    rw [Fractional.weight_iff] at hx ⊢
    have t := act V.conformalVector g.map_omega 1 x h
    rw [one_mul] at t
    rw [← t,hx,map_smul]
  have z : L x = 0 := by
    have ind := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
      (decompose s pn per)
    exact Submodule.disjoint_def.mp (ind.1.pairwiseDisjoint ne) _ (inc y) (image x h)
  refine fixed_span s pn per _ h nz _ (fun u hu l => LinearMap.mem_ker.mpr ?_)
  rw [act u hu l x h,z,map_zero]

/-- The N simple subspaces exhaust the generator twist. Each is
stable under every integral mode and is spanned from any one nonzero
vector by single modes of fixed states. See inequivalent for separation. -/
theorem generator_sectors (pn : 0 < N) (ord : orderOf g = N) (sr : StronglyRational V) :
    DirectSum.IsInternal (sector s) ∧ ∀ a : Fin N,
      sector s a ≠ ⊥ ∧
      (∀ u (l : ℤ), sector s a ≤ (sector s a).comap (s.twist.YM u (l*N))) ∧
      ∀ x ∈ sector s a, x ≠ 0 → ∀ U : Submodule ℂ s.carrier,
        (∀ u, g u = u → ∀ l : ℤ, s.twist.YM u (l*N) x ∈ U) → sector s a ≤ U := by
  have per : g^N = 1 := by rw [← ord,pow_orderOf_eq_one]
  exact ⟨decompose s pn per,fun a =>
    ⟨live_strip s pn ord sr a.val,integral_mode s.twist pn per (base s a),
      fun _ hx ne => fixed_span s pn per (base s a) hx ne⟩⟩

#print axioms generator_sectors
#print axioms decompose
#print axioms inequivalent
end MonsterRoute.Branches
end
