import PowerSectors
import Nonextension
import ChangeGenerator
import IsotropicLabels

/-! The two charges required for reflection both have genuine ground
states of the right energy. This locates the two inputs to the pairing
before constructing any products between opposite twists. -/
noncomputable section
namespace MonsterRoute.PowerSectors
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Module Fractional
open Canonical Reflection MonsterRoute.Modular
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {n i : ℕ}

def total (n : ℕ) (p q : ℤ) (w : ℂ) :=
  (p:ℂ)^2/(4*n) + (q:ℂ)^2/(4*n*factor n) + w

theorem integral_charge {A : Type} [AddCommGroup A] [Module ℂ A]
    {V : VertexOperatorAlgebra A} {g : Aut V} {s : Sample (g^i) n}
    {r : End ℂ s.carrier} (h : Lift s r) (hn : 1 < n)
    {p q : ℤ} {j : ℕ} (glued : label n p q i j ∈ glue n)
    {w x} (hx : x ∈ s.twist.weight w) (ex : x ∈ r.eigenspace (Fractional.root n ^ j))
    (nx : x ≠ 0) : ∃ k : ℤ, total n p q w = k := by
  obtain ⟨l,rfl⟩ := phase_weight s r h j hx ex nx
  obtain ⟨k,hk⟩ := glue_isotropic hn glued
  have eq := congrArg (fun z : ℚ => (z:ℂ)) hk
  push_cast at eq
  exact ⟨k+l,by unfold total; push_cast; linear_combination eq⟩

variable {g : Aut VnatVOA} {Y : Obj} {e : ExtendsFixed g Y.V}

theorem fricke_generator (hy : Good Y) (c : Cyclic n e) (cop : i.Coprime n) :
    fricke (g^i) ↔ fricke g := by
  obtain ⟨e',d⟩ := change_generator cop c
  exact not_iff_not.mp ((leech_iff_nonfricke hy d).symm.trans (leech_iff_nonfricke hy c))

private theorem weight_of_order {a : Aut VnatVOA} (ord : orderOf a = n)
    {f : ExtendsFixed a Y.V} (hy : Good Y) (d : Cyclic n f)
    (F : fricke a) (s : Sample a n) : s.w = 1 - 1/(n:ℂ) := by
  subst n
  have move : has_move a := ⟨Y,hy,f,d⟩
  exact fricke_weight move ((fricke_iff move).mp F) s

theorem generator_weight (hy : Good Y) (c : Cyclic n e) (F : fricke g)
    (cop : i.Coprime n) (s : Sample (g^i) n) : s.w = 1 - 1/(n:ℂ) := by
  obtain ⟨f,d⟩ := change_generator cop c
  exact weight_of_order d.2.1 hy d ((fricke_generator hy c cop).mpr F) s

theorem ground_turn : turn (1 - 1/(n:ℂ)) = (Fractional.root n)⁻¹ := by
  rw [sub_eq_add_neg,turn_add,show turn 1 = 1 by simpa only [Int.cast_one] using turn_int (1:ℤ),
    one_mul,turn,Fractional.root,← Complex.exp_neg]
  congr 1
  ring

/-- A charge with a specific, nonzero vector in the appropriate twist.
The index j is signed to keep the two opposite charges symmetric. -/
def GroundAt (g : Aut VnatVOA) (n i : ℕ) (j p : ℤ) : Prop :=
  label n p 0 i j ∈ glue n ∧
  ∃ (s : Sample (g^i) n) (r : End ℂ s.carrier), Row s r ∧
    s.x ∈ r.eigenspace (Fractional.root n ^ j) ∧ total n p 0 s.w = 1

theorem opposite_grounds (hy : Good Y) (c : Cyclic n e) (F : fricke g) :
    GroundAt g n 1 (-1) 2 ∧ GroundAt g n (n-1) 1 (-2) := by
  have hn := c.1
  have ord := c.2.1
  have pos : 0 < n := by omega
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have neg := (Fractional.primitive pos).ne_zero pos.ne'
  have simple : VnatVOA.IsSimple := moon_good.2.1.simple
  have cop : (n-1).Coprime n := (Nat.coprime_self_sub_left (show 1 ≤ n by omega)).mpr
    (Nat.coprime_one_left n)
  have cy := c
  obtain ⟨_,_,z,b,_,_,_,sec⟩ := c
  constructor
  · refine ⟨⟨(1,0),?_⟩,?_⟩
    · simp [winding,label]
    obtain ⟨s,r,_,row,_⟩ := sector_row hn ord simple (sec 1 (by omega) hn)
    have w := generator_weight hy (e := e) cy F (Nat.coprime_one_left n) s
    have t := row.lift.spin _ s.x s.mem
    rw [w,ground_turn,pow_one r] at t
    refine ⟨s,r,row,End.mem_eigenspace_iff.mpr (by simpa using t),?_⟩
    rw [total,w]
    push_cast
    field_simp
    ring
  · refine ⟨⟨(-1,0),?_⟩,?_⟩
    · have eq : ((n-1:ℕ) : ZMod n) = -1 := by
        rw [Nat.cast_sub (by omega),ZMod.natCast_self]
        simp
      simp [winding,label,eq]
    obtain ⟨s,r,_,row,_⟩ := sector_row hn ord simple (sec (n-1) (by omega) (by omega))
    have w := generator_weight hy (e := e) cy F cop s
    have t := congrArg r (row.lift.spin _ s.x s.mem)
    rw [w,ground_turn,← End.mul_apply,← pow_succ',Nat.sub_add_cancel (by omega),
      row.lift.period,End.one_apply,map_smul] at t
    refine ⟨s,r,row,End.mem_eigenspace_iff.mpr ?_,?_⟩
    · rw [zpow_one]
      exact (show Fractional.root n • s.x = r s.x by
        conv_lhs => rhs; rw [t]
        rw [smul_smul,mul_inv_cancel₀ neg,one_smul]).symm
    rw [total,w]
    push_cast
    field_simp
    ring

#print axioms integral_charge
#print axioms fricke_generator
#print axioms opposite_grounds
end MonsterRoute.PowerSectors
end

/-! A single nonzero matrix coefficient on the fixed algebra detects
both labels, even when weight alone cannot distinguish the columns. -/
noncomputable section
namespace MonsterRoute.PowerSectors
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Branches PowerSeries
set_option maxHeartbeats 1200000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
  {g : Aut V} {n i : ℕ} (s : Sample (g^i) n) (r : End ℂ s.carrier)

theorem detects_column (pos : 0 < n) (per : g^n = 1) (act : Implements s r)
    {a b : ℂ} (na : a ≠ 0) (nb : b ≠ 0)
    {x y} (hx : r x = a • x) (hy : r y = b • y)
    (f d : s.carrier →ₗ[ℂ] ℂ) (nz : f x ≠ 0)
    (eq : ∀ u, g u = u → ∀ l : ℤ, f (s.twist.YM u (l*n) x) = d (s.twist.YM u (l*n) y)) :
    a = b := by
  have nx : x ≠ 0 := fun h => nz (by rw [h,map_zero])
  have read_eq : f x = d y := by
    have t := eq V.vacuum g.map_vacuum (-1)
    simpa [s.twist.vacuum_YM] using t
  have ny : y ≠ 0 := fun h => nz (by rw [read_eq,h,map_zero])
  let D := fun _ : Bool => s
  let seed : Tuple D := fun j => if j then x else y
  let U := Fractional.span D seed
  let p : Tuple D →ₗ[ℂ] s.carrier := LinearMap.proj true
  let q : Tuple D →ₗ[ℂ] s.carrier := LinearMap.proj false
  have rel : U ≤ (f.comp ((projects r n a).comp p) - d.comp ((projects r n b).comp q)).ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u,k,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.sub_apply,sub_eq_zero]
    change f (projects r n a (s.twist.YM u k x)) = d (projects r n b (s.twist.YM u k y))
    have h := average_mode s r act na hx 1 u k
    have t := average_mode s r act nb hy 1 u k
    rw [one_mul] at h t
    rw [h,t]
    have fixed' := fixed.mp (avg_mem per one_ne_zero (one_pow n) u)
    rcases fixed_index s fixed' k with ⟨l,rfl⟩|z
    · exact eq _ fixed' _
    rw [z,LinearMap.zero_apply,LinearMap.zero_apply,map_zero,map_zero]
  have ker : ∀ v ∈ U, v false = 0 → v true = 0 := by
    intro v hv e
    by_contra ne
    let K := U ⊓ q.ker
    have per' : (g^i)^n = 1 := by rw [pow_right_comm,per,one_pow]
    have stable : ∀ u k w, w ∈ K → op D u k w ∈ K := by
      intro u k w hw
      refine ⟨Fractional.stable D pos per' seed u k hw.1,LinearMap.mem_ker.mpr ?_⟩
      change s.twist.YM u k (w false) = 0
      rw [show w false = 0 from hw.2,map_zero]
    obtain ⟨w,hw,h⟩ := coordinate D K stable true v ⟨hv,e⟩ ne x
    have t := sub_eq_zero.mp (LinearMap.mem_ker.mp (rel hw.1))
    change f (projects r n a (w true)) = d (projects r n b (w false)) at t
    rw [show w false = 0 from hw.2,show w true = x from h,map_zero,map_zero,keeps pos na hx] at t
    exact nz t
  obtain ⟨c,hc⟩ := graph_scalar s pos per seed ny ker
  change x = c • y at hc
  have h : r x = b • x := by rw [hc,map_smul,hy,smul_comm]
  by_contra ne
  exact smul_ne_zero (sub_ne_zero.mpr ne) nx (by rw [sub_smul,← hx,h,sub_self])

/-- A nonidentity power cannot have the reading of an ordinary state,
even when we test only states fixed by the entire cyclic group. -/
theorem detects_ordinary (simple : V.IsSimple) (pos : 0 < n) (ord : orderOf g = n)
    (x : s.carrier) (y : A) (f : s.carrier →ₗ[ℂ] ℂ) (d : A →ₗ[ℂ] ℂ) (nz : f x ≠ 0)
    (eq : ∀ w, g w = w → ∀ l : ℤ, f (s.twist.YM w (l*n) x) = d (V.smul w l y)) :
    n ∣ i := by
  have pr := Fractional.primitive pos
  have per : g^n = 1 := by rw [← ord,pow_orderOf_eq_one]
  have nb := pr.ne_zero pos.ne'
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show part g (Fractional.root n) ≠ ⊥ by simpa using Branches.every_phase simple pos ord pr 1)
  obtain ⟨u,hu,fix,m,nonzero⟩ := probe s.twist simple pos per x f nz nb pr.pow_eq_one hv nv
  let p := (g^i : Aut V)
  have ph : u ∈ p.twistedEigenspace n ((n-1)*i) := by
    rw [← Fractional.phase_eq,Products.mem,power hu,pow_mul]
    have inv : Fractional.root n ^ (n-1) = (Fractional.root n)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ,Nat.sub_add_cancel pos,pr.pow_eq_one]
    rw [inv]
  obtain ⟨r₀,hr⟩ := V.toPreVertexAlgebra.smul_eventually_zero u v
  let b := max r₀ m
  have cut : ∀ k > b, V.smul u k v = 0 := fun k hk => hr k (by unfold b at hk; omega)
  let t := m-b-1
  have live := read_ne s.twist x f u v m b (by unfold b; omega) nonzero
  have same : Branches.read s.twist x f u v b t = plain V y d u v b t := by
    ext k
    rw [Branches.read,plain,coeff_mk,coeff_mk,eq _ (fix _)]
  obtain ⟨k,hk,P₁⟩ := clears s.twist pos ph x f v b t cut
  obtain ⟨l,P₂⟩ := integral_branch (V := V) y d u v b t cut
  rw [← same] at P₂
  obtain ⟨z,hz⟩ := distinct live P₁ P₂
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have e := phase_equal (a := (n-1)*i) (b := 0) (l := l*n) pos hk (by simp)
    ⟨z,by push_cast; rw [mul_div_cancel_right₀ _ nn]; exact hz⟩
  have h := pr.dvd_of_pow_eq_one _ (by simpa using e : Fractional.root n ^ ((n-1)*i) = 1)
  exact ((Nat.coprime_self_sub_left pos).mpr (Nat.coprime_one_left n)).symm.dvd_of_dvd_mul_left h

#print axioms detects_column
#print axioms detects_ordinary
end MonsterRoute.PowerSectors
end

/-! Two families of genuine products on the square of phases.
The original algebra acts across every row by twisted modes. Down
column zero, transport the products of the destination by the actual
sector projections. Both products span their specified output pieces. -/
noncomputable section
namespace MonsterRoute.PowerSectors
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B} {g : Aut V}
  {n i : ℕ} {a b c : ℂ}

variable {s : Sample (g^i) n} {r : End ℂ s.carrier}

/-- The horizontal products shift phase, and a nonzero right input
already suffices to span the target by varying the left input and mode. -/
theorem across (pos : 0 < n) (per : g^n = 1) (h : Lift s r)
    (na : a ≠ 0) (nb : b ≠ 0) (ra : a^n = 1)
    {x} (hx : x ∈ r.eigenspace b) (nx : x ≠ 0) :
    Submodule.span ℂ {y | ∃ u ∈ part g a, ∃ k, y = s.twist.YM u k x} =
      r.eigenspace (a*b) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨u,hu,k,rfl⟩
    apply End.mem_eigenspace_iff.mpr
    rw [h.act _ _ _,mem.mp hu,End.mem_eigenspace_iff.mp hx]
    simp [smul_smul,mul_comm]
  exact phase_modes s r pos per h.act na nb ra (End.mem_eigenspace_iff.mp hx) nx _
    (fun u hu k => Submodule.subset_span ⟨u,hu,k,rfl⟩)

variable {z : Aut W}
variable {M : Type} [AddCommGroup M] [Module ℂ M]

/-- The projection of the destination onto a selected twist space
restricts to an equivalence, even for a nonprimitive phase. -/
theorem column_equiv (pos : 0 < n) (per : z^n = 1) (na : a ≠ 0) (ra : a^n = 1)
    (P : B →ₗ[ℂ] M) (act : ∀ x, P (z x) = a • P x)
    (inj : ∀ x, z x = a • x → P x = 0 → x = 0)
    {S : Submodule ℂ M} (im : LinearMap.range P = S) :
    ∃ E : part z a ≃ₗ[ℂ] S, ∀ x, (E x).val = P x.val := by
  let F : part z a →ₗ[ℂ] S := (P.comp (part z a).subtype).codRestrict S
    (fun x => im.le (LinearMap.mem_range_self P x.val))
  have one : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    exact Subtype.ext (inj _ (mem.mp x.property) (congrArg Subtype.val (LinearMap.mem_ker.mp hx)))
  have onto : Function.Surjective F := by
    intro y
    obtain ⟨v,hv⟩ := im.ge y.property
    have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    have eq (k : ℕ) : P ((z^k) v) = a^k • P v := by
      induction k with
      | zero => rw [pow_zero,pow_zero,one_smul]; rfl
      | succ k ih => rw [pow_succ',Aut.mul_apply,act,ih,smul_smul,pow_succ']
    refine ⟨⟨avg z n a v,avg_mem per na ra v⟩,Subtype.ext ?_⟩
    change P (avg z n a v) = y.val
    rw [← hv]
    simp only [avg_val,map_smul,map_sum,eq,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ na),
      one_smul,Finset.sum_const,Finset.card_range,← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ nn]
  exact ⟨LinearEquiv.ofBijective F ⟨one,onto⟩,fun _ => rfl⟩

/-- Every row comes with the prescribed identification of column zero.
The identification commutes with all modes of the common algebra. -/
theorem column (hn : 1 < n) (ord : orderOf g = n) (simple : V.IsSimple)
    {e : ExtendsFixed g W} (per : z^n = 1) (na : a ≠ 0) (ra : a^n = 1)
    (edge : Sector n i e z a) :
    ∃ (t : Sample (g^i) n) (R : End ℂ t.carrier)
      (E : part z a ≃ₗ[ℂ] piece t R ⟨0,by omega⟩),
      Row t R ∧ ∀ u l (x y : part z a), y.val = W.smul (e.f u) l x.val →
        (E y).val = t.twist.YM u.val ((n:ℤ)*l) (E x).val := by
  obtain ⟨t,R,P,row,im,act,phase,inj⟩ := sector_row hn ord simple edge
  obtain ⟨E,h⟩ := column_equiv (by omega) per na ra P phase inj im
  exact ⟨t,R,E,row,fun u l x y eq => by rw [h,h,eq,act]⟩

variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]

/-- Allow arbitrary coordinates in the three spaces. This includes
products returning to the fixed algebra and sums wrapping modulo n. -/
def down (I : part z a ≃ₗ[ℂ] X) (J : part z b ≃ₗ[ℂ] Y)
    (K : part z c ≃ₗ[ℂ] Z) (sum : a*b = c) (l : ℤ) : X →ₗ[ℂ] Y →ₗ[ℂ] Z :=
  let m := fun (x : X) (y : Y) => K ⟨W.smul (I.symm x).val l (J.symm y).val,by
    rw [← sum]; exact multiply (I.symm x).property (J.symm y).property l⟩
  have addL : ∀ x x' y, m (x+x') y = m x y + m x' y := by
    intro x x' y
    unfold m
    rw [← map_add]
    congr 1
    apply Subtype.ext
    simp [PreVertexAlgebra.smul_add_left]
  have smulL : ∀ d : ℂ, ∀ x y, m (d • x) y = d • m x y := by
    intro d x y
    unfold m
    rw [← map_smul]
    congr 1
    apply Subtype.ext
    simp [PreVertexAlgebra.smul_smul_left]
  { toFun := fun x =>
      { toFun := m x
        map_add' := by
          intro y y'
          unfold m
          rw [← map_add]
          congr 1
          apply Subtype.ext
          simp [PreVertexAlgebra.smul_add_right]
        map_smul' := by
          intro d y
          unfold m
          rw [RingHom.id_apply,← map_smul]
          congr 1
          apply Subtype.ext
          simp [PreVertexAlgebra.smul_smul_right] }
    map_add' := fun x x' => LinearMap.ext (addL x x')
    map_smul' := fun d x => LinearMap.ext (smulL d x) }

theorem down_span (simple : W.IsSimple) (pos : 0 < n) (per : z^n = 1)
    (na : a ≠ 0) (nb : b ≠ 0) (ra : a^n = 1)
    (I : part z a ≃ₗ[ℂ] X) (J : part z b ≃ₗ[ℂ] Y)
    (K : part z c ≃ₗ[ℂ] Z) (sum : a*b = c) {y : Y} (ny : y ≠ 0) :
    Submodule.span ℂ {v | ∃ x l, v = down I J K sum l x y} = ⊤ := by
  subst c
  let S := Submodule.span ℂ {v | ∃ x l, v = down I J K rfl l x y}
  have ne : (J.symm y).val ≠ 0 := by
    intro e
    exact ny (J.symm.injective (by rw [map_zero]; exact Subtype.ext e))
  have inc : part z (a*b) ≤ (S.comap K.toLinearMap).map (part z (a*b)).subtype := by
    apply phase_span simple pos per na nb ra (J.symm y).property ne
    intro u hu l
    let x : part z a := ⟨u,hu⟩
    let v : part z (a*b) := ⟨_,multiply hu (J.symm y).property l⟩
    refine ⟨v,?_,rfl⟩
    change K v ∈ S
    apply Submodule.subset_span
    refine ⟨I x,l,?_⟩
    change K v = K ⟨W.smul (I.symm (I x)).val l (J.symm y).val,_⟩
    apply congrArg K
    apply Subtype.ext
    simp [v,x]
  apply eq_top_iff.mpr
  intro w _
  obtain ⟨v,hv,eq⟩ := inc (K.symm w).property
  have t : v = K.symm w := Subtype.ext eq
  change K v ∈ S at hv
  rwa [t,K.apply_symm_apply] at hv

#print axioms across
#print axioms column
#print axioms down_span
end MonsterRoute.PowerSectors
end
