import AxisLocality
import PrimitiveMatch
import SectorGap

/-! Two leading coefficients suffice to return to the vacuum.
Both are obtained from the actual edge. At a leading coefficient no
positive oscillator degree can contribute to the charged product. -/
noncomputable section
namespace MonsterRoute.PowerSectors
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
  {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}

def Leads {M : Type} [Zero M] (f : ℤ → M) (k : ℤ) : Prop :=
  f k ≠ 0 ∧ ∀ l, k < l → f l = 0

private theorem last_live {M : Type} [Zero M] (f : ℤ → M)
    (cut : ∃ d, ∀ k, d ≤ k → f k = 0) (live : ∃ k, f k ≠ 0) : ∃ k, Leads f k := by
  classical
  obtain ⟨d,hd⟩ := cut
  have h : ∃ t : ℕ, f (d-t) ≠ 0 := by
    obtain ⟨k,hk⟩ := live
    have : k < d := lt_of_not_ge fun w => hk (hd k w)
    exact ⟨(d-k).toNat,by rwa [show d-((d-k).toNat:ℤ) = k by omega]⟩
  refine ⟨_,Nat.find_spec h,fun l hl => ?_⟩
  by_cases le : d ≤ l
  · exact hd l le
  by_contra ne
  have t := Nat.find_min' h (m := (d-l).toNat) (by rwa [show d-((d-l).toNat:ℤ) = l by omega])
  omega

private def zeroPart (W : VertexOperatorAlgebra B) : B →ₗ[ℂ] W.grading 0 :=
  letI := DirectSum.IsInternal.chooseDecomposition W.grading W.isInternal
  (DirectSum.component ℂ ℤ (fun j => W.grading j) 0).comp
    (DirectSum.decomposeLinearEquiv W.grading).toLinearMap

private theorem zeroPart_vac : zeroPart W W.vacuum = ⟨W.vacuum,W.vacuum_mem⟩ := by
  let := DirectSum.IsInternal.chooseDecomposition W.grading W.isInternal
  apply Subtype.ext
  unfold zeroPart
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,DirectSum.decomposeLinearEquiv_apply,
    ← DirectSum.apply_eq_component]
  exact DirectSum.decompose_of_mem_same W.grading W.vacuum_mem

private theorem off {d : ℤ} {v} (hv : v ∈ W.grading d) (ne : d ≠ 0) :
    zeroPart W v = 0 := by
  classical
  let := DirectSum.IsInternal.chooseDecomposition W.grading W.isInternal
  change DirectSum.component ℂ ℤ (fun j => W.grading j) 0
    (DirectSum.decomposeLinearEquiv W.grading v) = 0
  rw [show DirectSum.decomposeLinearEquiv W.grading v = DirectSum.decompose W.grading v from rfl,
    ← DirectSum.apply_eq_component]
  exact Subtype.ext (DirectSum.decompose_of_mem_ne W.grading hv ne)

/-- Every nonzero homogeneous vector can be sent exactly to the vacuum
by a single homogeneous mode of inverse phase. All higher modes vanish. -/
theorem vacuum_lead (simple : W.IsSimple) (vac : W.vacuum ≠ 0) (pos : 0 < n)
    (per : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    {w d} (ph : w ∈ part z b) (wt : w ∈ W.grading d) (nw : w ≠ 0) :
    ∃ (t : ℤ) (v : B), v ∈ W.grading t ∧ v ∈ part z b⁻¹ ∧
      Leads (fun l => W.smul v l w) (t+d-1) ∧ W.smul v (t+d-1) w = W.vacuum := by
  let p := zeroPart W
  have ra : (b⁻¹)^n = 1 := by rw [inv_pow,rb,inv_one]
  have ex : ∃ t v, v ∈ W.grading t ∧ v ∈ part z b⁻¹ ∧ ∃ l, p (W.smul v l w) ≠ 0 := by
    by_contra! no
    have sub : part z (b⁻¹*b) ≤ p.ker := by
      apply phase_span simple pos per (inv_ne_zero nb) nb ra ph nw
      intro v hv l
      exact by_part pos per (inv_ne_zero nb) ra (fun v => p (W.smul v l w) = 0)
        (fun t u hu au => no t u hu au l)
        (fun x y hx hy => by rw [PreVertexAlgebra.smul_add_left,map_add,hx,hy,add_zero]) hv
    have e := LinearMap.mem_ker.mp (sub (show W.vacuum ∈ part z (b⁻¹*b) by
      rw [inv_mul_cancel₀ nb]; exact fixed.mpr z.map_vacuum))
    have id : p W.vacuum = ⟨W.vacuum,W.vacuum_mem⟩ :=
      zeroPart_vac
    exact vac (congrArg Subtype.val (id.symm.trans e))
  obtain ⟨t,v,hv,pv,l,nz⟩ := ex
  have m := W.smul_mem_grading hv wt l
  have eq : t+d-l-1 = 0 := by_contra fun ne => nz (off m ne)
  rw [eq] at m
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (W.vacuum_grade.le m)
  have nc : c ≠ 0 := fun e => nz (by rw [← hc,e,zero_smul,map_zero])
  have hit : W.smul (c⁻¹ • v) (t+d-1) w = W.vacuum := by
    rw [PreVertexAlgebra.smul_smul_left,show t+d-1 = l by omega,← hc,inv_smul_smul₀ nc]
  refine ⟨t,_,(W.grading t).smul_mem c⁻¹ hv,(part z b⁻¹).smul_mem _ pv,
    ⟨fun h => vac (hit.symm.trans h),fun j hj => ?_⟩,hit⟩
  have h := W.smul_mem_grading ((W.grading t).smul_mem c⁻¹ hv) wt j
  rwa [W.positivity _ (by omega),Submodule.mem_bot] at h

variable {s : Sample (g^i) n} {r : End ℂ s.carrier}

theorem first_lead (pos : 0 < n) (per : g^n = 1) (row : Row s r)
    (na : a ≠ 0) (ra : a^n = 1) (hx : r s.x = a • s.x) :
    ∃ d u, u ∈ V.grading d ∧ u ∈ part g a⁻¹ ∧ ∃ k, Leads (fun l => s.twist.YM u l s.x) k := by
  have ri : (a⁻¹)^n = 1 := by rw [inv_pow,ra,inv_one]
  by_contra! no
  have sub : r.eigenspace (a⁻¹*a) ≤ ⊥ := by
    apply phase_modes s r pos per row.lift.act (inv_ne_zero na) na ri hx s.ne
    intro u hu k
    apply by_part pos per (inv_ne_zero na) ri (fun u => s.twist.YM u k s.x = 0) _ _ hu
    · intro d v hv av
      by_contra ne
      obtain ⟨l,hl⟩ := last_live _ (s.twist.truncation v s.x) ⟨k,ne⟩
      exact no d v hv av l hl
    · intro x y h t
      simp [h,t]
  exact row.live ⟨0,pos⟩ (eq_bot_iff.mpr (by simpa [piece,inv_mul_cancel₀ na] using sub))

#print axioms vacuum_lead
#print axioms first_lead

/-- The two highest live modes travel from the actual lowest vector
to a homogeneous vector of the destination and then to its vacuum. -/
def Journey (s : Sample (g^i) n) (P : B →ₗ[ℂ] s.carrier) (z : Aut W) (a b : ℂ) : Prop :=
  ∃ d u, u ∈ V.grading d ∧ u ∈ part g a⁻¹ ∧
    ∃ k, Leads (fun l => s.twist.YM u l s.x) k ∧
    ∃ m w, w ∈ W.grading m ∧ w ∈ part z b ∧ s.w + d - (k:ℂ)/n - 1 = m ∧ P w = s.twist.YM u k s.x ∧
    ∃ t v, v ∈ W.grading t ∧ v ∈ part z b⁻¹ ∧
      Leads (fun l => W.smul v l w) (t+m-1) ∧ W.smul v (t+m-1) w = W.vacuum

theorem journey {e : ExtendsFixed g W} {P : B →ₗ[ℂ] s.carrier}
    (simple : W.IsSimple) (vac : W.vacuum ≠ 0) (pos : 0 < n)
    (per : g^n = 1) (pz : z^n = 1)
    (na : a ≠ 0) (ra : a^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    (row : Row s r) (im : LinearMap.range P = piece s r ⟨0,pos⟩)
    (act : ∀ u j x, P (W.smul (e.f u) j x) = s.twist.YM u.val ((n:ℤ)*j) (P x))
    (ph : ∀ x, P (z x) = b • P x) (inj : ∀ x, z x = b • x → P x = 0 → x = 0)
    (hx : r s.x = a • s.x) : Journey s P z a b := by
  obtain ⟨d,u,du,hu,k,hk⟩ := first_lead pos per row na ra hx
  let y := s.twist.YM u k s.x
  have zero : y ∈ piece s r ⟨0,pos⟩ := by
    apply End.mem_eigenspace_iff.mpr
    change r (s.twist.YM u k s.x) = Fractional.root n ^ (0:ℕ) • _
    rw [row.lift.act,mem.mp hu,hx]
    simp [smul_smul,na,y]
  have per' : (g^i)^n = 1 := by rw [pow_right_comm,per,one_pow]
  have wt := Fractional.shifts s.twist pos per' du s.mem k
  obtain ⟨m,eq⟩ := row.weight ⟨0,pos⟩ _ _ wt zero hk.1
  simp at eq
  rw [eq] at wt
  obtain ⟨w,mw,bw,eqw⟩ := lift_weight pos pz nb rb e s.twist P act ph inj m (im.ge zero) wt
  have nw : w ≠ 0 := fun h => hk.1 (eqw.symm.trans (by rw [h,map_zero]))
  exact ⟨d,u,du,hu,k,hk,m,w,mw,bw,eq,eqw,vacuum_lead simple vac pos pz nb rb bw mw nw⟩

open VOA.Moonshine AutMonster MonsterRoute.Modular
variable {Y : Obj} {g₀ : Aut VnatVOA} {e : ExtendsFixed g₀ Y.V}

theorem fricke_return (hy : Good Y) (cy : Cyclic n e) (F : fricke g₀) :
    ∃ (z : Aut Y.V) (b : ℂ) (s : Sample (g₀^1) n) (r : End ℂ s.carrier)
      (P : Y.A →ₗ[ℂ] s.carrier),
      IsPrimitiveRoot b n ∧ orderOf z = n ∧ Row s r ∧
      LinearMap.range P = piece s r ⟨0,lt_trans zero_lt_one cy.1⟩ ∧
      s.w = 1 - 1/(n:ℂ) ∧ r s.x = (Fractional.root n)⁻¹ • s.x ∧
      Journey s P z (Fractional.root n)⁻¹ b := by
  have c := cy
  obtain ⟨hn,ord,z,b,pr,oz,_,sec⟩ := cy
  have pos := lt_trans zero_lt_one hn
  have edge := sec 1 (by omega) hn
  rw [pow_one b] at edge
  obtain ⟨s,r,P,row,im,act,ph,inj⟩ := sector_row hn ord moon_good.2.1.simple edge
  have w := generator_weight hy (e := e) c F (Nat.coprime_one_left n) s
  have t := row.lift.spin _ s.x s.mem
  rw [w,ground_turn,pow_one r] at t
  have root := Fractional.primitive pos
  refine ⟨z,b,s,r,P,pr,oz,row,im,w,t,?_⟩
  exact journey (e := e) hy.2.1.simple hy.1 pos
    (by rw [← ord,pow_orderOf_eq_one]) (by rw [← oz,pow_orderOf_eq_one])
    (inv_ne_zero (root.ne_zero pos.ne')) (by rw [inv_pow,root.pow_eq_one,inv_one])
    (pr.ne_zero pos.ne') pr.pow_eq_one row im act ph inj t

#print axioms journey
#print axioms fricke_return

end MonsterRoute.PowerSectors
end
/-! Charge the two products on inputs without oscillators.
For creation operators H(1), H(2), ... the coefficient of degree j in
exp(sum H(d) z^d/d) is obtained by the logarithmic derivative recursion.
Only the constant coefficient is needed for the return. -/
noncomputable section
namespace MonsterRoute.PowerSectors
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Gluing
set_option maxHeartbeats 1300000
variable {M A B H : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B] [AddCommGroup H] [Module ℂ H]

def creationSeries (h : ℕ → End ℂ A) : ℕ → End ℂ A
  | 0 => 1
  | d+1 => ((d+1:ℕ):ℂ)⁻¹ • ∑ j ∈ Finset.range (d+1),
      h (j+1) * creationSeries h (d-j)
termination_by d => d
decreasing_by omega

/-- The bare mode used at oscillator degree j has numerator k+nj.
The embedding places the output at the sum of the two charges. -/
def dressed (n : ℕ) (h : ℕ → End ℂ A) (put : M →ₗ[ℂ] A) (f : ℤ → M) (k : ℤ) : A :=
  ∑ᶠ j : ℕ, creationSeries h j (put (f (k+n*j)))

theorem finite_dressing (n : ℕ) (pos : 0 < n) (h : ℕ → End ℂ A) (put : M →ₗ[ℂ] A)
    (f : ℤ → M) (cut : ∃ d, ∀ l, d ≤ l → f l = 0) (k : ℤ) :
    (Function.support (fun j : ℕ => creationSeries h j (put (f (k+n*j))))).Finite := by
  obtain ⟨d,hd⟩ := cut
  refine (Finset.finite_toSet (Finset.range (d-k).toNat)).subset ?_
  intro j live
  change creationSeries h j (put (f (k+n*j))) ≠ 0 at live
  simp only [Finset.mem_coe,Finset.mem_range]
  have le : (j:ℤ) ≤ (n:ℤ)*j := by
    simpa using mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ n by omega) (Int.natCast_nonneg j)
  by_contra ne
  exact live (by rw [hd _ (by omega),map_zero,map_zero])

theorem dressed_lead {n : ℕ} (pos : 0 < n) (h : ℕ → End ℂ A) (put : M →ₗ[ℂ] A)
    {f : ℤ → M} {k} (lead : Leads f k) : dressed n h put f k = put (f k) := by
  unfold dressed
  rw [finsum_eq_single _ 0]
  · simp [creationSeries]
  intro j ne
  have p : 0 < (n:ℤ)*j := mul_pos (by omega) (by omega)
  rw [lead.2 _ (by omega),map_zero,map_zero]

variable {V : VertexOperatorAlgebra B} {W : VertexOperatorAlgebra H} {g : Aut V}
  {z : Aut W} {n : ℕ} {a b : ℂ} {s : Sample (g^1) n} {P : H →ₗ[ℂ] s.carrier}

/-- With first charges 2 and -1 the dot product is -1/n.
Consequently numerator k corresponds to the integral mode (k+1)/n. -/
theorem charged_index (pos : 0 < n) (d m k : ℤ)
    (eq : 1 - 1/(n:ℂ) + d - (k:ℂ)/n - 1 = m) : (d-m)*(n:ℤ)-1 = k := by
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  field_simp at eq
  have t : ((d:ℂ)-m)*n-1 = k := by linear_combination (norm := ring_nf) eq
  exact_mod_cast t

/-- These two coefficients of the charged products are forced before
choosing any multiplication between different nonzero twist rows.
The second pair of opposite charges has dot product -2. -/
theorem dressed_journey (pos : 0 < n) (weight : s.w = 1 - 1/(n:ℂ))
    (path : Journey s P z a b)
    (h k : ℕ → End ℂ A) (column : s.carrier →ₗ[ℂ] A) (neutral : H →ₗ[ℂ] A) :
    ∃ d u, u ∈ V.grading d ∧ u ∈ part g a⁻¹ ∧
      ∃ m w, w ∈ W.grading m ∧ w ∈ part z b ∧ P w ≠ 0 ∧
      dressed n h column (fun j => s.twist.YM u j s.x) ((d-m)*n-1) = column (P w) ∧
      ∃ t v, v ∈ W.grading t ∧ v ∈ part z b⁻¹ ∧
        dressed 1 k neutral (fun j => W.smul v j w) ((t+m+1)-2) = neutral W.vacuum := by
  obtain ⟨d,u,du,pu,l,hl,m,w,mw,bw,eq,ew,t,v,tv,pv,top,hit⟩ := path
  rw [weight] at eq
  refine ⟨d,u,du,pu,m,w,mw,bw,fun t => hl.1 (ew.symm.trans t),?_,t,v,tv,pv,?_⟩
  · rw [charged_index pos d m l eq,dressed_lead pos h column hl,ew]
  · rw [show t+m+1-2 = t+m-1 by omega,dressed_lead (by decide : 0 < 1) k neutral top]
    exact congrArg neutral hit


variable {G : Type} [AddCommGroup G] [Fintype G] {D : Fields G A} (C : Conformal D)

/-- Only the charged actions of ordinary states and of destination states
on column zero are needed. Arbitrary nonzero phase factors are allowed.
There is no condition on any mixed product in this return lemma. -/
theorem charged_return (pos : 0 < n) (weight : s.w = 1 - 1/(n:ℂ))
    (path : Journey s P z a b)
    (h k : ℕ → End ℂ A) (column : s.carrier →ₗ[ℂ] A) (neutral : H →ₗ[ℂ] A)
    (unit : neutral W.vacuum = C.vac) (e : A) (hom : ∃ i, D.proj i e = e)
    (across_axis : ∀ u ∈ part g a⁻¹, ∃ i x, D.proj i x = x ∧ ∃ c : ℂ, c ≠ 0 ∧
      ∀ l : ℤ, mode (D.Y x) l e =
        c • dressed n h column (fun j => s.twist.YM u j s.x) (l*n-1))
    (down_axis : ∀ w ∈ part z b, P w ≠ 0 → ∀ v ∈ part z b⁻¹,
      ∃ i y, D.proj i y = y ∧ ∃ c : ℂ, c ≠ 0 ∧
        ∀ l : ℤ, mode (D.Y y) l (column (P w)) =
          c • dressed 1 k neutral (fun j => W.smul v j w) (l-2)) :
    returnsVacuum C e := by
  obtain ⟨d,u,_,pu,m,w,_,bw,nw,one,t,v,_,pv,two⟩ :=
    dressed_journey pos weight path h k column neutral
  obtain ⟨i,he⟩ := hom
  obtain ⟨j,x,hx,c,nc,first⟩ := across_axis u pu
  obtain ⟨l,y,hy,f,nf,second⟩ := down_axis w bw nw v pv
  have p := first (d-m)
  have q := second (t+m+1)
  rw [one] at p
  rw [two,unit] at q
  intro I mem step
  have r := step l (j+i) y _ hy (D.shifts j i x e hx he _)
    (step j i x e hx he mem (d-m)) (t+m+1)
  change mode (D.Y y) (t+m+1) (mode (D.Y x) (d-m) e) ∈ I at r
  rw [p,map_smul,q,smul_smul] at r
  have back := I.smul_mem (c*f)⁻¹ r
  rwa [inv_smul_smul₀ (mul_ne_zero nc nf)] at back

#print axioms charged_return

#print axioms finite_dressing
#print axioms dressed_lead
#print axioms dressed_journey
end MonsterRoute.PowerSectors
end
