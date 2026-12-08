import VerticalModes

/-! Actual return maps from the data of one realized sector. The three
Möbius operators act correctly on every homogeneous input pair. No
associativity between different rows is asserted here. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}


abbrev ReturnMap (s : Sample (g^i) n) (B : Type) [AddCommGroup B] [Module ℂ B] :=
  ℤ → B →ₗ[ℂ] s.carrier →ₗ[ℂ] A

structure Covariant (s : Sample (g^i) n) (r : End ℂ s.carrier)
    (z : Aut W) (a b : ℂ) (D : ℕ) (Z : ReturnMap s B) : Prop where
  cut : ∀ y x, ∃ K, ∀ p ≥ K, Z p y x = 0
  laws : ∀ (m : ℤ) (h : ℂ) y, y ∈ part z b⁻¹ → y ∈ W.grading m →
    ∀ x, r x = a • x → x ∈ s.twist.weight h → ∀ p : ℤ,
    Z p (W.L (-1) y) x = -((p:ℂ)/D) • Z (p-D) y x ∧
    Z p y (raise s x) = V.L (-1) (Z p y x) + ((p:ℂ)/D) • Z (p-D) y x ∧
    V.L 1 (Z p y x) = (2*(m:ℂ)-p/D-2) • Z (p+D) y x +
      Z p (W.L 1 y) x + Z p y (lower s x)
  support : ∀ (m : ℤ) (h : ℂ) y, y ∈ part z b⁻¹ → y ∈ W.grading m →
    ∀ x, r x = a • x → x ∈ s.twist.weight h → ∀ p : ℤ,
    Z p y x ≠ 0 → ∃ d : ℕ, (p:ℂ) = D*((m:ℂ)+h-d-1) ∧
      Z p y x ∈ V.grading d ∧ Z p y x ∈ part g a
  live : ∀ (m : ℤ) (h : ℂ) y, y ∈ part z b⁻¹ → y ∈ W.grading m →
    ∀ x, r x = a • x → x ∈ s.twist.weight h → y ≠ 0 → x ≠ 0 →
    (∀ d : ℕ, ∃ p : ℤ, (p:ℂ) = D*((m:ℂ)+h-d-1)) → ∃ p, Z p y x ≠ 0

theorem offset (pos : 0 < n) (data : ThreePoints F Q s r P z b)
    (na : a ≠ 0) (ra : a^n = 1) {y m x h}
    (hy : y ∈ part z b⁻¹) (my : y ∈ W.grading m)
    (hx : r x = a • x) (wx : x ∈ s.twist.weight h) (ny : y ≠ 0) (nx : x ≠ 0) :
    ∃ k : ℤ, (k:ℂ)/n = h-m-1 := by
  obtain ⟨_,_,live,wt⟩ := (data a na ra).choose_spec y hy x hx
  obtain ⟨l,t,ne⟩ := live nx ny
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  refine ⟨l-t*n,?_⟩
  push_cast
  rw [sub_div,mul_div_cancel_right₀ _ nn]
  linear_combination -(wt _ _ wx my l t ne)

theorem covariant (pos : 0 < n) (per : g^n = 1)
    (data : ThreePoints F Q s r P z b) (na : a ≠ 0) (ra : a^n = 1)
    (pass : Passage s r P z b) (iv : F.IsFullyInvariant) (rd : F.leftRadical = ⊥)
    {D : ℕ} (pd : 0 < D) :
    Covariant s r z a b D (modes W s D (vertical W s pos per (tensorAt data na ra))) := by
  refine ⟨mode_cut _ _ _ _,?_,?_,?_⟩
  · intro m h y hy my x hx wx p
    by_cases ny : y = 0
    · subst y; simp
    by_cases nx : x = 0
    · subst x; simp
    obtain ⟨k,base⟩ := offset pos data na ra hy my hx wx ny nx
    exact ⟨mode_dy pos per data na ra pass hy hx my wx base pd p iv rd,
      mode_dx pos per data na ra pass hy hx my wx base pd p iv rd,
      mode_lower pos per data na ra pass hy hx my wx base pd p⟩
  · intro m h y hy my x hx wx p nz
    by_cases e : ∃ t, Fits n D m h p t
    · obtain ⟨⟨k,d⟩,fit⟩ := e
      refine ⟨d,fit.2,?_⟩
      rw [mode_eq pos pd _ my wx fit]
      exact vertical_grade pos per data na ra pass hy hx my wx fit.1 d
    exact False.elim (nz (mode_zero _ my wx (not_exists.mp e)))
  · intro m h y hy my x hx wx ny nx grid
    obtain ⟨k,base⟩ := offset pos data na ra hy my hx wx ny nx
    obtain ⟨d,nd⟩ := vertical_live pos per data na ra pass hy hx my wx base ny nx
    obtain ⟨p,hp⟩ := grid d
    exact ⟨p,by rw [mode_eq pos pd _ my wx (k := k) (d := d) ⟨base,hp⟩]; exact nd⟩

/-- The native denominator n always sees every nonzero homogeneous pair. -/
theorem native_live (pos : 0 < n) (data : ThreePoints F Q s r P z b)
    (na : a ≠ 0) (ra : a^n = 1) {Z : ReturnMap s B} (law : Covariant s r z a b n Z)
    {y m x h} (hy : y ∈ part z b⁻¹) (my : y ∈ W.grading m)
    (hx : r x = a • x) (wx : x ∈ s.twist.weight h) (ny : y ≠ 0) (nx : x ≠ 0) :
    ∃ p, Z p y x ≠ 0 := by
  obtain ⟨k,base⟩ := offset pos data na ra hy my hx wx ny nx
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  refine law.live m h y hy my x hx wx ny nx (fun d => ⟨k+n*(2*m-d),?_⟩)
  push_cast
  rw [(div_eq_iff nn).mp base]
  ring

/-- In column minus one a half-integral grid suffices. Every nonzero
coefficient has the row parity. -/
theorem half_live (pos : 0 < n) {s : Sample (g^i) (2*n)} {r : End ℂ s.carrier}
    (row : Row s r) {Z : ReturnMap s B} (law : Covariant s r z (-1) b 2 Z)
    {y m x h} (hy : y ∈ part z b⁻¹) (my : y ∈ W.grading m)
    (hx : r x = (-1:ℂ) • x) (wx : x ∈ s.twist.weight h) (ny : y ≠ 0) (nx : x ≠ 0) :
    (∃ p, Z p y x ≠ 0) ∧ ∀ p, Z p y x ≠ 0 → p % 2 = (i:ℤ) % 2 := by
  obtain ⟨q,par,eq⟩ := half_indices pos row hx wx nx m
  refine ⟨law.live m h y hy my x hx wx ny nx (fun d => ⟨q-2*d,by simpa using eq d⟩),?_⟩
  intro p np
  obtain ⟨d,hd,_⟩ := law.support m h y hy my x hx wx p np
  have e : p = q-2*(d:ℤ) := by
    have e : (p:ℂ) = ((q-2*(d:ℤ):ℤ):ℂ) := by rw [hd,eq d]; norm_num
    exact_mod_cast e
  omega

/-- Apply the construction directly to any realized sector. The same
forms, projection and tensors are used for every output grid. -/
theorem sector_returns (sv : StronglyRational V) (sw : StronglyRational W)
    (hn : 1 < n) (ord : orderOf g = n) (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    {e : ExtendsFixed g W} (edge : Sector n i e z b) :
    ∃ (t : Sample (g^i) n) (R : End ℂ t.carrier) (P : B →ₗ[ℂ] t.carrier)
      (F : InvariantForm V) (Q : InvariantForm W),
      Row t R ∧ LinearMap.range P = piece t R ⟨0,by omega⟩ ∧
      ThreePoints F Q t R P z b ∧
      ∀ a : ℂ, a ≠ 0 → a^n = 1 → ∀ D : ℕ, 0 < D →
        ∃ Z : ReturnMap t B, Covariant t R z a b D Z := by
  have pos : 0 < n := by omega
  have per : g^n = 1 := by rw [← ord,pow_orderOf_eq_one]
  obtain ⟨F,iv,rd,_⟩ := DoubleCover.normalized sv
  obtain ⟨Q,iq,rq,_⟩ := DoubleCover.normalized sw
  obtain ⟨t,R,P,row,im,act,ph,inj⟩ := sector_row hn ord sv.simple edge
  have pass := passage (e := e) pos pz nb rb row im act ph inj
  have data := three_points (e := e) iv rd iq rq pos per pz nb rb row im act ph inj
  exact ⟨t,R,P,F,Q,row,im,data,fun _ na ra _ pd => ⟨_,covariant pos per data na ra pass iv rd pd⟩⟩

#print axioms sector_returns
#print axioms native_live
#print axioms half_live
#print axioms covariant
end MonsterRoute.PowerSectors.Desc
end
