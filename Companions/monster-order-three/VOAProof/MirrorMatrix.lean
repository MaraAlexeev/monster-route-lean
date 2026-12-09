import MirrorSeparation
import MirrorDiagonal

/-! From scalar products on spanning pure tensors to the two
analytic premises of Analytic.Line. The two convolutions for
the inner order and the iterate can be supplied by inner_coeff.
Use outer_coeff for the exterior order. -/
noncomputable section
open scoped TensorProduct
namespace MonsterRoute.Reflection.Single.Crossing
open VOA Module Channels TensorProduct
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8192

def FromFactors (exterior interior collision : ℤ → ℂ) : Prop :=
  ∃ (a b c e : ℝ → ℂ) (s t d p q r : ℤ → ℂ),
    Branch a b s t d ∧ Branch c e p q r ∧
    (∀ x : ℝ, 1 < x → x < 3/2 → a x * c x = 1) ∧
    (∀ x : ℝ, 1/2 < x → x < 1 → b x * e x = 1) ∧
    exterior = conv s p ∧ interior = conv t q ∧ collision = conv d r

theorem FromFactors.matches {s t d} (h : FromFactors s t d) : Matches 0 s t d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,u,v,o,i,rfl,rfl,rfl⟩ := h
  exact multiply u v o i

variable {n : ℕ} [NeZero n] {A M : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup M] [Module ℂ M]
    {V W : ZMod n → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (D : Packet V A) (R : Packet W M)

def inputs (i : ZMod n) (I : Set (V i)) (J : Set (Lattice.Lat n)) :=
  {x | ∃ p ∈ I, ∃ q ∈ J, x = D.inc i (p ⊗ₜ[ℂ] q)}

theorem packets (Z : A →ₗ[ℂ] ℤ → End ℂ A) (Y : A →ₗ[ℂ] ℤ → End ℂ M)
    (a b : ℂ) (i j k : ZMod n)
    {I : Set (V i)} {J : Set (V j)} {K : Set (W k)} {B : Set (Lattice.Lat n)}
    (si : Submodule.span ℂ I = ⊤) (sj : Submodule.span ℂ J = ⊤)
    (sk : Submodule.span ℂ K = ⊤) (sb : Submodule.span ℂ B = ⊤)
    {F : ∀ l, Set (W l →ₗ[ℂ] ℂ)} {G : Set (Lattice.Lat n →ₗ[ℂ] ℂ)}
    (sf : ∀ l, Separates (F l)) (sg : Separates G)
    (h : ∀ u ∈ inputs D i I B, ∀ v ∈ inputs D j J B, ∀ x ∈ inputs R k K B,
      ∀ l, ∀ f ∈ F l, ∀ g ∈ G, ∀ t,
      let p := (pair f g).comp (R.proj l)
      FromFactors (fun q => a * outer Y 1 u v x p 0 t q)
        (fun q => b * Channels.inner Y 1 u v x p 0 t q) (iter Z Y u v x p t))
    {u v x} (hu : u ∈ LinearMap.range (D.inc i)) (hv : v ∈ LinearMap.range (D.inc j))
    (hx : x ∈ LinearMap.range (R.inc k)) : Duality Z Y u v x a b := by
  obtain ⟨u,rfl⟩ := hu
  obtain ⟨v,rfl⟩ := hv
  obtain ⟨x,rfl⟩ := hx
  refine of_span Z Y a b (packet_separates R F G sf sg) ?_
    (span_tensors si sb _ u) (span_tensors sj sb _ v) (span_tensors sk sb _ x)
  rintro y hy z hz w hw _ ⟨l,f,hf,g,hg,rfl⟩ t
  exact (h y hy z hz w hw l f hf g hg t).matches

#print axioms packets
end MonsterRoute.Reflection.Single.Crossing
end
