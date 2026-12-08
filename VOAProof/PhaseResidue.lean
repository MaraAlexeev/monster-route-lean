import ProductPaths

/-! Jacobi on individual ordinary summands. The two shifted
indices may be fractional and need no common denominator. -/
noncomputable section
namespace MonsterRoute.Channels.Arrow
open VOA VOA.Classification.COne.McRaeO5b Module
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {A B X Z P M U : LWModule W}
    (I : Arrow A B P) (J : Arrow P X Z) (K : Arrow B X M) (L : Arrow A M Z)
    (S : Arrow A X U) (T : Arrow B U Z)
    (u : A.carrier) (v : B.carrier) (x : X.carrier)
    (p q : ℂ) (l : ℤ)

def front (n : ℤ) :=
  (negOnePow n * cbz l n) • L.val (p+l-n) u (K.val (q+n) v x)

def rear (n : ℕ) :=
  cbinom p n • J.val (p+q-n) (I.val (l+n) u v) x

theorem front_fin : Function.HasFiniteSupport (front K L u v x p q l) := by
  obtain ⟨a,h⟩ := K.property.truncation v x q
  refine (Set.finite_Icc (0:ℤ) a).subset ?_
  intro n hn
  by_contra e
  apply hn
  unfold front
  rcases lt_or_ge n 0 with m|m
  · rw [cbz_apply_neg _ m,mul_zero,zero_smul]
  · simp only [Set.mem_Icc] at e
    rw [h _ (by omega),map_zero,smul_zero]

theorem rear_fin : Function.HasFiniteSupport (rear I J u v x p q l) := by
  obtain ⟨a,h⟩ := I.property.truncation u v l
  refine (Set.finite_Iic a.toNat).subset ?_
  intro n hn
  by_contra e
  apply hn
  simp only [Set.mem_Iic] at e
  rw [rear,← Int.cast_natCast n,h _ (by omega),map_zero,LinearMap.zero_apply,smul_zero]

def Jacobi : Prop :=
  (∑ᶠ n, front K L u v x p q l n) - negOnePow l • (∑ᶠ n, front S T v u x q p l n) =
    ∑ᶠ n, rear I J u v x p q l n

theorem On.move {Y : Arrow A B P} {p : ℂ} (h : On Y p) (i : ℤ) : On Y (p+i) := by
  intro a ne
  apply h
  rintro ⟨n,rfl⟩
  exact ne ⟨n+i,by push_cast;ring⟩

variable {I J K L S T p q u v x}

theorem homogeneous (c : C2Cofinite W)
    (a : A.IsIrreducibleLW) (b : B.IsIrreducibleLW)
    (r : X.IsIrreducibleLW) (z : Z.IsIrreducibleLW)
    {R : Arrow B A P} (h : Associates I J K L) (g : Associates R J S T)
    (sk : Skew (A:=A) (B:=B) (P:=P) I.val R.val)
    (o : On L p) (t : On T q) (i : On I 0) (j : On R 0)
    {α β γ : ℂ} (hu : u ∈ A.isMod.weight α) (hv : v ∈ B.isMod.weight β)
    (hx : x ∈ X.isMod.weight γ) :
    Jacobi I J K L S T u v x p q l := by
  unfold Jacobi
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro f
  rw [map_sub,sub_eq_zero,map_sub,map_smul,smul_eq_mul,
    map_finsum f (front_fin ..),map_finsum f (front_fin ..),map_finsum f (rear_fin ..)]
  let σ := p+q+l
  have y : On T (σ-p+2) := by
    rw [show σ-p+2 = q+((l+2:ℤ):ℂ) by unfold σ;push_cast;ring]
    exact t.move _
  have m := matched c a b r z h g sk o y i j hu hv hx f
  obtain ⟨d,w,_⟩ := ((h.path a b r z o i hu hv hx f σ).read c).1
  obtain ⟨e,n,_⟩ := ((g.path b a r z y j hv hu hx f σ).read c).1
  obtain ⟨b',k,_⟩ := ((h.path a b r z o i hu hv hx f σ).read c).2.1
  have v' := residue (i:=-d) (fun n h => by simpa using w (-n) (by omega)) n k m l
  unfold resInf resZero shift at v'
  refine Eq.trans ?_ (v'.trans ?_)
  · congr 1
    · refine finsum_congr fun i => ?_
      rw [front,map_smul,smul_eq_mul]
      unfold prod σ
      push_cast
      ring_nf
    · congr 1
      refine finsum_congr fun i => ?_
      rw [front,map_smul,smul_eq_mul]
      unfold prod σ
      push_cast
      ring_nf
  · refine finsum_congr fun i => ?_
    rw [rear,map_smul,smul_eq_mul]
    unfold iter iterLine σ
    push_cast
    ring_nf

#print axioms homogeneous
end MonsterRoute.Channels.Arrow
