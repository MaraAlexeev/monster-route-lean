import LeechInput
import SelectAxes

/-! Use the ordinary presentations of two existing destinations.
Each genuine first sample is detected on some summand. Projecting
those labels to the two coprime factors preserves their known powers. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine AutMonster Products Fractional OppositeTensor OppositeTensor.Phases
set_option maxHeartbeats 3700000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {g q : Aut leechVOA} {N m k : ℕ} [NeZero N]
    {C : Type 1} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] [Balanced C] [Abelian C]
    {R : Realization (fixedTheory g) C} {S : SimpleScalars C} (K : OrdinaryComparison R S)
    (s : Scalars R) (same : s.value=S.value) (models : Presents K N)
    {A : Phases C (ZMod N)} {a : A.Onto} (B : Phases.Axis A a R leechVOA)
    (base : ∀ u, B.split.put 0 (B.base u) = u.val) (mark : B.Marked g)
    (c : C2Cofinite (fixedTheory g)) (ord : orderOf g=N) (sep : Axis.Separates g N)
    {Y : Obj} {z : Aut Y.V} {e : ExtendsFixed q Y.V}

include same models base mark c ord sep in
theorem axis_from_read (y : Good Y) (o : orderOf z = N)
    (I : FixedCopy (fixedTheory g) z) (above : overBase (X := pack leechVOA) (Y := Y) e I) (cy : Cyclic m e)
    (d : m ∣ N) (eq : g^k=q) (period : N ∣ m*k) (idempotent : N ∣ k*(k-1)) (pos : 0 < k) :
    ∃ F : Phases C (ZMod m), ∃ f : F.Onto,
      S.Pair (A.obj 1) (F.obj 1) ((Fractional.root N ^ k)⁻¹) ∧
      ∀ i, Channels.phase (F.row f R i).h = 1 := by
  obtain ⟨P,p,i,int,⟨r⟩⟩ := old_read B base models y o I above cy d eq
  have all (w) (h : g w = w) : ∃ u, B.split.put 0 (B.base u) = w :=
    ⟨⟨w,fixed_mem _ h⟩,base _⟩
  have t := Axis.known_pair all s same mark c K.one ord sep (P.invertible p i) r
  have fixed : ((Fractional.root N ^ k)⁻¹)^k = (Fractional.root N ^ k)⁻¹ := by
    obtain ⟨d,h⟩ := idempotent
    rw [inv_pow,← pow_mul,show k*k = k*(k-1)+k by rw [Nat.mul_sub,mul_one,Nat.sub_add_cancel (Nat.le_mul_of_pos_right k pos)],
      h,pow_add,pow_mul,(Fractional.primitive (NeZero.pos N)).pow_eq_one,one_pow,one_mul]
  obtain ⟨F,f,h,u⟩ := subaxis p R t period fixed
  exact ⟨F,f,h,u int⟩

theorem crt_orders {n : ℕ} (o : Odd n) :
    (2*n ∣ n*(n+1)) ∧ (2*n ∣ (n+1)*(n+1-1)) ∧ (2*n ∣ n*(n-1)) := by
  obtain ⟨d,rfl⟩ := o
  exact ⟨⟨d+1,by ring⟩,⟨d+1,by rw [Nat.add_sub_cancel];ring⟩,
    ⟨d,by rw [Nat.add_sub_cancel];ring⟩⟩

#print axioms axis_from_read
end MonsterRoute.Canonical.Quartic
