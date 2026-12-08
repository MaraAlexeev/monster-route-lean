import ResidueWords

/-! At the innermost collision use the actual Borcherds identity of
the vertex algebra, then sum the two independent fractional powers. -/
noncomputable section
namespace MonsterRoute.Fractional.Residue
open VOA VOA.VertexOperatorAlgebra VOA.TwistedReduction Module Jet
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M N : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {V : VertexOperatorAlgebra A} {g : Aut V} {n : ℕ} [NeZero n]
    {Y : A →ₗ[ℂ] ℤ → End ℂ M} {f : M →ₗ[ℂ] N}

variable (V : VertexOperatorAlgebra A) (L : ℕ → A →ₗ[ℂ] N)

private def act : A →ₗ[ℂ] ℤ → End ℂ A :=
  LinearMap.pi fun k => LinearMap.mk₂ ℂ (fun u w => V.smul u k w)
    (fun _ _ _ => V.smul_add_left _ _ _ _)
    (fun _ _ _ => V.smul_smul_left _ _ _ _)
    (by intros; exact map_add (mode (V.Y _) _) _ _)
    (by intros; exact map_smul (mode (V.Y _) _) _ _)

theorem ordinary (u v w : A) (l k m : ℤ) :
    Native.identity 1 V (act V) (act V) u v w l k m := by
  have eq := V.borcherds u v w l k m
  rw [BL_as_finsum,BR] at eq
  unfold Native.identity
  simp only [Native.left,Native.right,Nat.cast_one,mul_one,div_one]
  refine eq.trans ?_
  symm
  apply VOA.FieldCombinatorics.finsum_nat_to_int
  · intro i hi
    rw [cbz_apply_neg _ hi,zero_smul]
  intro i
  rw [cbz_natCast]
  rfl

theorem inside (u v w : A) (a b l : ℤ) (i j : ℕ) :
    word V L u v w a b l i j - negOnePow l • word V L v u w b a l j i =
      tree V L u v w a b l i j := by
  have cut : Column.Trunc (act V) := fun u v => V.toPreVertexAlgebra.smul_eventually_zero u v
  have e := (translated (V := V) (n := 1) (f := L (i+j)) cut u v w l (a+i) (b+j)).mp
    ((Native.project _ _ cut _ _ _ _ _ _).mpr (congrArg (L (i+j)) (ordinary V u v w l (a+i) (b+j))))
  simp only [P,I,Nat.cast_one,mul_one,div_one,Int.cast_add,Int.cast_natCast] at e
  unfold word tree
  rw [add_comm j i]
  exact e

theorem mean_sub (α β c : ℂ) (F G : ℕ → ℕ → N)
    {d r : ℕ} (p : Boxed d F) (q : Boxed r G) :
    mean α β F - c • mean α β G = mean α β (fun i j => F i j - c • G i j) := by
  unfold mean
  rw [← Jet.scale]
  simp_rw [← Jet.scale]
  rw [← Jet.sub _ _ _ _ (max d r) (fun i h => by
    rw [show F i = fun _ => 0 from funext (fun j => p _ _ (.inl (by omega))),Jet.zero])
    (fun i h => by simp only [show ∀ j, G i j = 0 from fun j => q _ _ (.inl (by omega)),smul_zero,Jet.zero])]
  refine Jet.congr fun i => ?_
  exact (Jet.sub _ _ _ _ (max d r) (fun j h => p _ _ (.inr (by omega)))
    (fun j h => by rw [q i j (.inr (by omega)),smul_zero])).symm

theorem balance (u v w : A) (a b l : ℤ) (α β : ℂ) :
    mean α β (word V L u v w a b l) -
      negOnePow l • mean β α (word V L v u w b a l) =
      mean α β (tree V L u v w a b l) := by
  obtain ⟨d,h⟩ := word_box V L u v w a b l
  obtain ⟨r,t⟩ := word_box V L v u w b a l
  have e : mean β α (word V L v u w b a l) =
      mean α β (fun i j => word V L v u w b a l j i) := Jet.swap _ _ _ _ t
  rw [e,mean_sub _ _ _ _ _ h (r := r) (fun i j p => t j i p.symm)]
  exact congrArg (mean α β) (funext fun i => funext fun j => inside V L u v w a b l i j)

#print axioms balance
end MonsterRoute.Fractional.Residue
end
