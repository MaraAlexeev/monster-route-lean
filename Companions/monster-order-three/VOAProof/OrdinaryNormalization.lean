import OrdinaryArrows
import VOA.Huang.BraidingSkewJacobi

/-! Normalize ordinary arrows independently. The neutral first input
is the transported module action. The neutral second input is its
positive skew. Where both are neutral the ordinary creation law
already applies. This does not assert associativity between entries. -/
noncomputable section
namespace MonsterRoute.Channels
open VOA VOA.SkewIntertwiner VOA.Huang.BraidingSkew
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 11000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {P Q : LWModule V}

def LeftAt (e : A ≃ₗ[ℂ] P.carrier) (I : IntertwiningOperator P.isMod Q.isMod Q.isMod) : Prop :=
  ∀ (k : ℤ) u v, I.1 k (e u) v = mode (Q.isMod.YM u) k v

def RightAt (e : A ≃ₗ[ℂ] P.carrier) (I : IntertwiningOperator Q.isMod P.isMod Q.isMod) : Prop :=
  ∀ u, I.1 (-1) u (e V.vacuum) = u ∧ ∀ k : ℤ, 0 ≤ k → I.1 k u (e V.vacuum) = 0

variable (e : A ≃ₗ[ℂ] P.carrier)
    (act : ∀ u k v, e (V.smul u k v) = mode (P.isMod.YM u) k (e v))

include act in
theorem left_exists (Q : LWModule V) :
    ∃ I : IntertwiningOperator P.isMod Q.isMod Q.isMod, LeftAt (P := P) (Q := Q) e I := by
  have t : Respects P.isMod (adjointModule V) e.symm.toLinearMap := by
    intro u k x
    obtain ⟨v,rfl⟩ := e.surjective x
    change e.symm (mode (P.isMod.YM u) k (e v)) = V.smul u k (e.symm (e v))
    rw [← act,e.symm_apply_apply,e.symm_apply_apply]
  have id : Respects Q.isMod Q.isMod LinearMap.id := fun _ _ _ => rfl
  obtain ⟨I,h⟩ := restrict_arrow (moduleIntertwiner Q.isMod).property t id id
    Function.injective_id (fun _ _ _ => ⟨_,rfl⟩)
  refine ⟨I,fun k u v => ?_⟩
  have a : I.1 k (e u) v = moduleModes Q.isMod k (e.symm (e u)) v := h _ _ _
  rwa [e.symm_apply_apply,moduleModes_apply_intCast] at a

theorem left_live {I : IntertwiningOperator P.isMod Q.isMod Q.isMod}
    (l : LeftAt (P := P) (Q := Q) e I) : I ≠ 0 := by
  obtain ⟨x,_,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot Q.realized
  have h := l (-1) V.vacuum x
  rw [Q.isMod.vacuum_YM,mode_one,ite_eq_left rfl,Module.End.one_apply] at h
  intro z
  subst I
  exact nz h.symm

include act in
theorem both_units {I : IntertwiningOperator P.isMod P.isMod P.isMod}
    (l : LeftAt (P := P) (Q := P) e I) : RightAt (P := P) (Q := P) e I := by
  intro x
  obtain ⟨u,rfl⟩ := e.surjective x
  constructor
  · rw [← show ((-1:ℤ):ℂ) = -1 by norm_num,l,← act,V.smul_vacuum_neg_one]
  intro k hk
  rw [l,← act,V.smul_vacuum_nonneg _ hk,map_zero]

theorem right_exists {I : IntertwiningOperator P.isMod Q.isMod Q.isMod}
    (l : LeftAt (P := P) (Q := Q) e I) :
    ∃ J : IntertwiningOperator Q.isMod P.isMod Q.isMod, J ≠ 0 ∧ RightAt (P := P) (Q := Q) e J := by
  let s := skewEquiv P.isMod Q.isMod Q.isMod omegaPhase_succ omegaPhase_ne_zero
  refine ⟨s I,(map_ne_zero_iff s s.injective).mpr (left_live e l),?_⟩
  intro x
  have read (k : ℤ) : I.1 k (e V.vacuum) x = if k = -1 then x else 0 := by
    rw [l,Q.isMod.vacuum_YM,mode_one]
    split <;> rfl
  have term (k : ℤ) (j : ℕ) (ne : k+j ≠ -1) :
      sTerm (Lm1 Q.isMod.toWeakModule) I.1 k (e V.vacuum) x j = 0 := by
    rw [sTerm,← Int.cast_natCast j,← Int.cast_add,read,ite_eq_right ne,map_zero,smul_zero]
  have ex (k : ℤ) : (s I).1 k x (e V.vacuum) = omegaPhase k •
      sSum (Lm1 Q.isMod.toWeakModule) I.1 k (e V.vacuum) x :=
    skewModes_apply (trunc_of_isIntertwining I.property) _ _ _
  constructor
  · rw [← show ((-1:ℤ):ℂ) = -1 by norm_num,ex,sSum,finsum_eq_single _ (0:ℕ)]
    · rw [sTerm,Nat.cast_zero,add_zero,read,ite_eq_left rfl]
      norm_num [omegaPhase,sc]
    exact fun j h => term _ j (by omega)
  intro k hk
  rw [ex,sSum,finsum_eq_zero_of_forall_eq_zero (fun j => term k j (by omega)),smul_zero]

variable {G : Type} [AddCommGroup G] (L : G → LWModule V)

private def Laws (unit : A ≃ₗ[ℂ] (L 0).carrier) (i j l : G)
    (I : IntertwiningOperator (L i).isMod (L j).isMod (L l).isMod) : Prop :=
  (∀ a : i=0, ∀ b : l=j, ∀ (k : ℤ) u v,
    I.1 k (a.symm ▸ unit u) v = b.symm ▸ mode ((L j).isMod.YM u) k v) ∧
  (∀ a : j=0, ∀ b : l=i, ∀ u,
    I.1 (-1) u (a.symm ▸ unit V.vacuum) = b.symm ▸ u ∧
      ∀ k : ℤ, 0 ≤ k → I.1 k u (a.symm ▸ unit V.vacuum) = 0)

theorem normalized (unit : A ≃ₗ[ℂ] (L 0).carrier)
    (action : ∀ u k v, unit (V.smul u k v) = mode ((L 0).isMod.YM u) k (unit v))
    (arrows : ∀ i j, ∃ I : IntertwiningOperator (L i).isMod (L j).isMod (L (i+j)).isMod,
      I ≠ 0) : Nonempty (OrdinaryArrows L) := by
  have one (i j l) (eq : i+j=l) : ∃ I : IntertwiningOperator (L i).isMod (L j).isMod (L l).isMod,
      I ≠ 0 ∧ Laws L unit i j l I := by
    by_cases a : i=0
    · subst i
      rw [zero_add] at eq
      subst l
      obtain ⟨I,t⟩ := left_exists unit action (L j)
      refine ⟨I,left_live unit t,fun _ _ => t,?_⟩
      intro z _
      subst j
      exact both_units unit action t
    by_cases b : j=0
    · subst j
      rw [add_zero] at eq
      subst l
      obtain ⟨I,t⟩ := left_exists unit action (L i)
      obtain ⟨J,n,h⟩ := right_exists unit t
      exact ⟨J,n,fun z => (a z).elim,fun _ _ => h⟩
    subst l
    obtain ⟨I,t⟩ := arrows i j
    exact ⟨I,t,fun z => (a z).elim,fun z => (b z).elim⟩
  choose I h using one
  exact ⟨⟨unit,action,I,fun i j l t => (h i j l t).1,
    fun j => (h 0 j j (zero_add j)).2.1 rfl rfl,
    fun i => (h i 0 i (add_zero i)).2.2 rfl rfl⟩⟩

#print axioms normalized
end MonsterRoute.Channels
end
