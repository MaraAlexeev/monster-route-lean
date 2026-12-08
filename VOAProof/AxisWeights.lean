import OrbitGeneration

/-! The original axis has integral weights in every ordinary summand.
The character on a translated orbit is read from its weight cosets. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Phases.Axis
open VOA Products Fractional Channels Module
universe v u
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D V : Type} [AddCommGroup D] [Module ℂ D] [AddCommGroup V] [Module ℂ V]
    {W : VertexOperatorAlgebra D} {H : VertexOperatorAlgebra V}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Balanced C]
    {G : Type} [AddCommGroup G] [Fintype G]
    {A : Phases C G} {a : A.Onto} {R : Realization W C}
    (B : Axis A a R H)

theorem old_action (i : G) (u : D) (l : ℤ) (x : (A.row a R i).carrier) :
    H.smul (B.split.put 0 (B.base u)) l (B.split.put i x) =
      B.split.put i ((A.row a R i).isMod.act u l x) := by
  have e : A.mul 0 i i (zero_add _) = (A.one.inv ▷ _) ≫ (λ_ (A.obj i)).hom := by
    rw [← A.left i,← Category.assoc,← comp_whiskerRight,Iso.inv_hom_id,
      id_whiskerRight,Category.id_comp]
  rw [B.mul _ _ _ (zero_add _),Phases.field,e]
  exact congrArg (B.split.put i) (B.left (A.invertible a i) u l x)

include B in
theorem integral_old (i : G) : Channels.phase (A.row a R i).h = 1 := by
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (A.row a R i).realized
  let T := mode (H.Y H.conformalVector) 1
  have m : B.split.put i x ∈ T.eigenspace (A.row a R i).h := by
    rw [End.mem_eigenspace_iff]
    change H.smul H.conformalVector 1 _ = _
    rw [← B.stress,B.old_action,WeakModule.act_def,(A.row a R i).isMod.L0_weight _ _ hx,map_smul]
  have top : (⊤ : Submodule ℂ V) ≤ ⨆ w ∈ Set.range (fun d : ℤ => (d:ℂ)), T.eigenspace w := by
    rw [← H.isInternal.submodule_iSup_eq_top]
    exact iSup_le fun d => le_iSup₂_of_le (d:ℂ) ⟨d,rfl⟩ fun y h =>
      End.mem_eigenspace_iff.mpr (H.L_zero_grading y h)
  apply (phase_integral _).mpr
  by_contra no
  have out : (A.row a R i).h ∉ Set.range (fun d : ℤ => (d:ℂ)) :=
    fun ⟨d,e⟩ => no ⟨d,e.symm⟩
  have z := Submodule.disjoint_def.mp (T.eigenspaces_iSupIndep.disjoint_biSup out)
    _ m (top trivial)
  exact nx (by rw [← B.split.same i x,z,map_zero])

variable (F : Orbit A a R) {N : ℕ} (pos : 0 < N) (period : ∀ i : G, N • i = 0)

include pos period in
omit [Fintype G] in
theorem weight_char (i : G) :
    Channels.phase ((A.row a R i).h+(F.row 0).h-(F.row i).h) = F.char i := by
  obtain ⟨m,u,v,ne⟩ := coefficient F pos period i 0 i (add_zero _)
  have e : Channels.phase ((m:ℂ)/N) = F.char i :=
    Classical.byContradiction fun n => ne (F.op_zero _ _ _ _ _ n u v)
  rw [← e,eq_comm,Channels.phase_eq]
  exact Classical.byContradiction fun n => ne (weight_coset (F.op _ _ _ (add_zero i)).property _ n u v)

variable [NeZero N] {P : Phases C (ZMod N)} {p : P.Onto} (Z : Axis P p R H) (Q : Orbit P p R)

include Z in
theorem integral_only (prim : IsPrimitiveRoot (Q.char (1 : ZMod N)) N)
    (int : Channels.phase (Q.row 0).h = 1) (i : ZMod N) (w : ℤ)
    (live : (Q.row i).isMod.weight w ≠ ⊥) : i = 0 := by
  obtain ⟨k,e⟩ := (Q.row i).isLow _ live
  have g : Channels.phase (-(Q.row i).h) = 1 := (phase_integral _).mpr ⟨(k:ℤ)-w,by
    push_cast
    linear_combination e⟩
  have t := weight_char Q (NeZero.pos N) (fun j => by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]) i
  rw [sub_eq_add_neg,phase_add,phase_add,Z.integral_old,int,g,one_mul,one_mul] at t
  have h := character_smul Q (1 : ZMod N) i.val
  rw [nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val,← t] at h
  have z := prim.pow_inj i.val_lt (NeZero.pos N) (h.symm.trans (pow_zero _).symm)
  rw [← ZMod.natCast_zmod_val i,z,Nat.cast_zero]

#print axioms weight_char
#print axioms integral_only
end MonsterRoute.OppositeTensor.Phases.Axis
