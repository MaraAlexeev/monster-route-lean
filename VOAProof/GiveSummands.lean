import RoomAxes

/-! Recover all the summands in the reflection criterion from
the concrete actions and a pair of charged vectors. -/
noncomputable section
namespace MonsterRoute.Oscillators
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Module Products Fractional Canonical Reflection Gluing
open PowerSectors PowerSectors.Desc MonsterRoute.Opposite
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
variable {g : Aut VnatVOA} {n : ℕ} [NeZero n] {Y : Obj} {e : ExtendsFixed g Y.V}
    {T : ReturnGrid e n}

theorem give_summands [Fintype (glue n)] {P : Neutral T} {D : Fields (glue n) (Room T)}
    {C : Conformal D} (H : OnRoom T P D C) (hn : 1 < n) (ord : orderOf g = n)
    {a : Aut VnatVOA} (s : Sample a n) (same : a = g) (pair : PairData D C s) :
    ∃ t : Sample g (orderOf g), Modular.axis_products t := by
  subst a n
  have sv := moon_good.2.1.simple
  obtain ⟨L,inj,all,act⟩ := moving_at T sv hn
  have hv : AtCharge T (0,0) (Neutral.vac T P) := Neutral.peak T P _
  have inv := (peak_at H (-1,1) (p := -2) (q := 0) (by norm_num [charge]) (by simp [charge]) _).mpr pair.inverse
  obtain ⟨m,z⟩ := inv 0 le_rfl
  simp only [ite_true,zero_smul] at m z
  refine ⟨s,inferInstance,Room T,inferInstance,inferInstance,D,C,H.axesTest,
    ⟨⟨⟨_,axis_grade H false⟩,⟨_,axis_grade H true⟩,
      axis_neutral H hn false,axis_neutral H hn true,?_,?_,
      axis_level H sv hn false,axis_level H sv hn true,
      P.map,P.inj,?_,?_,H.vacuum.symm,?_,?_,
      Fractional.root (orderOf g),Fractional.primitive T.pos,(factor (orderOf g):ℂ),
      L,inj,?_,?_,pair.twisted,?_,pair.faithful,?_,pair.ground,?_,?_,
      pair.partner,m,z,pair.hit,axes _ (1,-1),axes _ (-1,1),
      H.pure hn _ _ pair.charge,H.pure hn _ _ pair.inverse⟩⟩⟩
  · rw [H.currents,axis_read T hv _ _ _ le_rfl,ite_eq_right (by decide)]
  · rw [H.currents,axis_read T hv _ _ _ (by decide),ite_eq_right (by decide)]
  · intro u
    simpa only [show ((0,0):ℤ × ℤ) = 0 from rfl,map_zero] using H.pure hn _ _ (Neutral.peak T P u)
  · intro x
    exact (peak_at H (0,0) (by simp [charge]) (by simp [charge]) x).trans (P.exactImage x)
  · intro u k v
    rw [H.fixed,P.act]
  · refine ⟨1/(4*(orderOf g:ℂ)*factor (orderOf g)),?_⟩
    exact split_stress H
  · intro x hx
    exact (all x).mp ((peak_at H (0,1) (by simp [charge]) (by simp [charge]) _).mp hx)
  · intro u k x _
    rw [H.fixed]
    exact act u k x
  · intro x hx
    exact (peak_at H (1,0) (by simp [charge]) (by simp [charge]) _).mpr (pair.peak x hx)
  · intro u k x hx
    rw [H.fixed]
    exact pair.act u k x hx
  · exact (peak_at H (1,-1) (by norm_num [charge]) (by simp [charge]) _).mpr pair.charge
  rw [H.fixed]
  exact pair.energy

#print axioms give_summands
end MonsterRoute.Oscillators
end
