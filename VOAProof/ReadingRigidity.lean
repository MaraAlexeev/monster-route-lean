import SharedReading

/-! Turn the matched coefficients into a linear map on the
primitive phase, then apply cyclic extension rigidity. -/
noncomputable section
namespace MonsterRoute.Products.FixedCopy
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 850000
variable {A B C : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C] {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
  {R : VertexOperatorAlgebra C} {g : Aut V} {z : Aut W} {n : ℕ} {a : ℂ}
  (I : FixedCopy R g) (J : FixedCopy R z)
local notation "P" => A × B
local notation "Space" => Submodule ℂ (A × B)

theorem compare_readings (v : StronglyRational V) (w : StronglyRational W)
    (hn : 1 < n) (per : g^n = 1) (per' : z^n = 1) (pr : IsPrimitiveRoot a n)
    {x : A} {y : B} (hx : x ∈ part g a) (hy : y ∈ part z a) (nx : x ≠ 0)
    (f : A →ₗ[ℂ] ℂ) (q : B →ₗ[ℂ] ℂ) (ne : q y ≠ 0)
    (read : ∀ u k, f (V.smul (I.j.f u) k x) = q (W.smul (J.j.f u) k y)) :
    ∃ j : Inclusion V W, Function.Bijective j.f := by
  have pos : 0 < n := by omega
  have nz := pr.ne_zero pos.ne'
  have c : Cycle g z n := ⟨pos,per,per',v.toStronglyFinite.simple,w.toStronglyFinite.simple⟩
  have kill := vertical I J c nz hy f q ne read
  have uniq {u t s} (h : (u,t) ∈ orbit I J x y) (k : (u,s) ∈ orbit I J x y) : t = s :=
    sub_eq_zero.mp (kill _ (by simpa using (orbit I J x y).sub_mem h k))
  choose b hb using fun t => lift_first I J c nz hx nx y (avg_mem per nz pr.pow_eq_one t)
  let L : A →ₗ[ℂ] B :=
    { toFun := b
      map_add' := by
        intro u t
        exact uniq (hb _) (by rw [map_add]; exact (orbit I J x y).add_mem (hb u) (hb t))
      map_smul' := by
        intro d t
        exact uniq (hb _) (by rw [map_smul]; exact (orbit I J x y).smul_mem d (hb t)) }
  have bx : b x = y := uniq (hb _) (by rw [avg_self pos nz hx]; exact start I J x y)
  apply compare I J L _ _ ⟨x,hx,show b x ≠ 0 by rw [bx]; exact fun e => ne (by rw [e,map_zero])⟩
    v w hn per per' pr
  · intro u k t
    apply uniq (hb _)
    rw [avg_act _ _ _ (I.fx _)]
    exact closed I J u k (hb t)
  · exact fun t _ => second I J hy (hb t)

#print axioms compare_readings
end MonsterRoute.Products.FixedCopy
