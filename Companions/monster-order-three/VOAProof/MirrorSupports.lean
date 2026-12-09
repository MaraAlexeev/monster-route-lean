import PrimeMirror
import MirrorFrame
import PrimeCopies

/-! Compare even noncyclic extension supports. This uses only
multiplicity one on the chosen support and the actual extension
decompositions in PrimeCopies. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA Products
open scoped Classical
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 6144
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {U X Y : Obj} {L : Label n → LWModule U.V}
    {S T : AddSubgroup (Label n)}

namespace Copy
variable (B : Copy U Y L T)

theorem off (i j : T) (ne : i ≠ j) (u) : B.get i (B.put j u) = 0 := by
  apply B.injective
  rw [B.right,map_zero]
  have e : B.gr.p j (B.put j u) = B.put j u := B.into j u
  exact e ▸ B.gr.other i j ne (B.put j u)

def aligned (simple : Y.V.IsSimple) (σ : S ≃+ T) (α : Inclusion U.V U.V)
    (e : ∀ i : S, (L i.val).carrier ≃ₗ[ℂ] (L (σ i).val).carrier)
    (act : ∀ i u k v, e i (mode ((L i.val).isMod.YM u) k v) =
      mode ((L (σ i).val).isMod.YM (α.f u)) k (e i v)) :
    Products.Frame U Y (fun i : S => L i.val) where
  j := B.j.comp α
  simple := simple
  put i := (B.put (σ i)).comp (e i).toLinearMap
  get i := (e i).symm.toLinearMap.comp (B.get (σ i))
  same i x := by simp [B.left]
  off i j ne x := by simp [B.off _ _ (σ.injective.ne ne)]
  total y := by
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,B.right]
    exact (Equiv.sum_comp σ.toEquiv (fun i => B.gr.p i y)).trans (B.gr.total y)
  live i := by
    obtain ⟨x,h,nx⟩ := B.gr.live (σ i)
    exact ⟨(e i).symm (B.get (σ i) x),by
      simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,B.right,
        show B.gr.p (σ i) x = x from h] using nx⟩
  act i u k x := by
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,act,B.act]
    rfl
  prod i j u v k := by
    let y := Y.V.smul (B.put (σ i) (e i u)) k (B.put (σ j) (e j v))
    have h : B.gr.p (σ (i+j)) y = y := by
      rw [map_add]
      exact B.gr.product (B.into _ _) (B.into _ _) _
    exact ⟨(e (i+j)).symm (B.get (σ (i+j)) y),by
      simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,B.right];exact h⟩

def plain (simple : Y.V.IsSimple) : Products.Frame U Y (fun i : T => L i.val) :=
  B.aligned simple (AddEquiv.refl _) ⟨LinearMap.id,Function.injective_id,
    ⟨rfl,fun _ _ _ => rfl⟩,rfl⟩ (fun _ => LinearEquiv.refl _ _) (fun _ _ _ _ => rfl)

end Copy

def swapSupport (h : ∀ x : Label n, x ∈ S ↔ x.swap ∈ T) : S ≃+ T where
  toFun x := ⟨x.val.swap,(h _).mp x.property⟩
  invFun y := ⟨y.val.swap,(h _).mpr y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem Mirror.support (m : Mirror U L) (h : ∀ x : Label n, x ∈ S ↔ x.swap ∈ T)
    (A : Copy U X L S) (B : Copy U Y L T) (sx : X.V.IsSimple) (sy : Y.V.IsSimple)
    (lines : Products.Frame.Lines (U := U) (fun i : S => L i.val)) : point X = point Y := by
  obtain ⟨α,_,all⟩ := m
  choose e act using all
  let P := A.plain sx
  let Q := B.aligned sy (swapSupport h) α (fun i => e i.val) (fun i => act i.val)
  exact same.mpr (P.compare Q lines)

theorem Mirror.points (m : Mirror U L) {d : ℕ} (hd : d ∣ n)
    (A : Copy U X L (H n d)) (B : Copy U Y L (H n (n/d)))
    (sx : X.V.IsSimple) (sy : Y.V.IsSimple)
    (lines : Products.Frame.Lines (U := U) (fun i : H n d => L i.val)) : point X = point Y :=
  m.support (fun _ => (swap_mem hd).symm) A B sx sy lines

#print axioms Mirror.points
end MonsterRoute.Canonical.Subdivision
end
