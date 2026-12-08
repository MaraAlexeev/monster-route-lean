import ReturnLine
import Extension

/-! Closing the first circuit makes the sum of the paired spaces an
algebra. Its projections are onto. A kernel would contain an isolated
vacuum, detected by the fixed phase. -/
noncomputable section
namespace MonsterRoute.Products
open VOA VOA.VertexOperatorAlgebra
set_option maxHeartbeats 850000
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (V : VertexOperatorAlgebra A) (W : VertexOperatorAlgebra B)
local notation "P" => A × B
local notation "Space" => Submodule ℂ (A × B)

local notation "m" => act V W
local infixl:70 " ⊙ " => join V W
variable {V W} {g : Aut V} {z : Aut W} {n : ℕ} {a b : ℂ}
  {U X Y : Submodule ℂ (A × B)}

theorem graph_iso_over (p : V.IsSimple) (q : W.IsSimple) (S : Space)
    (all : ∀ x, ∃ y, (x,y) ∈ S) (all' : ∀ y, ∃ x, (x,y) ∈ S)
    (vac : (V.vacuum,W.vacuum) ∈ S) (om : (V.conformalVector,W.conformalVector) ∈ S)
    (mul : S ⊙ S ≤ S) (no : (V.vacuum,0) ∉ S) (no' : (0,W.vacuum) ∉ S) :
    ∃ f : Inclusion V W, Function.Bijective f.f ∧ ∀ x y, (x,y) ∈ S → f.f x = y := by
  have faith : Faithful S := by
    constructor
    · let K := S.comap (LinearMap.inr ℂ A B)
      have bot : K = ⊥ := (q.2 K (by
        intro y v i hv
        obtain ⟨x,hx⟩ := all' y
        have t := mul (basic V W hx (show (0,v) ∈ S from hv) i)
        change (V.smul x i 0,W.smul y i v) ∈ S at t
        rw [V.smul_zero_right] at t
        exact t)).resolve_right (fun h => no' (show W.vacuum ∈ K by rw [h]; trivial))
      intro y hy
      have t : y ∈ K := hy
      rwa [bot,Submodule.mem_bot] at t
    · let K := S.comap (LinearMap.inl ℂ A B)
      have bot : K = ⊥ := (p.2 K (by
        intro x v i hv
        obtain ⟨y,hy⟩ := all x
        have t := mul (basic V W hy (show (v,0) ∈ S from hv) i)
        change (V.smul x i v,W.smul y i 0) ∈ S at t
        rw [W.smul_zero_right] at t
        exact t)).resolve_right (fun h => no (show V.vacuum ∈ K by rw [h]; trivial))
      intro x hx
      have t : x ∈ K := hx
      rwa [bot,Submodule.mem_bot] at t
  choose f hf using all
  let F : A →ₗ[ℂ] B :=
    { toFun := f
      map_add' := fun x y => faith.unique (hf _) (S.add_mem (hf x) (hf y))
      map_smul' := fun c x => faith.unique (hf _) (S.smul_mem c (hf x)) }
  have inj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x h
    exact faith.2 x (show (x,0) ∈ S from (show f x = 0 from h) ▸ hf x)
  refine ⟨⟨F,inj,⟨faith.unique (hf _) vac,fun x i y => faith.unique (hf _)
    (mul (basic V W (hf x) (hf y) i))⟩,faith.unique (hf _) om⟩,⟨inj,?_⟩,fun x _ h => faith.unique (hf x) h⟩
  intro y
  obtain ⟨x,hx⟩ := all' y
  exact ⟨x,faith.unique (hf x) hx⟩

theorem graph_iso (p : V.IsSimple) (q : W.IsSimple) (S : Space)
    (all : ∀ x, ∃ y, (x,y) ∈ S) (all' : ∀ y, ∃ x, (x,y) ∈ S)
    (vac : (V.vacuum,W.vacuum) ∈ S) (om : (V.conformalVector,W.conformalVector) ∈ S)
    (mul : S ⊙ S ≤ S) (no : (V.vacuum,0) ∉ S) (no' : (0,W.vacuum) ∉ S) :
    ∃ f : Inclusion V W, Function.Bijective f.f := by
  obtain ⟨j,b,_⟩ := graph_iso_over p q S all all' vac om mul no no'
  exact ⟨j,b⟩

theorem sum_closed (R : ℕ → Space) (h : ∀ i j, (R i ⊙ R j) = R (i+j)) :
    ((⨆ i, R i) ⊙ (⨆ i, R i)) ≤ ⨆ i, R i := by
  let S := ⨆ i, R i
  apply bound
  intro x hx y hy k
  have inc : S ≤ S.comap (right V W y k) := by
    apply iSup_le
    intro i u hu
    have t : S ≤ S.comap (left V W u k) := by
      apply iSup_le
      intro j v hv
      exact (le_iSup R (i+j)) (h i j ▸ basic V W hu hv k)
    exact t hy
  exact inc hx

theorem close_graph_over (c : Cycle g z n) (pr : IsPrimitiveRoot a n) (h : Based V W U X)
    (f : Faithful U) (vac : (V.vacuum,W.vacuum) ∈ U)
    (om : (V.conformalVector,W.conformalVector) ∈ U)
    {t : ℂ} (ret : wheel V W U X t n = U)
    (cov : ∀ i, Covers g z (a^i) (wheel V W U X t i)) :
    ∃ j : Inclusion V W, Function.Bijective j.f ∧
      (∀ x y, (x,y) ∈ U → j.f x = y) ∧ ∀ x, j.f (g x) = z (j.f x) := by
  let R := wheel V W U X t
  let S := ⨆ i, R i
  have inc (i) : R i ≤ S := le_iSup R i
  have base : U ≤ S := wheel_zero (V := V) (W := W) (U := U) (X := X) t ▸ inc 0
  let F := (avg g n 1).prodMap (avg z n 1)
  have filter : S ≤ U.comap F := by
    apply iSup_le
    intro i p hp
    obtain ⟨u,v⟩ := (cov i).phase p hp
    by_cases e : a^i = 1
    · rw [e] at u v
      have d : n ∣ i := pr.dvd_of_pow_eq_one i e
      have r : R i = U := round_trip h ret i d
      rw [r] at hp
      change (avg g n 1 p.1,avg z n 1 p.2) ∈ U
      rw [avg_self c.pos one_ne_zero u,avg_self c.pos one_ne_zero v]
      exact hp
    · have r : (a^i)^n = 1 := by rw [← pow_mul,mul_comm,pow_mul,pr.pow_eq_one,one_pow]
      change (avg g n 1 p.1,avg z n 1 p.2) ∈ U
      rw [avg_other (one_pow n) one_ne_zero r e u,avg_other (one_pow n) one_ne_zero r e v]
      exact U.zero_mem
  suffices ∃ j : Inclusion V W, Function.Bijective j.f ∧ ∀ x y, (x,y) ∈ S → j.f x = y by
    obtain ⟨j,b,ext⟩ := this
    refine ⟨j,b,fun x y hxy => ext x y (base hxy),?_⟩
    let K := LinearMap.ker (j.f.comp g.toLinearEquiv.toLinearMap -
      z.toLinearEquiv.toLinearMap.comp j.f)
    have top := phases c.pos pr c.per K (by
      intro i x hx
      obtain ⟨y,hy⟩ := (cov i).fst x hx
      have eq := ext x y (inc i hy)
      change j.f (g x) - z (j.f x) = 0
      rw [mem.mp hx,map_smul,eq,mem.mp ((cov i).phase _ hy).2,sub_self])
    exact fun x => sub_eq_zero.mp (show x ∈ K by rw [top]; trivial)
  apply graph_iso_over c.simple c.simple' S _ _ (base vac) (base om) (sum_closed R (wheel_mul h t))
  · intro bad
    have p : (avg g n 1 V.vacuum,avg z n 1 0) ∈ U := filter bad
    rw [map_zero,avg_self c.pos one_ne_zero (fixed.mpr g.map_vacuum)] at p
    exact vac_ne c.simple (f.2 _ p)
  · intro bad
    have p : (avg g n 1 0,avg z n 1 W.vacuum) ∈ U := filter bad
    rw [map_zero,avg_self c.pos one_ne_zero (fixed.mpr z.map_vacuum)] at p
    exact vac_ne c.simple' (f.1 _ p)
  · have top := phases c.pos pr c.per (S.map (LinearMap.fst ℂ A B)) (by
      intro i x hx
      obtain ⟨y,hy⟩ := (cov i).fst x hx
      exact ⟨_,inc i hy,rfl⟩)
    intro x
    obtain ⟨⟨u,v⟩,hm,e⟩ := (show x ∈ S.map (LinearMap.fst ℂ A B) by rw [top]; trivial)
    change u = x at e
    exact ⟨v,e ▸ hm⟩
  · have top := phases c.pos pr c.per' (S.map (LinearMap.snd ℂ A B)) (by
      intro i y hy
      obtain ⟨x,hx⟩ := (cov i).snd y hy
      exact ⟨_,inc i hx,rfl⟩)
    intro y
    obtain ⟨⟨u,v⟩,hm,e⟩ := (show y ∈ S.map (LinearMap.snd ℂ A B) by rw [top]; trivial)
    change v = y at e
    exact ⟨u,e ▸ hm⟩

theorem close_graph (c : Cycle g z n) (pr : IsPrimitiveRoot a n) (h : Based V W U X)
    (f : Faithful U) (vac : (V.vacuum,W.vacuum) ∈ U)
    (om : (V.conformalVector,W.conformalVector) ∈ U)
    {t : ℂ} (ret : wheel V W U X t n = U)
    (cov : ∀ i, Covers g z (a^i) (wheel V W U X t i)) :
    ∃ j : Inclusion V W, Function.Bijective j.f := by
  obtain ⟨j,b,_⟩ := close_graph_over c pr h f vac om ret cov
  exact ⟨j,b⟩

#print axioms close_graph
end MonsterRoute.Products
