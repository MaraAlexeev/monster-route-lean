import CoprimeCrossing
import PowerSector

/-! The self-orbifold of the product turn, when compared over inverse
neutral maps, supplies both ordinary crossings. In order six we use its
third and fourth sectors. No identification of their lift eigenvalues
with eigenvalues on either final successor is required. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA Products Fractional
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1450000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Obj} {g h t : Aut X.V} {z : Aut Y.V} {n N : ℕ} {a : ℂ}
  {e : ExtendsFixed t Y.V}

/-- A comparison with the product-turn successor, including its neutral
restriction. The power k only chooses a generator of the dual. -/
def Exchange (e : ExtendsFixed t Y.V) (z : Aut Y.V) (a : ℂ) (N : ℕ)
    (O : Inclusion (fixedTheory t) (fixedTheory t)) : Prop :=
  ∃ (F : Inclusion Y.V X.V) (k : ℕ), Function.Bijective F.f ∧ IsPrimitiveRoot (a^k) N ∧
    (∀ u : (orbifold (Subgroup.zpowers t)).carrier, F.f (e.f (O.f u)) = u.val) ∧
    ∀ y, F.f ((z^k) y) = t (F.f y)

theorem Exchange.passage {O : Inclusion (fixedTheory t) (fixedTheory t)} {m d i : ℕ}
    (E : Exchange (X := X) e z a N O) (pm : 0 < m) (pd : 0 < d) (eq : N = d*m)
    (per : h^m = 1) (he : t^i = h) (sec : Sector N i e z (a^i))
    (labels : ∀ b : ℂ, IsPrimitiveRoot b N → IsPrimitiveRoot (b^i) m ∧
      ∀ x ∈ part t (b^i), g x = x ∧ h x = b^i • x) :
    Passage (X := X) g h t m O := by
  obtain ⟨F,k,bij,pr,base,turn⟩ := E
  let G := F.inverse bij
  have left (x) : G.f (F.f x) = x := (LinearEquiv.ofBijective F.f bij).symm_apply_apply x
  obtain ⟨s,p,into,act,y,hy,ny⟩ := power_sector pm pd eq per he sec
  obtain ⟨pa,lab⟩ := labels _ pr
  have m : F.f y ∈ part t ((a^k)^i) := by
    rw [mem,← turn,power hy,map_smul,← pow_mul,mul_comm i,pow_mul]
  refine ⟨s,p.comp G.f,fun _ => into _,?_,_,pa,F.f y,(lab _ m).1,(lab _ m).2,?_⟩
  · intro u l x
    have b : G.f u.val = e.f (O.f u) := by rw [← left (e.f _),base]
    rw [LinearMap.comp_apply,G.hom.map_smul,b,act,LinearMap.comp_apply]
  · rwa [LinearMap.comp_apply,left]

theorem odd_labels (hn : 1 < n) (odd : Odd n) (hg : t^(n+1) = g) (hh : t^n = h)
    (b : ℂ) (pr : IsPrimitiveRoot b (2*n)) :
    (IsPrimitiveRoot (b^n) 2 ∧ ∀ x ∈ part t (b^n), g x = x ∧ h x = b^n • x) ∧
    (IsPrimitiveRoot (b^(n+1)) n ∧ ∀ x ∈ part t (b^(n+1)), h x = x ∧ g x = b^(n+1) • x) := by
  obtain ⟨r,hr⟩ := odd
  have pn : 0 < n := by omega
  have p : IsPrimitiveRoot (b^n) 2 := IsPrimitiveRoot.pow (by omega : 0 < 2*n) pr (by omega : 2*n = n*2)
  have q : IsPrimitiveRoot (b^(n+1)) n := by
    constructor
    · rw [← pow_mul,show (n+1)*n = (2*n)*(r+1) by rw [show n+1 = 2*(r+1) by omega]; ring,
        pow_mul,pr.pow_eq_one,one_pow]
    · intro i e
      rw [← pow_mul] at e
      have d := dvd_trans (dvd_mul_left n 2) (pr.dvd_of_pow_eq_one _ e)
      rw [add_mul,one_mul] at d
      simpa using Nat.dvd_sub d (dvd_mul_right n i)
  have p1 : (b^n)^n = b^n := by
    conv_lhs => rhs; rw [hr]
    rw [pow_succ,pow_mul,p.pow_eq_one,one_pow,one_mul]
  refine ⟨⟨p,?_⟩,⟨q,?_⟩⟩
  · intro x hx
    rw [← hg,← hh,power hx,power hx,pow_succ,p1,← pow_two,p.pow_eq_one,one_smul]
    exact ⟨rfl,rfl⟩
  · intro x hx
    rw [← hg,← hh,power hx,power hx,pow_succ (b^(n+1)) n,q.pow_eq_one,one_smul,one_mul]
    exact ⟨rfl,rfl⟩

theorem exchange_crossing (hn : 1 < n) (odd : Odd n)
    (comm : Commute g h) (pg : g^n = 1) (ph : h^2 = 1)
    {z : Aut Y.V} {e : ExtendsFixed (g*h) Y.V}
    (sec : ∀ i : ℕ, 0 < i → i < 2*n → Sector (2*n) i e z (a^i))
    {P Q : Inclusion (fixedTheory (g*h)) (fixedTheory (g*h))} (l : Function.LeftInverse Q.f P.f) (r : Function.RightInverse Q.f P.f)
    (x : Exchange (X := X) e z a (2*n) P) (y : Exchange (X := X) e z a (2*n) Q) :
    Crossing (X := X) g h (g*h) n 2 := by
  have hodd : h^n = h := by
    obtain ⟨k,hk⟩ := odd
    rw [hk,pow_succ,pow_mul,ph,one_pow,one_mul]
  have hh : (g*h)^n = h := by rw [comm.mul_pow,pg,hodd,one_mul]
  have hg : (g*h)^(n+1) = g := by rw [pow_succ,hh,← mul_assoc,← comm.eq,mul_assoc,← pow_two,ph,mul_one]
  exact ⟨P,Q,l,r,
    x.passage (by decide) (by omega : 0 < n) (by omega) ph hh (sec n (by omega) (by omega))
      (fun b p => (odd_labels hn odd hg hh b p).1),
    y.passage (by omega) (by decide : 0 < 2) rfl pg hg (sec (n+1) (by omega) (by omega))
      (fun b p => (odd_labels hn odd hg hh b p).2)⟩

#print axioms Exchange.passage
#print axioms exchange_crossing
end MonsterRoute.Canonical
