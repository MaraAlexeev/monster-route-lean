import JetAffine

/-! Expand one or two additional powers of the first coordinate
about the collision point. -/
noncomputable section
namespace MonsterRoute.Fractional.Jet
set_option maxHeartbeats 1500000

variable {f g h r t u v : ℕ → ℂ}

theorem Short.add' (hf : Short f) (hg : Short g) : Short (fun i => f i + g i) := by
  obtain ⟨d,p⟩ := hf
  obtain ⟨e,q⟩ := hg
  exact ⟨max d e,fun i hi => by simp only [p i (by omega),q i (by omega),add_zero]⟩

def nextSum (f : ℕ → ℂ) (i : ℕ) := f i + f (i+1)

theorem Short.nextSum' (hf : Short f) : Short (nextSum f) := hf.add' hf.tail

theorem successor (k : ℂ) (hf : Short f) :
    J (k+1) 1 f = J k 1 (nextSum f) := by
  rw [raise k 1 hf,one_smul,← plus k 1 hf hf.tail]
  rfl

theorem successor_two (k : ℂ) (hf : Short f) :
    J (k+2) 1 f = J k 1 (nextSum (nextSum f)) := by
  rw [show k+2 = k+1+1 by ring,successor _ hf,successor _ hf.nextSum']

theorem seven (a b k s : ℂ)
    (hf : Short f) (hg : Short g) (hh : Short h) (hr : Short r) (ht : Short t)
    (hu : Short u) (hv : Short v) {x : ℕ → ℂ}
    (eq : ∀ i, x i = f i + g i + h i + a*r i + b*t i + u i + v i) :
    J k s x = J k s f + J k s g + J k s h + a*J k s r + b*J k s t + J k s u + J k s v := by
  have d := (hf.add' hg).add' hh
  have e := d.add' (hr.times (fun _ => a))
  have p := e.add' (ht.times (fun _ => b))
  rw [congr eq,plus _ _ (p.add' hu) hv,plus _ _ p hu,plus _ _ e (ht.times _),
    plus _ _ d (hr.times _),plus _ _ (hf.add' hg) hh,plus _ _ hf hg]
  have m (c : ℂ) (y : ℕ → ℂ) : J k s (fun i => c*y i) = c * J k s y := scale k s c y
  rw [m,m]

#print axioms seven
#print axioms successor_two
end MonsterRoute.Fractional.Jet
end
