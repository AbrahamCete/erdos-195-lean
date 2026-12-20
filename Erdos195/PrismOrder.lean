import Erdos195.RayBits

/-!
# Orders obtained by stacking partial arithmetic coordinates

The first layer compares the integer itself. At every further layer,
compare the new coordinate in signed binary order. A tie at zero uses
the reverse of the preceding order; a nonzero tie starts over.
-/

namespace Erdos195.Prism

/-- An auxiliary order need not have finite initial intervals. -/
structure Line where
  lt : ℤ → ℤ → Prop
  irrefl : ∀ a, ¬ lt a a
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  total : ∀ {a b}, a ≠ b → lt a b ∨ lt b a

namespace Line

variable (q : Line) {a b c d : ℤ}

theorem asymm (h : q.lt a b) (g : q.lt b a) : False :=
  q.irrefl a (q.trans h g)

def rev : Line where
  lt a b := q.lt b a
  irrefl := q.irrefl
  trans h g := q.trans g h
  total h := q.total h.symm

def bits : Line where
  lt a b := code (fun _ _ => 0) a < code (fun _ _ => 0) b
  irrefl _ := lt_irrefl _
  trans := lt_trans
  total h := lt_or_gt_of_ne ((code_injective _).ne h)

theorem origin (h : b ≠ 0) : bits.lt 0 b := by
  rcases bits.total h.symm with hv | hv
  · exact hv
  change ∃ i, _ ∧ key (fun _ _ => 0) b i < key (fun _ _ => 0) 0 i at hv
  obtain ⟨i, _, hi⟩ := hv
  simp [key, Bool.lt_iff] at hi

/-- Four comparisons come in two opposite pairs on a progression. -/
def Alternates (a b c d : ℤ) : Prop :=
  (q.lt a b ↔ q.lt c b) ∧ (q.lt a b ↔ q.lt c d)

theorem Alternates.rev {q : Line} (h : q.Alternates a b c d)
    (hab : a ≠ b) (hcb : c ≠ b) (hcd : c ≠ d) :
    q.rev.Alternates a b c d := by
  have neg {x y : ℤ} (hxy : x ≠ y) : q.rev.lt x y ↔ ¬ q.lt x y :=
    ⟨fun h g => q.asymm g h, fun h => (q.total hxy).resolve_left h⟩
  exact ⟨(neg hab).trans ((not_congr h.1).trans (neg hcb).symm),
    (neg hab).trans ((not_congr h.2).trans (neg hcd).symm)⟩

theorem alternate (hab : a ≠ b) (hc : c = 2*b-a) (hd : d = 3*b-2*a) :
    bits.Alternates a b c d := by
  obtain ⟨_, hs⟩ := Ray.split_exists hab
  subst c d
  exact ⟨(hs.order_third _).symm, (hs.order_last _).symm⟩

/-- Different fibres are compared by their coordinate. -/
def attach (v : ℤ → ℤ) (w : ℤ → Line) : Line where
  lt a b := bits.lt (v a) (v b) ∨ v a = v b ∧ (w (v a)).lt a b
  irrefl a h := by
    rcases h with h | h
    · exact bits.irrefl _ h
    · exact (w _).irrefl a h.2
  trans {a b c} h g := by
    rcases h with h | ⟨h, ha⟩ <;> rcases g with g | ⟨g, hb⟩
    · exact .inl (bits.trans h g)
    · exact .inl (g ▸ h)
    · exact .inl (h.symm ▸ g)
    · rw [← h] at hb
      exact .inr ⟨h.trans g, (w _).trans ha hb⟩
  total {a b} h := by
    by_cases he : v a = v b
    · rcases (w (v a)).total h with g | g
      · exact .inl (.inr ⟨he, g⟩)
      · rw [he] at g
        exact .inr (.inr ⟨he.symm, g⟩)
    exact (bits.total he).imp Or.inl Or.inl

def lift (v : ℤ → ℤ) : Line := attach v (fun z => if z = 0 then q.rev else bits)

theorem tie {v : ℤ → ℤ} (h : v a = v b) :
    (q.lift v).lt a b ↔ (if v a = 0 then q.rev else bits).lt a b := by
  change (bits.lt (v a) (v b) ∨ v a = v b ∧ _) ↔ _
  rw [← h]
  simp only [bits.irrefl, true_and, false_or]

theorem zero {v : ℤ → ℤ} (ha : v a = 0) (hb : v b = 0) :
    (q.lift v).lt a b ↔ q.lt b a := by
  rw [q.tie (ha.trans hb.symm), ite_eq_left ha]
  rfl

theorem first {v : ℤ → ℤ} (ha : v a = 0) (hb : v b ≠ 0) :
    (q.lift v).lt a b :=
  .inl (ha.symm ▸ origin hb)

theorem distinct {v : ℤ → ℤ} (h : v a ≠ v b) :
    (q.lift v).lt a b ↔ bits.lt (v a) (v b) :=
  ⟨fun g => g.resolve_right (fun k => h k.1), Or.inl⟩

theorem step {v : ℤ → ℤ} (hab : a ≠ b) (hc : c = 2*b-a) (hd : d = 3*b-2*a)
    (hc' : v c = 2*v b-v a) (hd' : v d = 3*v b-2*v a)
    (older : v a = 0 → v b = 0 → v c = 0 → v d = 0 → q.Alternates a b c d) :
    (q.lift v).Alternates a b c d := by
  unfold Alternates
  by_cases hv : v a = v b
  · have hcb : v c = v b := by omega
    have hcd : v c = v d := by omega
    rw [q.tie hv, q.tie hcb, q.tie hcd, hcb, ← hv]
    by_cases h : v a = 0
    · rw [ite_eq_left h]
      exact (older h (by omega) (by omega) (by omega)).rev hab (by omega) (by omega)
    rw [ite_eq_right h]
    exact alternate hab hc hd
  rw [q.distinct hv, q.distinct (show v c ≠ v b by omega),
    q.distinct (show v c ≠ v d by omega)]
  exact alternate hv hc' hd'

end Line
end Erdos195.Prism
