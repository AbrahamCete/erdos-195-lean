import Erdos195.RayBits

/-!
# An order-free obstruction to opposite preferences on the two rays

Work in coordinates in which the already covered interval is [0,N).
The preferences are allowed even for noncanonical representatives,
and need not be consistent under changes of representative. This makes
the obstruction hereditary under translation, reflection and dilation.
-/

namespace Erdos195.Envelope

/-- Only three requirements outside the protected interval. The first
two transfer coverage towards the center. The third is a disjunction,
not the requirement that both points be present. -/
def Rule (N : ℤ) (S : ℤ → Prop) (a b : ℤ) : Prop :=
  (N ≤ a → a < b → S b → S a) ∧
  (a < b → b < 0 → S a → S b) ∧
  (N ≤ 2*b-a → 2*a-b < 0 → S a → S b → S (2*b-a) ∨ S (2*a-b))

/-- The selected local quotient bit is fast on the right, slow on the left. -/
def Laws (N : ℤ) (S : ℤ → Prop) (e : Preference) : Prop :=
  ∀ k r (i j : ℤ), i%2 ≠ j%2 → i%2 = e k r % 2 →
    Rule N S (2^k*i+r) (2^k*j+r)

def Full (N : ℤ) (S : ℤ → Prop) := ∀ x, 0 ≤ x → x < N → S x

def Proper (k : ℕ) (r : ℤ) :=
  0 < k ∧ r < 2^k ∧ 21 ≤ 2^k*21 + r

/-- A minimal counterexample, after making the first split prefer one
by a possible reflection in the midpoint of the covered interval. -/
structure Frame where
  S : ℤ → Prop
  e : Preference
  full : Full 21 S
  laws : Laws 21 S e
  odd : e 0 0 % 2 = 1
  thin : ∀ k r, Proper k r → ¬ Full 21 (fun x => S (2^k*x+r))

namespace Frame

variable (f : Frame)

def F (k : ℕ) (r i : ℤ) := f.e k r % 2 = i

theorem rev0 {k : ℕ} {r : ℤ} (h : f.F k r 0 → False) : f.F k r 1 := by
  exact (Int.emod_two_eq_zero_or_one (f.e k r)).resolve_left h

theorem rev1 {k : ℕ} {r : ℤ} (h : f.F k r 1 → False) : f.F k r 0 := by
  exact (Int.emod_two_eq_zero_or_one (f.e k r)).resolve_right h

theorem start (x : ℤ) (h : 0 ≤ x ∧ x < 21) : (¬ f.S x) → False :=
  fun hx => hx (f.full x h.1 h.2)

theorem first : f.F 0 0 0 → False := by
  have := f.odd
  unfold F
  omega

def Data (a b : ℤ) (k : ℕ) (r i j t : ℤ) :=
  a = 2^k*i+r ∧ b = 2^k*j+r ∧ i%2 ≠ j%2 ∧ i%2 = t

instance (a b : ℤ) (k : ℕ) (r i j t : ℤ) : Decidable (Data a b k r i j t) := by
  unfold Data
  infer_instance

instance (k : ℕ) (r : ℤ) : Decidable (Proper k r) := by
  unfold Proper
  infer_instance

theorem here (a b : ℤ) (k : ℕ) (r i j t : ℤ)
    (h : Data a b k r i j t) (hf : f.F k r t) : Rule 21 f.S a b := by
  obtain ⟨rfl,rfl,hd,rfl⟩ := h
  exact f.laws k r i j hd hf.symm

theorem right (a b : ℤ) (k : ℕ) (r i j t : ℤ)
    (h : Data a b k r i j t ∧ 21 ≤ a ∧ a < b) :
    f.S b → f.F k r t → (¬ f.S a) → False :=
  fun hb hf ha => ha ((f.here a b k r i j t h.1 hf).1 h.2.1 h.2.2 hb)

theorem left (a b : ℤ) (k : ℕ) (r i j t : ℤ)
    (h : Data a b k r i j t ∧ a < b ∧ b < 0) :
    f.S a → f.F k r t → (¬ f.S b) → False :=
  fun ha hf hb => hb ((f.here a b k r i j t h.1 hf).2.1 h.2.1 h.2.2 ha)

theorem fork (a b : ℤ) (k : ℕ) (r i j t : ℤ)
    (h : Data a b k r i j t ∧ 21 ≤ 2*b-a ∧ 2*a-b < 0) :
    f.S a → f.S b → f.F k r t → (¬ f.S (2*b-a)) → (¬ f.S (2*a-b)) → False :=
  fun ha hb hf hc hd => ((f.here a b k r i j t h.1 hf).2.2 h.2.1 h.2.2 ha hb).elim hc hd

theorem hole (k : ℕ) (r : ℤ) (h : Proper k r)
    (h0 : f.S (2^k*0+r))
    (h1 : f.S (2^k*1+r))
    (h2 : f.S (2^k*2+r))
    (h3 : f.S (2^k*3+r))
    (h4 : f.S (2^k*4+r))
    (h5 : f.S (2^k*5+r))
    (h6 : f.S (2^k*6+r))
    (h7 : f.S (2^k*7+r))
    (h8 : f.S (2^k*8+r))
    (h9 : f.S (2^k*9+r))
    (h10 : f.S (2^k*10+r))
    (h11 : f.S (2^k*11+r))
    (h12 : f.S (2^k*12+r))
    (h13 : f.S (2^k*13+r))
    (h14 : f.S (2^k*14+r))
    (h15 : f.S (2^k*15+r))
    (h16 : f.S (2^k*16+r))
    (h17 : f.S (2^k*17+r))
    (h18 : f.S (2^k*18+r))
    (h19 : f.S (2^k*19+r))
    (h20 : f.S (2^k*20+r)) : False := by
  apply f.thin k r h
  intro x hx hx'
  have cases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 ∨ x = 18 ∨ x = 19 ∨ x = 20 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

end Frame
end Erdos195.Envelope
