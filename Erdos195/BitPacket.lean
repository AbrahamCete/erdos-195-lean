import Erdos195.Packet

/-!
# The binary subproblem

Sorting the packet by q is an extra condition. We allow its trial
tail to use a completely independent binary preference e.
-/

namespace Erdos195.Packets

open Ray

def SortedBy (p : Data) (q : Preference) : Prop :=
  ∀ a ∈ p.S, ∀ b ∈ p.S, code q a < code q b → p.r a < p.r b

namespace BitPacket

/-- At a split where a precedes b in the packet:
* crossing to two negative points forces the same direction in e;
* if that direction holds in e and the extensions are nonnegative,
  at least one of them must still be in the packet.

The parameters Q,E can be arbitrary local bits (even for noncanonical
representatives). For actual packets these bits are given by `bit`. -/
def Laws (S : ℤ → Prop) (Q E : Preference) :=
  ∀ k r (i j : ℤ), i%2 ≠ j%2 → i%2 = Q k r % 2 →
    let a := 2^k*i+r
    let b := 2^k*j+r
    S a → S b →
      (2*b-a < 0 → i%2 = E k r % 2) ∧
      (0 ≤ 3*b-2*a → i%2 = E k r % 2 → S (2*b-a) ∨ S (3*b-2*a))

theorem laws_of_packet {p : Data} {q : Preference} (hp : Packet p) (h : SortedBy p q) :
    Laws (· ∈ p.S) (bit q) (bit p.e) := by
  intro k r i j hd he a b ha hb
  have cmp (e : Preference) : code e a < code e b ↔ i%2 = bit e k r % 2 := by
    rw [show bit e k r % 2 = bit e k r by have := bit_cases e k r; omega]
    exact code_split e k r hd
  have hab := h a ha b hb ((cmp q).mpr he)
  have ht := hp a ha b hb hab
  have hb₀ := (p.bounded _ hb).1
  obtain ⟨l,s⟩ := split_exists (show a ≠ b from fun h => ne_of_lt hab (congrArg p.r h))
  constructor
  · intro hn
    rcases ht with ⟨hc,_⟩ | ⟨hd,_⟩ | ⟨_,_,⟨_,_,he⟩ | ⟨_,_⟩ | ⟨_,_⟩⟩
    · have := (p.bounded _ hc).1; omega
    · have := (p.bounded _ hd).1; omega
    · exact (cmp p.e).mp ((s.order_last p.e).mp he)
    · omega
    · omega
  · intro hn hf
    rcases ht with ⟨hc,_⟩ | ⟨hd,_⟩ | ⟨_,_,⟨_,_,_⟩ | ⟨_,_⟩ | ⟨_,_,he⟩⟩
    · exact .inl hc
    · exact .inr hd
    · omega
    · omega
    · exact False.elim (lt_asymm he ((s.order_last p.e).mpr ((cmp p.e).mpr hf)))

def Full (S : ℤ → Prop) := ∀ x : ℤ, 0 ≤ x → x < 10 → S x

/-- A positive dilation with sign-preserving translation. -/
def Proper (h : ℕ) (u r : ℤ) := u%2 = 1 ∧ 2 ≤ 2^h*u ∧ 0 ≤ r ∧ r < 2^h*u

structure Frame where
  S : ℤ → Prop
  Q : Preference
  E : Preference
  full : Full S
  laws : Laws S Q E
  thin : ∀ h u r, Proper h u r → ¬ Full (fun x => S (2^h*u*x+r))

namespace Frame

variable (f : Frame)

/-- `i=0` means the packet preference and `i=1` the tail preference. -/
def F (i k : ℕ) (r t : ℤ) := (if i=0 then f.Q else f.E) k r % 2 = t

theorem rev0 {i k : ℕ} {r : ℤ} (h : f.F i k r 0 → False) : f.F i k r 1 :=
  (Int.emod_two_eq_zero_or_one ((if i=0 then f.Q else f.E) k r)).resolve_left h

theorem rev1 {i k : ℕ} {r : ℤ} (h : f.F i k r 1 → False) : f.F i k r 0 :=
  (Int.emod_two_eq_zero_or_one ((if i=0 then f.Q else f.E) k r)).resolve_right h

theorem start (x : ℤ) (h : 0 ≤ x ∧ x < 10) : (¬ f.S x) → False :=
  fun hx => hx (f.full x h.1 h.2)

def Info (a b : ℤ) (k : ℕ) (r i j t : ℤ) :=
  a = 2^k*i+r ∧ b = 2^k*j+r ∧ i%2 ≠ j%2 ∧ i%2 = t

instance (a b : ℤ) (k : ℕ) (r i j t : ℤ) : Decidable (Info a b k r i j t) := by
  unfold Info; infer_instance

instance (h : ℕ) (u r : ℤ) : Decidable (Proper h u r) := by
  unfold Proper; infer_instance

theorem cross (a b : ℤ) (k : ℕ) (r i j t : ℤ)
    (h : Info a b k r i j t ∧ 2*b-a < 0) :
    f.S a → f.S b → f.F 0 k r t → f.F 1 k r (1-t) → False := by
  obtain ⟨⟨rfl,rfl,hd,rfl⟩,hn⟩ := h
  intro ha hb hq he
  have hh := (f.laws k r i j hd (Eq.symm hq) ha hb).1 hn
  change f.E k r % 2 = 1-i%2 at he
  omega

theorem fork (a b : ℤ) (k : ℕ) (r i j t : ℤ)
    (h : Info a b k r i j t ∧ 0 ≤ 3*b-2*a) :
    f.S a → f.S b → f.F 0 k r t → f.F 1 k r t →
      (¬ f.S (2*b-a)) → (¬ f.S (3*b-2*a)) → False := by
  obtain ⟨⟨rfl,rfl,hd,rfl⟩,hn⟩ := h
  intro ha hb hq he hc hd'
  exact ((f.laws k r i j hd (Eq.symm hq) ha hb).2 hn (Eq.symm he)).elim hc hd'

theorem hole (h : ℕ) (u r : ℤ) (hp : Proper h u r)
    (h0 : f.S (2^h*u*0+r))
    (h1 : f.S (2^h*u*1+r))
    (h2 : f.S (2^h*u*2+r))
    (h3 : f.S (2^h*u*3+r))
    (h4 : f.S (2^h*u*4+r))
    (h5 : f.S (2^h*u*5+r))
    (h6 : f.S (2^h*u*6+r))
    (h7 : f.S (2^h*u*7+r))
    (h8 : f.S (2^h*u*8+r))
    (h9 : f.S (2^h*u*9+r)) : False := by
  apply f.thin h u r hp
  intro x hx hx'
  have cases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

end Frame
end BitPacket
end Erdos195.Packets
