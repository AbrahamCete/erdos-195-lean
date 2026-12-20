import Erdos195.Concentration

/-!
# Four-way signed fork, with no downward closure or order assumptions

If a preferred pair has third terms on opposite rays when read in the
two possible directions, at least one of the four continuations must
have been covered. We show that this weak requirement alone prevents
an arbitrarily long central interval.
-/

namespace Erdos195.SignedFan

open Ray Packets

variable {e : Preference} {S : Set ℤ} {T x y a b r j H B : ℤ}

def Law (e : Preference) (S : Set ℤ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, 0 ≤ 2*b-a → 2*a-b < 0 → code e a < code e b →
    2*b-a ∈ S ∨ 3*b-2*a ∈ S ∨ 2*a-b ∈ S ∨ 3*a-2*b ∈ S

def Mirror (S : Set ℤ) : Set ℤ := {x | rev x ∈ S}

theorem finite_mirror (hf : S.Finite) : (Mirror S).Finite :=
  Set.Finite.preimage (f := rev) (fun _ _ _ _ he => by unfold rev at he; omega) hf

theorem Law.mirror (h : Law e S) : Law (dual e) (Mirror S) := by
  intro a ha b hb hc hd he
  obtain ⟨k,s⟩ := split_exists (show a ≠ b by omega)
  have he' := s.dual_lt he
  rw [dual_dual] at he'
  have hu := h (rev b) hb (rev a) ha (by unfold rev; omega) (by unfold rev; omega) he'
  rw [show 2*rev a-rev b = rev (2*a-b) by unfold rev; ring,
      show 3*rev a-2*rev b = rev (3*a-2*b) by unfold rev; ring,
      show 2*rev b-rev a = rev (2*b-a) by unfold rev; ring,
      show 3*rev b-2*rev a = rev (3*b-2*a) by unfold rev; ring] at hu
  rcases hu with u | u | u | u
  · exact .inr (.inr (.inl u))
  · exact .inr (.inr (.inr u))
  · exact .inl u
  · exact .inr (.inl u)

theorem Law.part (h : Law e S) (hj : 0 ≤ j) (hj' : j < 2) :
    Law (sub e j) (Fan.Part j S) := by
  intro a ha b hb hc hd he
  have hu := h (2*a+j) ha (2*b+j) hb (by omega) (by omega)
    ((child_lt e hj hj' a b).mpr he)
  rw [show 2*(2*b+j)-(2*a+j) = 2*(2*b-a)+j by ring,
      show 3*(2*b+j)-2*(2*a+j) = 2*(3*b-2*a)+j by ring,
      show 2*(2*a+j)-(2*b+j) = 2*(2*a-b)+j by ring,
      show 3*(2*a+j)-2*(2*b+j) = 2*(3*a-2*b)+j by ring] at hu
  exact hu

def shift (e : Preference) (H : ℤ) : Preference := fun k r => bit e k (r-H)

theorem shift_lt (he : code (shift e H) a < code (shift e H) b) :
    code e (a-H) < code e (b-H) := by
  obtain ⟨k,r,i,j,hr,hr',hd,rfl,rfl⟩ := first_split a b
    (fun h => ne_of_lt he (congrArg (code (shift e H)) h))
  rw [code_split _ _ _ hd, bit_canonical _ k hr hr'] at he
  rw [add_sub_assoc,add_sub_assoc,code_split _ _ _ hd]
  have := bit_cases e k (r-H)
  unfold shift at he
  omega

def Slid (S : Set ℤ) (H : ℤ) : Set ℤ := {x | 0 ≤ x-H ∧ x-H ∈ S}

theorem finite_slid (hf : S.Finite) (H : ℤ) : (Slid S H).Finite := by
  have hs : {x : ℤ | x-H ∈ S}.Finite :=
    Set.Finite.preimage (f := fun x => x-H) (fun x _ y _ he => by
      change x-H = y-H at he
      omega) hf
  exact hs.subset (fun _ h => h.2)

/-- After shifting by an upper bound on the opposite ray, both reverse
continuations leave the full support, giving the one-ray fan law. -/
theorem Law.slid (h : Law e S) (hH : 0 ≤ H) (hb : ∀ x ∈ S, -H ≤ x) :
    Fan.Law (shift e H) (Slid S H) := by
  rintro a ⟨ha',ha⟩ b ⟨hb',hb'₁⟩ hl he
  have hu := h (a-H) ha (b-H) hb'₁ (by omega) (by omega) (shift_lt he)
  rw [show 2*(b-H)-(a-H) = 2*b-a-H by ring,
      show 3*(b-H)-2*(a-H) = 3*b-2*a-H by ring] at hu
  rcases hu with u | u | u | u
  · exact .inl ⟨by omega,u⟩
  · exact .inr ⟨by omega,u⟩
  · have := hb _ u; omega
  · have := hb _ u; omega

theorem agree (hf : S.Finite) (h : Law e S)
    (hc : ∀ z : ℤ, 0 ≤ z → z < 64 → z ∈ S) (hH : 0 ≤ H) (hb : ∀ z ∈ S, -H ≤ z)
    (hx : x ∈ S) (hy : y ∈ S) (hx' : H+127 < x) (hy' : H+127 < y) : x%4 = y%4 := by
  have hl : Fan.Net 64 (Slid S H) (H+63) := by
    intro r
    let a := (r-H)%64
    have hu := hc a (by unfold a; omega) (by unfold a; omega)
    exact ⟨a+H,⟨by unfold a; omega,by rwa [add_sub_cancel_right]⟩,by unfold a; omega,
      by unfold a; omega,by unfold a; omega⟩
  have hu := Fan.same_four (finite_slid hf H) (h.slid hH hb) hl
    (x := x+H) (y := y+H) ⟨by omega,by rwa [add_sub_cancel_right]⟩
    ⟨by omega,by rwa [add_sub_cancel_right]⟩ (by omega) (by omega)
  omega

/-- All sufficiently remote positive entries live in a single class
modulo eight when the opposite sign in the fast class is bounded. -/
theorem same_eight (hf : S.Finite) (h : Law e S)
    (hc : ∀ z : ℤ, 0 ≤ z → z < 128 → z ∈ S) (hB : 0 ≤ B)
    (hp : ∀ z ∈ S, B < z → z%2 = Fan.F e)
    (hn : ∀ z ∈ S, z%2 = Fan.F e → -B-1 ≤ z)
    (hx : x ∈ S) (hy : y ∈ S) (hx' : B+260 < x) (hy' : B+260 < y) :
    x%8 = y%8 := by
  have hF := Fan.F_bound e
  have hx₂ := hp x hx (by omega)
  have hy₂ := hp y hy (by omega)
  have hh : ∀ z ∈ Fan.Part (Fan.F e) S, -((B+2)/2) ≤ z := by
    intro z hz
    have := hn _ hz (by omega)
    omega
  have hu := agree (Fan.finite_part hf (Fan.F e)) (h.part hF.1 hF.2)
    (fun z hz hz' => hc (2*z+Fan.F e) (by omega) (by omega)) (by omega) hh
    (x := x/2) (y := y/2)
    (show 2*(x/2)+Fan.F e ∈ S by rwa [show 2*(x/2)+Fan.F e = x by omega])
    (show 2*(y/2)+Fan.F e ∈ S by rwa [show 2*(y/2)+Fan.F e = y by omega])
    (by omega) (by omega)
  omega

end Erdos195.SignedFan
