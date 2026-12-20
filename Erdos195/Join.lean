import Erdos195.Packet

/-!
# Joining packets

The slow packet is chosen first. One initial interval on the fast
side shields *all* interactions across the split, including those
with prescribed markers. The children need not resemble one another.
-/

namespace Erdos195.Packets

open Ray

variable {q : Preference} {C : ℤ → Data} {M k : ℕ} {a b : ℤ} {A : Set ℤ}

def Shadows (q : Preference) (C : ℤ → Data) (M : ℕ) : Prop :=
  ∀ b ∈ (join q C).S, ¬Fast q b → ∀ x : ℤ, Fast q x →
    0 ≤ x → x ≤ 2*b + M → x ∈ (join q C).S

def branch (A : Set ℤ) (j : ℤ) : Set ℤ := {x | 2*x+j ∈ A}

theorem Shadows.across (hs : Shadows q C M) (hb : b ∈ (join q C).S)
    (hd : a%2 ≠ b%2) (ha : Fast q a) (hm : -(M:ℤ) ≤ a) :
    Rebuff (join q C) b (2*b-a) (3*b-2*a) := by
  have hb₀ := ((join q C).bounded b hb).1
  have hf : ¬Fast q b := by unfold Fast at *; omega
  by_cases h : 0 ≤ 2*b-a
  · have hc : Fast q (2*b-a) := by unfold Fast at *; omega
    have hc' := hs _ hb hf _ hc h (by omega)
    exact .inl ⟨hc',(fast_first hc' hb (by omega)).mpr hc⟩
  · have hn (z : ℤ) (hz : z < 0) : z ∉ (join q C).S :=
      fun hm => not_lt_of_ge ((join q C).bounded z hm).1 hz
    refine .inr (.inr ⟨hn _ (by omega),hn _ (by omega),.inl ⟨by omega,by omega,?_⟩⟩)
    apply (root_lt _ (by omega : (2*b-a)%2 ≠ (3*b-2*a)%2)).mpr
    change (2*b-a)%2 = q 0 0 % 2
    unfold Fast at ha
    omega

theorem Shadows.marker (hs : Shadows q C M) (hb : b ∈ (join q C).S)
    (hd : a%2 ≠ b%2) (ha : ¬Fast q a) (hc : 0 ≤ 2*b-a) (hd' : 0 ≤ 3*b-2*a) :
    Rebuff (join q C) b (2*b-a) (3*b-2*a) := by
  have hb₀ := ((join q C).bounded b hb).1
  have hs' : ¬Fast q (2*b-a) := by unfold Fast at *; omega
  have hf : Fast q (3*b-2*a) := by unfold Fast at *; omega
  have h : (3*b-2*a)%2 ≠ (2*b-a)%2 := by omega
  by_cases hm : 2*b-a ∈ (join q C).S
  · have hn := hs _ hm hs' _ hf hd' (by omega)
    exact .inr (.inl ⟨hn,fun _ => (fast_first hn hm h).mpr hf⟩)
  by_cases hn : 3*b-2*a ∈ (join q C).S
  · exact .inr (.inl ⟨hn,fun he => False.elim (hm he)⟩)
  exact .inr (.inr ⟨hm,hn,.inr (.inr ⟨hc,hd',(root_lt _ h).mpr hf⟩)⟩)

theorem join_packet (hs : Shadows q C M)
    (H : ∀ j, 0 ≤ j → j < 2 → Packet (C j)) : Packet (join q C) := by
  intro a ha b hb h
  by_cases he : a%2 = b%2
  · have hl : 0 ≤ a%2 := by omega
    have hu : a%2 < 2 := by omega
    have h₁ : a = 2*(a/2)+a%2 := by omega
    have h₂ : b = 2*(b/2)+a%2 := by omega
    have h' := (rank_lift q C hl hu (a/2) (b/2)).mp (by rwa [← h₁, ← h₂])
    have hb' : b/2 ∈ (C (a%2)).S := by rw [he]; exact hb
    have w := rebuff_lift q C hl hu (H _ hl hu (a/2) ha (b/2) hb' h')
    rwa [← h₁, ← h₂] at w
  · have := ((join q C).bounded a ha).1
    exact hs.across hb he ((fast_first ha hb he).mp h) (by omega)

theorem join_service (hs : Shadows q C M) (hA : ∀ a ∈ A, -(M:ℤ) ≤ a)
    (H : ∀ j, 0 ≤ j → j < 2 → Service (C j) (branch A j)) :
    Service (join q C) A := by
  intro a ha b hb h hc hd
  by_cases he : a%2 = b%2
  · have hl : 0 ≤ a%2 := by omega
    have hu : a%2 < 2 := by omega
    have h₁ : a = 2*(a/2)+a%2 := by omega
    have h₂ : b = 2*(b/2)+a%2 := by omega
    have ha' : a/2 ∈ branch A (a%2) := by change 2*(a/2)+a%2 ∈ A; rwa [← h₁]
    have hb' : b/2 ∈ (C (a%2)).S := by rw [he]; exact hb
    have w := rebuff_lift q C hl hu
      (H _ hl hu _ ha' _ hb' (by omega) (by omega) (by omega))
    rwa [← h₁, ← h₂] at w
  · by_cases hf : Fast q a
    · exact hs.across hb he hf (hA a ha)
    · exact hs.marker hb he hf hc hd

theorem join_aligned
    (H : ∀ j, 0 ≤ j → j < 2 → Aligned (C j) (sub q j) k) :
    Aligned (join q C) q (k+1) := by
  constructor
  · rintro (_|j) hj
    · rfl
    · funext r
      change (C (r%2)).e j (r/2) = _
      rw [(H _ (by omega) (by omega)).same j (by omega)]
      simp only [sub, show 2*(r/2)+r%2 = r by omega]
  · rintro (_|j) hj x y hx hy s h
    · have hxy : x%2 ≠ y%2 := by
        obtain ⟨r,u,v,hr,hr',hd,rfl,rfl⟩ := s
        simp only [pow_zero, one_mul] at *
        omega
      exact (fast_first hx hy hxy).mpr ((root_lt _ hxy).mp h)
    · obtain ⟨he,t⟩ := split_down s
      have hl : 0 ≤ x%2 := by omega
      have hu : x%2 < 2 := by omega
      have h₁ : x = 2*(x/2)+x%2 := by omega
      have h₂ : y = 2*(y/2)+x%2 := by omega
      have h' := (child_lt q hl hu (x/2) (y/2)).mp (by rwa [← h₁, ← h₂])
      have hy' : y/2 ∈ (C (x%2)).S := by rw [he]; exact hy
      have w := (rank_lift q C hl hu _ _).mpr
        ((H _ hl hu).sorted (by omega) hx hy' t h')
      rwa [← h₁, ← h₂] at w

/-- Pick the slow child first. The coverage requested of the fast one
may depend on its actual support, but not conversely. -/
theorem choose_children (q : Preference) (n M : ℕ) (P : ℤ → Data → Prop)
    (h : ∀ j : ℤ, 0 ≤ j → j < 2 → ∀ N : ℕ, ∃ p, Covers p N ∧ P j p) :
    ∃ C : ℤ → Data, Covers (join q C) n ∧ Shadows q C M ∧
      ∀ j, 0 ≤ j → j < 2 → P j (C j) := by
  let f := q 0 0 % 2
  have hf : 0 ≤ f ∧ f < 2 := by unfold f; omega
  obtain ⟨s,hs,hs'⟩ := h (1-f) (by omega) (by omega) n
  obtain ⟨t,ht,ht'⟩ := h f hf.1 hf.2 (n+2*s.cap+M+2)
  let C := fun j : ℤ => if j = f then t else s
  refine ⟨C,?_,?_,?_⟩
  · intro x hx hx'
    change x/2 ∈ (C (x%2)).S
    unfold C
    split
    · apply ht <;> omega
    · apply hs <;> omega
  · intro b hb hslow x hfast hx hx'
    change b%2 ≠ f at hslow
    change x%2 = f at hfast
    change b/2 ∈ (C (b%2)).S at hb
    change x/2 ∈ (C (x%2)).S
    simp only [C, ite_eq_right hslow] at hb
    simp only [C, ite_eq_left hfast]
    have := s.bounded _ hb
    apply ht <;> omega
  · intro j hj hj'
    unfold C
    split
    · subst j; exact ht'
    · have : j = 1-f := by omega
      rwa [this]

end Erdos195.Packets
