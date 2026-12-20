import Erdos195.StretchCaps

/-!
# A minimax law for the number of hits in a moving window

Three translates of a window at ternary level j have, at level j+1,
at most twice as many total hits as the original window at level j.
Always choose the least populated lift. Crucially, one may round down
at *each* stage, not just at the end.
-/

namespace Erdos195.Stretch.Tree

def Trim (k : ℕ) (X : Set ℤ) := ∀ j, j < k → Miss X j

def shadow (X : Set ℤ) (k : ℕ) : Set ℤ :=
  {x | ∃ y ∈ X, y%3^k = x%3^k}

open Classical in
noncomputable def hit (X : Set ℤ) (x : ℤ) : ℤ := if x ∈ X then 1 else 0

noncomputable def tally (X : Set ℤ) (a : ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => tally X a n + hit X (a+n)

def worst : ℕ → ℤ → ℤ
  | 0, m => m
  | k+1, m => 2 * worst k m / 3

variable {X Y : Set ℤ} {k : ℕ} {a b x y : ℤ}

theorem hit_range (X : Set ℤ) (x : ℤ) : hit X x = 0 ∨ hit X x = 1 := by
  unfold hit
  split <;> simp

theorem tally_le (h : X ⊆ Y) (a : ℤ) (n : ℕ) : tally X a n ≤ tally Y a n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [tally,tally]
    apply add_le_add ih
    by_cases he : a+n ∈ X
    · simp [hit,he,h he]
    · have := hit_range Y (a+n)
      simp only [hit,he,↓reduceIte] at *
      omega

theorem shadow_mark (h : Miss X k) (x : ℤ) :
    ∃ j : ℤ, ∀ t : ℤ, x+3^k*t ∈ shadow X (k+1) →
      x ∈ shadow X k ∧ (x/3^k+t)%3 ≠ j%3 := by
  obtain ⟨j,hj⟩ := h (x%3^k)
  refine ⟨j,?_⟩
  rintro t ⟨y,hy,he⟩
  obtain ⟨u,hu⟩ := Int.dvd_iff_emod_eq_zero.mpr
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he)
  have he' : y = x+3^k*(t+3*u) := by
    rw [pow_succ,mul_assoc] at hu
    rw [mul_add]
    omega
  have hr : y%3^k = x%3^k := by rw [he',Int.add_mul_emod_self_left]
  refine ⟨⟨y,hy,hr⟩,?_⟩
  have hn := hj y hy hr
  rw [he',Int.add_mul_ediv_left _ _ (by positivity),← add_assoc,Int.add_mul_emod_self_left] at hn
  exact hn

theorem shadow_sum (h : Miss X k) (x : ℤ) :
    hit (shadow X (k+1)) x + hit (shadow X (k+1)) (x+3^k) +
      hit (shadow X (k+1)) (x+2*3^k) ≤ 2*hit (shadow X k) x := by
  obtain ⟨j,hj⟩ := shadow_mark h x
  have h₀ := hj 0
  have h₁ := hj 1
  have h₂ := hj 2
  rw [mul_zero,add_zero,add_zero] at h₀
  rw [mul_one] at h₁
  rw [mul_comm _ 2] at h₂
  have ht (a b : ℤ) (ha : a%3 ≠ b%3) (hu : (a+1)%3 ≠ b%3)
      (hv : (a+2)%3 ≠ b%3) : False := by
    exact unequal a b 1 (by decide) (by simp [ha,hu]) (by simp [hu,hv])
  by_cases hx : x ∈ shadow X k
  · have hn (p : x ∈ shadow X (k+1)) (q : x+3^k ∈ shadow X (k+1))
        (r : x+2*3^k ∈ shadow X (k+1)) : False :=
      ht _ _ (h₀ p).2 (h₁ q).2 (h₂ r).2
    unfold hit
    rw [ite_eq_left hx]
    split_ifs <;> first | decide | exact (hn (by assumption) (by assumption) (by assumption)).elim
  · have hn₀ : x ∉ shadow X (k+1) := fun h => hx (h₀ h).1
    have hn₁ : x+3^k ∉ shadow X (k+1) := fun h => hx (h₁ h).1
    have hn₂ : x+2*3^k ∉ shadow X (k+1) := fun h => hx (h₂ h).1
    simp [hit,hx,hn₀,hn₁,hn₂]

theorem accounting (h : Miss X k) (a : ℤ) (n : ℕ) :
    tally (shadow X (k+1)) a n + tally (shadow X (k+1)) (a+3^k) n +
      tally (shadow X (k+1)) (a+2*3^k) n ≤ 2*tally (shadow X k) a n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    simp only [tally]
    rw [add_right_comm a (3^k) n,add_right_comm a (2*3^k) n]
    have := shadow_sum h (a+n)
    omega

theorem thin (h : Trim k X) (a : ℤ) (n : ℕ) :
    ∃ b : ℤ, a ≤ b ∧ b < a+3^k ∧ tally (shadow X k) b n ≤ worst k n := by
  induction k with
  | zero =>
    refine ⟨a,le_rfl,by simp,?_⟩
    rw [worst]
    induction n with
    | zero => simp [tally]
    | succ n ih =>
      rw [tally]
      have := hit_range (shadow X 0) (a+n)
      omega
  | succ k ih =>
    obtain ⟨b,hb,hu,hl⟩ := ih (fun i hi => h i (by omega))
    have ht := accounting (h k (by omega)) b n
    rw [worst,pow_succ]
    by_cases h₀ : tally (shadow X (k+1)) b n ≤ 2*worst k n / 3
    · exact ⟨b,hb,by omega,h₀⟩
    by_cases h₁ : tally (shadow X (k+1)) (b+3^k) n ≤ 2*worst k n / 3
    · exact ⟨b+3^k,by omega,by omega,h₁⟩
    · exact ⟨b+2*3^k,by omega,by omega,by omega⟩

theorem sparse (h : Trim k X) (a : ℤ) (n : ℕ) :
    ∃ b : ℤ, a ≤ b ∧ b < a+3^k ∧ tally X b n ≤ worst k n := by
  obtain ⟨b,hb,hu,hl⟩ := thin h a n
  exact ⟨b,hb,hu,(tally_le (X := X) (Y := shadow X k) (fun x hx => ⟨x,hx,rfl⟩) _ _).trans hl⟩

end Erdos195.Stretch.Tree
