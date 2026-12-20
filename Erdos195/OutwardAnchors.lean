import Erdos195.LaunchOutward

/-! # Descent is impossible in a ranking by natural numbers -/

namespace Erdos195.Outward

open Direction Inward

variable {p : Ranking} {V : ℤ} {K : ℕ}

def Stalled (p : Ranking) (V : ℤ) (K : ℕ) :=
  ∀ x t : ℤ, V ≤ x → 0 < t → (K:ℤ)*(2*t)+(x+2*t) ≤ 5*x →
    ThinStep (width K 2) t → p x < p (x+t) → p (x+t) < p (x+2*t) → False

def Anchor (p : Ranking) (V : ℤ) (K : ℕ) (x : ℤ) :=
  ∃ k : ℕ, 2*V ≤ x ∧ fee K 2*2^k ≤ x ∧ p (x+2^k) < p x

private theorem screened (hp : Function.Injective p) (h : Against p)
    (hv : 1 ≤ V) (hs : Stalled p V K) (x : ℤ) (k : ℕ) :
    Screen (fun i j => p (x+2^k*j) < p (x+2^k*i))
      (fun i => x+2^k*i) (2^k) V K 2 := by
  have hd : (0:ℤ) < 2^k := by positivity
  have hi : Function.Injective (fun i : ℤ => p (x+2^k*i)) :=
    fun _ _ he => mul_left_cancel₀ hd.ne' (add_left_cancel (hp he))
  refine ⟨⟨fun h₁ => not_lt_of_ge h₁.le,fun h₁ h₂ => h₂.trans h₁,
    fun hn => lt_or_gt_of_ne (hi.ne hn.symm)⟩,hd,fun _ _ => by ring,hv,?_,?_⟩
  · intro b t hb ht
    rw [show x+2^k*(b+3*t) = x+2^k*b+3*(2^k*t) by ring,
      show x+2^k*(b+2*t) = x+2^k*b+2*(2^k*t) by ring,
      show x+2^k*(b+t) = x+2^k*b+2^k*t by ring]
    exact fun h₁ h₂ h₃ => h _ _ (by omega) (mul_pos hd ht) h₃ h₂ h₁
  · intro b t ht hb hw he
    rw [show x+2^k*(b+2*t) = x+2^k*b+2*(2^k*t) by ring,add_sub_cancel_left] at hw
    rw [show x+2^k*(b+2*t) = x+2^k*b+2*(2^k*t) by ring,
      show x+2^k*(b+t) = x+2^k*b+2^k*t by ring]
    obtain ⟨i,z,hz,he⟩ := he
    exact fun h₁ h₂ => hs _ _ hb (mul_pos hd ht) hw
      ⟨k+i,z,hz,by rw [pow_add,he,mul_assoc]⟩ h₂ h₁

private theorem descending (hp : Function.Injective p) (h : Against p)
    (hv : 1 ≤ V) (hs : Stalled p V K) {x : ℤ} (ha : Anchor p V K x) :
    ∃ y : ℤ, Anchor p V K y ∧ p y < p x := by
  obtain ⟨k,ht,hc,hr⟩ := ha
  have s := screened hp h hv hs x k
  obtain ⟨i,g,hv',hc',hg,hi,hj⟩ := launch s (by simpa) (by simpa) (by simpa)
  obtain ⟨j,hg⟩ : ∃ j : ℕ, (2:ℤ)^k*g = 2^j := by
    rcases hg with rfl|rfl
    · exact ⟨k+1,by ring⟩
    exact ⟨k+2,by ring⟩
  rw [hg] at hc'
  rw [show x+2^k*(i+g) = x+2^k*i+2^j by rw [← hg]; ring] at hj
  exact ⟨_,⟨j,hv',hc',hj⟩,by simpa using hi⟩

theorem mobile (hp : Function.Injective p) (h : Against p)
    (hv : 1 ≤ V) (K : ℕ) : ¬Stalled p V K := by
  classical
  intro hs
  have he : ∃ n : ℕ, ∃ x : ℤ, Anchor p V K x ∧ p x = n := by
    let x := max (2*V) (fee K 2)
    have ht : 2*V ≤ x := le_max_left _ _
    have hc : fee K 2 ≤ x := le_max_right _ _
    have s := screened hp h hv hs x 0
    have w := s.ground (x := 0) (by simpa) (by decide : (0:ℤ) ≤ 2) le_rfl (by simpa)
    have hw := w.pos
    rcases (w.patch 0 le_rfl).either (a := 0) (by omega) (by decide : (0:ℤ) < 1)
      (by omega) with hh|hh
    · exact ⟨_,x,⟨0,ht,by simpa,by simpa using hh⟩,rfl⟩
    exact ⟨_,x+1,⟨0,by omega,by simp; omega,by simpa [add_assoc] using hh⟩,rfl⟩
  obtain ⟨x,ha,hx⟩ := Nat.find_spec he
  obtain ⟨y,hy,hu⟩ := descending hp h hv hs ha
  exact Nat.find_min he (hu.trans_eq hx) ⟨y,hy,rfl⟩

end Erdos195.Outward
