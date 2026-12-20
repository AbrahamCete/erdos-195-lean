import Erdos195.Palette
import Erdos195.EscapeNat

/-!
# The first visit beyond a spatial threshold, per congruence class

An anchor interval of length `2m(w+1)` suffices for both sorts of packet.
We make no growth assumption on the timestamps.
-/

namespace Erdos195.Palette

abbrev stamp (p : ℕ → ℕ) (x : ℤ) := p x.toNat

structure Station (p : ℕ → ℕ) (m B : ℤ) where
  hub : ℤ → ℤ
  large (r) : B ≤ hub r
  congr (r) : m ∣ hub r-r
  first (r x) : B ≤ x → m ∣ x-r → stamp p (hub r) ≤ stamp p x

variable {p : ℕ → ℕ} {a b c d m B L : ℤ}

theorem station (p : ℕ → ℕ) (hm : 0 < m) (B : ℤ) :
    Nonempty (Station p m B) := by
  have he (r : ℤ) : ∃ x, B ≤ x ∧ m ∣ x-r := by
    refine ⟨B+(r-B)%m,by have := Int.emod_nonneg (r-B) hm.ne'; omega,?_⟩
    rw [show B+(r-B)%m-r = (r-B)%m-(r-B) by omega]
    exact Int.dvd_emod_sub_self
  choose x h₁ h₂ using fun r => least (he r) (stamp p)
  exact ⟨⟨x,fun r => (h₁ r).1,fun r => (h₁ r).2,
    fun r y hy hd => h₂ r y ⟨hy,hd⟩⟩⟩

abbrev Station.rank (s : Station p m B) (u : ℤ) := stamp p (s.hub u)

theorem Station.earlier (s : Station p m B) (hi : Function.Injective p)
    (hb : 0 ≤ B) {u v x : ℤ} (he : s.rank u ≤ s.rank v)
    (hx : s.hub u < x) (hc : m ∣ x-v) : s.rank u < stamp p x := by
  have ht := s.large u
  apply lt_of_le_of_ne (he.trans (s.first v x (by omega) hc))
  intro h
  have := hi h
  omega

theorem precede (hi : Function.Injective p) (L : ℤ) :
    ∃ B : ℤ, 2*L < B ∧ ∀ a b : ℤ, 0 ≤ a → a ≤ L → B ≤ 2*b → stamp p a < stamp p b := by
  let T := (Finset.range (L.toNat+1)).sup p
  let U := (Finset.range (T+1)).sup (Function.invFun p)
  refine ⟨2*(L.toNat:ℤ)+2*U+1,by omega,?_⟩
  intro a b ha hw hb
  by_contra! he
  have ht : p a.toNat ≤ T := Finset.le_sup (f := p) (Finset.mem_range.mpr (by omega))
  have hu : Function.invFun p (p b.toNat) ≤ U :=
    Finset.le_sup (f := Function.invFun p)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (he.trans ht)))
  rw [Function.leftInverse_invFun hi _] at hu
  omega

theorem impossible (h : Escape.Forward p) (ha : 0 ≤ a) (hb : a < b)
    (hc : c = 2*b-a) (hd : d = 2*c-b)
    (hab : stamp p a < stamp p b) (hbc : stamp p b < stamp p c)
    (hcd : stamp p c < stamp p d) : False := by
  apply h a.toNat (b-a).toNat (by omega)
  · rwa [show a.toNat+(b-a).toNat = b.toNat by omega]
  · rwa [show a.toNat+(b-a).toNat = b.toNat by omega,
      show a.toNat+2*(b-a).toNat = c.toNat by omega]
  · rwa [show a.toNat+2*(b-a).toNat = c.toNat by omega,
      show a.toNat+3*(b-a).toNat = d.toNat by omega]

/-- At fixed third term `c`, an entire block of faster second terms
loses its nominal priority. The anchors have stride `2m`. -/
def Half (f : ℤ → ℕ) (p : ℕ → ℕ) (m : ℤ) (w : ℕ) : Prop :=
  ∃ c a : ℤ, 0 ≤ a ∧ a < 2*m ∧ ∀ i : ℕ, i ≤ w →
    ∃ b : ℤ, (w:ℤ) ≤ b ∧ a+2*m*i < b ∧ a+2*m*i+c = 2*b ∧
      f b < f c ∧ stamp p c < stamp p b

/-- At fixed second term `b`, the faster third terms lose to their
successors simultaneously. The anchors have stride `m`. -/
def Third (f : ℤ → ℕ) (p : ℕ → ℕ) (m : ℤ) (w : ℕ) : Prop :=
  ∃ b a : ℤ, 0 ≤ a ∧ a < m ∧ (w:ℤ) ≤ b ∧ ∀ i : ℕ, i ≤ w →
    ∃ c d : ℤ, a+m*i < b ∧ c = 2*b-(a+m*i) ∧ d = 2*c-b ∧
      f c < f d ∧ stamp p d < stamp p c

end Erdos195.Palette
