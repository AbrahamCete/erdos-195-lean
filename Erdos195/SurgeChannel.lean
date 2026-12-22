import Erdos195.SurgeCompass
import Erdos195.EscapeMass

/-! # The binary path selected by every linear time budget -/

namespace Erdos195.Surge
open Beacon Chord

variable {p : Ranking} {j : ℤ}

def Steep (p : Ranking) (j : ℤ) :=
  ∀ D : ℕ, ∃ B : ℤ, ∀ x ≥ B, (p x:ℤ) ≤ D*x → x%2 = j

/-- A slow point at height x has an entire residue beating it out to
any fixed multiple of x. Count *distinct* earlier times in that residue. -/
theorem Sweep.steep (h : Sweep p j) (hp : Function.Injective p) : Steep p j := by
  obtain ⟨r,hr,hr',_,hs⟩ := h
  intro D
  obtain ⟨B,hb,ht⟩ := hs (4*D+8) (by omega)
  refine ⟨B,fun x hx he => ?_⟩
  by_contra hn
  let f (i : Fin (p x+1)) : ℤ := 4*(x+i)+r
  have hf (i : Fin (p x+1)) : p (f i) < p x := by
    have hu : (i:ℤ) ≤ p x := by omega
    have le : x ≤ f i := by unfold f; omega
    apply ht _ _ (hx.trans le) hx _ (by unfold f; omega) hn
    rw [min_eq_right le,abs_of_nonpos (by omega : x-f i ≤ 0)]
    unfold f
    linarith
  let g (i : Fin (p x+1)) : Fin (p x) := ⟨p (f i),hf i⟩
  have hi : Function.Injective g := by
    intro a b eq
    have e : f a = f b := hp (congrArg Fin.val eq)
    unfold f at e
    ext
    omega
  have := Fintype.card_le_of_injective g hi
  simp at this

/-- The selected residue is read recursively from the observable phases,
rather than chosen by finding an unbounded sequence of linear contacts. -/
def path (bit : ℕ → ℤ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => path bit k + 2^k * bit k (path bit k)

theorem path_bounds {bit : ℕ → ℤ → ℤ}
    (h : ∀ k r, 0 ≤ bit k r ∧ bit k r < 2) (k : ℕ) :
    0 ≤ path bit k ∧ path bit k < 2^k ∧ path bit (k+1)%2^k = path bit k := by
  have range (m : ℕ) : 0 ≤ path bit m ∧ path bit m < 2^m := by
    induction m with
    | zero => simp [path]
    | succ m ih =>
      have := h m (path bit m)
      rw [path,pow_succ]
      rcases (show bit m (path bit m) = 0 ∨ bit m (path bit m) = 1 by omega) with he|he <;>
        rw [he] <;> omega
  obtain ⟨hl,hu⟩ := range k
  exact ⟨hl,hu,by rw [path,Int.add_mul_emod_self_left,Int.emod_eq_of_lt hl hu]⟩

theorem path_channel {bit : ℕ → ℤ → ℤ} (h : ∀ k r, Phase (zoom p k r) (bit k r))
    (g : ∀ k r, Steep (zoom p k r) (bit k r)) (k : ℕ) :
    Escape.Channel p (2^k) (path bit k) := by
  induction k with
  | zero => exact fun _ => ⟨0,fun _ _ _ => by simp⟩
  | succ k ih =>
    intro D
    let r := path bit k
    let m : ℤ := 2^k
    have hm : 0 < m := by unfold m; positivity
    obtain ⟨hr,hr',_⟩ := path_bounds (fun i a => (h i a).bit) k
    obtain ⟨A,ha⟩ := ih D
    obtain ⟨B,hb⟩ := g k r (D*(2*2^k))
    refine ⟨max A (m * max 1 B + r),fun x hx hc => ?_⟩
    obtain ⟨q,hq⟩ := ha x (by omega) hc
    change x-r=m*q at hq
    have he : x = m*q+r := by omega
    have hq' : max 1 B ≤ q := le_of_mul_le_mul_left (by omega : m*max 1 B ≤ m*q) hm
    have hg : x ≤ 2*m*q := by
      have hh := le_mul_of_one_le_right hm.le (by omega : 1 ≤ q)
      change r < m at hr'
      linarith
    have ho : (zoom p k r q : ℤ) ≤ (↑(D*(2*2^k)):ℤ)*q := by
      change (p (m*q+r):ℤ) ≤ _
      rw [← he]
      push_cast
      change _ ≤ (D:ℤ)*(2*m)*q
      rw [mul_assoc]
      exact hc.trans (mul_le_mul_of_nonneg_left hg (by positivity))
    have hj := hb q (by omega) ho
    have hd : (2:ℤ) ∣ q-bit k r := by omega
    rw [path,pow_succ]
    change m*2 ∣ x-(r+m*bit k r)
    rw [he,show m*q+r-(r+m*bit k r)=m*(q-bit k r) by ring]
    exact mul_dvd_mul_left _ hd

theorem funnel (hp : Function.Injective p) (h : AtNodes Cadence p) :
    Escape.Funnel p := by
  choose bit hbit using fun k r => (h k r).phase
  have hs (k : ℕ) (r : ℤ) :=
    (sweep (zoom_inj hp k r) (restrict h k r) (hbit k r)).steep (zoom_inj hp k r)
  refine ⟨path bit,fun k => ?_⟩
  obtain ⟨hl,hu,he⟩ := path_bounds (fun i a => (hbit i a).bit) k
  exact ⟨hl,hu,he,path_channel hbit hs k⟩

end Erdos195.Surge
