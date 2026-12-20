import Erdos195.InwardMirror

/-! # Representatives in a finite prefix at a given resolution -/

namespace Erdos195.Inward.View

variable {K : ℕ}

def Net (v : View K) (n : ℕ) (Q : ℤ → Prop) (k : ℕ) :=
  ∀ r : ℤ, ∃ a : ℤ, v.p a < n ∧ Q (v.u a) ∧ ∃ i : ℤ, a = r+2^k*i

def Floor (v : View K) (n : ℕ) (T : ℤ) := ∀ a, v.p a < n → -T ≤ v.u a

abbrev Low (v : View K) (n : ℕ) (T : ℤ) := v.Net n (fun x => v.V ≤ x ∧ x ≤ T)
abbrev High (v : View K) (n : ℕ) (H : ℤ) := v.Net n (fun x => H ≤ x)

variable {v : View K} {n k m : ℕ} {T j : ℤ} {Q : ℤ → Prop}

theorem Floor.weaken (h : v.Floor n T) {U : ℤ} (he : T ≤ U) : v.Floor n U :=
  fun _ hx => le_trans (neg_le_neg he) (h _ hx)

theorem Floor.down (h : v.Floor n T) (j : ℤ) : (v.down j).Floor n T :=
  fun _ hx => h _ hx

theorem Net.weaken (h : v.Net n Q k) (hm : m ≤ k) :
    v.Net n Q m := by
  intro r
  obtain ⟨a,ha,hq,i,hi⟩ := h r
  refine ⟨a,ha,hq,2^(k-m)*i,?_⟩
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hm]
  exact hi

theorem Net.down (h : v.Net n Q (k+1)) (j : ℤ) : (v.down j).Net n Q k := by
  intro r
  obtain ⟨a,ha,hq,i,hi⟩ := h (2*r+j)
  rw [show a = 2*(r+2^k*i)+j by rw [hi,pow_succ]; ring] at ha hq
  exact ⟨r+2^k*i,ha,hq,i,rfl⟩

theorem Net.time (h : v.Net n Q k) (he : n ≤ m) : v.Net m Q k := by
  intro r
  obtain ⟨a,ha,hq,hi⟩ := h r
  exact ⟨a,ha.trans_le he,hq,hi⟩

theorem Net.pick (h : v.Net n Q k) (hk : 1 ≤ k) (hj : 0 ≤ j ∧ j < 2) :
    ∃ a : ℤ, v.p a < n ∧ Q (v.u a) ∧ a%2 = j := by
  obtain ⟨a,ha,hq,i,hi⟩ := h.weaken hk j
  exact ⟨a,ha,hq,by norm_num at hi; omega⟩

theorem Low.scale (h : v.Low n T k) (hk : 1 ≤ k) : v.V ≤ T ∧ v.d ≤ T := by
  obtain ⟨a,_,ha,he⟩ := Net.pick h hk (show 0 ≤ (0:ℤ) ∧ (0:ℤ)<2 by decide)
  obtain ⟨b,_,hb,hf⟩ := Net.pick h hk (show 0 ≤ (1:ℤ) ∧ (1:ℤ)<2 by decide)
  have hc (x y : ℤ) (hx : v.V ≤ v.u x) (hy : v.u y ≤ T) (hxy : x < y) : v.d ≤ T := by
    have hw := (v.mono.monotone (show x+1 ≤ y by omega)).trans hy
    rw [v.add,mul_one] at hw
    have := v.pos
    omega
  exact ⟨ha.1.trans ha.2,(show a < b ∨ b < a by omega).elim (hc a b ha.1 hb.2)
    (hc b a hb.1 ha.2)⟩

theorem Low.child (h : v.Low n T (k+1)) (j : ℤ) : (v.down j).Low n T k :=
  Net.down h j

end Erdos195.Inward.View
