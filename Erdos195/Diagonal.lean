import Erdos195.Gauge
import Erdos195.RichCell

/-!
# A transversal bound robust to every remix

The diagonal (u,4u) avoids every zero slope among the six possible
vertices and the two signed differences of a forced pair. At any one
stage, even the hitting sets themselves may depend on the stage.
-/

namespace Erdos195.Thin

open Island Ray

/-- At stage i, hit each ordered four beginning with two stage-i
terms, using any of the four vertices or either signed difference. -/
def Hit (p : Plan) (f : ℕ ≃ ℤ) (G : ℕ → ℕ) (m i : ℕ) : Prop :=
  ∃ S : Fin m → Set ℤ, (∀ j, Gaps G (S j)) ∧ ∀ a b, Four f a b →
    p.stage a = i → p.stage b = i →
    ∃ j, ∃ z ∈ S j, z ∈ Points a b ∨ z = b-a ∨ z = a-b

namespace Diagonal

variable {p : Plan} {f : ℕ ≃ ℤ} {G : ℕ → ℕ} {m i k h : ℕ} {a b x y z : ℤ}

private def tag (x y : ℤ) (j : Fin 8) :=
  if j.val = 0 then x else if j.val = 1 then y else
  if j.val = 2 then 2*y-x else if j.val = 3 then 3*y-2*x else
  if j.val = 4 then 2*x-y else if j.val = 5 then 3*x-2*y else
  if j.val = 6 then y-x else x-y

private theorem covers
    (hz : (z ∈ Points x y ∨ z = y-x ∨ z = x-y) ∨
          (z ∈ Points y x ∨ z = x-y ∨ z = y-x)) :
    ∃ j, tag x y j = z := by
  simp only [Points,Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with ((rfl|rfl|rfl|rfl)|rfl|rfl) | ((rfl|rfl|rfl|rfl)|rfl|rfl)
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨6,rfl⟩
  · exact ⟨7,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨5,rfl⟩
  · exact ⟨7,rfl⟩
  · exact ⟨6,rfl⟩

private theorem far (w : Pair p i x y) (hy : 2^h+1 ≤ y) (j : Fin 8) :
    2^h ≤ (tag (orient i x) (orient i y) j).natAbs := by
  have := w.first
  have := w.second
  have ht : (↑((2:ℕ)^h):ℤ) = 2^h := by simp
  unfold tag orient rev
  split_ifs <;> omega

private def pick (i : ℕ) (A B d : ℤ) :=
  tag (orient i (A+d)) (orient i (B+4*d))

private theorem slope (i : ℕ) (A B : ℤ) {d e : ℤ} (hne : d ≠ e)
    (j : Fin 8) :
    pick i A B d j ≠ pick i A B e j ∧
    (pick i A B d j - pick i A B e j).natAbs ≤ 10*(d-e).natAbs := by
  unfold pick tag orient rev
  split_ifs <;> omega

/-- Each cell at depth k ≤ h must pay for its own dyadic resolution. -/
theorem bound (hg : Monotone G) (hr : Remix p f) (ht : Hit p f G m i)
    (hi : 32*m ≤ i) (s : Split k a b) (he : p.H i a = p.H i b)
    (hh : p.H i a = h) (hk : k ≤ h) :
    G (2^h) ≤ (160*m)*2^k := by
  obtain ⟨A,B,hrect⟩ := p.rectangle s he hh hk
  let d (u : Fin (8*m+1)) := (u.val:ℤ)*(2*2^k)
  obtain ⟨S,hS,H⟩ := ht
  have hit (u : Fin (8*m+1)) : ∃ t : Fin m × Fin 8,
      pick i A B (d u) t.2 ∈ S t.1 ∧ 2^h ≤ (pick i A B (d u) t.2).natAbs := by
    obtain ⟨w,hy,_⟩ := hrect u.val (4*u.val) (by omega) (by omega)
    rw [show (↑(4*u.val):ℤ)*(2*2^k) = 4*d u by unfold d; push_cast; ring] at w hy
    rcases w.forced hr with hw|hw
    · obtain ⟨j,z,hz,hz'⟩ := H _ _ hw w.now.1 w.now.2
      obtain ⟨r,rfl⟩ := covers (.inl hz')
      exact ⟨(j,r),hz,far w hy r⟩
    · obtain ⟨j,z,hz,hz'⟩ := H _ _ hw w.now.2 w.now.1
      obtain ⟨r,rfl⟩ := covers (.inr hz')
      exact ⟨(j,r),hz,far w hy r⟩
  choose t ht using hit
  obtain ⟨u,v,hn,hv⟩ := Fintype.exists_ne_map_eq_of_card_lt t (by
    simp only [Fintype.card_fin,Fintype.card_prod]
    omega)
  have hd : d u ≠ d v := by
    intro heq
    have hu := mul_right_cancel₀ (by positivity : (2:ℤ)*2^k ≠ 0) heq
    exact hn (Fin.ext (by exact_mod_cast hu))
  have hl (w : Fin (8*m+1)) : 0 ≤ d w ∧ d w ≤ (↑(8*m):ℤ)*(2*2^k) :=
    ⟨by unfold d; positivity,mul_le_mul_of_nonneg_right (by omega) (by positivity)⟩
  have hd' : (d u-d v).natAbs ≤ 8*m*(2*2^k) := by
    have h₁ := hl u
    have h₂ := hl v
    have heq : (↑(8*m*(2*2^k)):ℤ) = (↑(8*m):ℤ)*(2*2^k) := by push_cast; rfl
    omega
  have hp := ht u
  rw [hv] at hp
  have hs := slope i A B hd (t v).2
  exact (hg hp.2).trans ((hS _ _ hp.1 _ (ht v).1 hs.1).trans
    (hs.2.trans ((Nat.mul_le_mul_left 10 hd').trans (by ring_nf; exact le_rfl))))

end Diagonal

end Erdos195.Thin
