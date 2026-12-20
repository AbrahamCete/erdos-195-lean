import Erdos195.BitCertificate

/-! # The packet obstruction has no hidden size restriction -/

namespace Erdos195.Packets.BitPacket

variable {S : ℤ → Prop} {Q E : Preference}

/-- The odd factor in the dilation preserves both quotient parities.
The shift need not be a canonical low residue for the new split. -/
theorem Laws.project (h : Laws S Q E) {t : ℕ} {u r : ℤ} (hp : Proper t u r) :
    Laws (fun x => S (2^t*u*x+r))
      (fun k z => Q (t+k) (2^t*u*z+r)) (fun k z => E (t+k) (2^t*u*z+r)) := by
  obtain ⟨hu,hm,hr,hr'⟩ := hp
  have par (v : ℤ) : u*v%2 = v%2 := by rw [Int.mul_emod,hu,one_mul]; omega
  intro k z i j hd he a b ha hb
  have hh := h (t+k) (2^t*u*z+r) (u*i) (u*j) (by rwa [par,par]) (by rwa [par])
  have heq (x : ℤ) : 2^(t+k)*(u*x)+(2^t*u*z+r) = 2^t*u*(2^k*x+z)+r := by ring
  dsimp only at hh
  rw [heq,heq,par] at hh
  have hx := hh ha hb
  change (2*(2^t*u*b+r)-(2^t*u*a+r) < 0 → i%2 = E (t+k) (2^t*u*z+r) % 2) ∧
    (0 ≤ 3*(2^t*u*b+r)-2*(2^t*u*a+r) → i%2 = E (t+k) (2^t*u*z+r) % 2 →
      S (2*(2^t*u*b+r)-(2^t*u*a+r)) ∨ S (3*(2^t*u*b+r)-2*(2^t*u*a+r))) at hx
  rw [show 2*(2^t*u*b+r)-(2^t*u*a+r) = 2^t*u*(2*b-a)+r by ring,
      show 3*(2^t*u*b+r)-2*(2^t*u*a+r) = 2^t*u*(3*b-2*a)+r by ring] at hx
  constructor
  · intro hn
    have := mul_le_mul_of_nonneg_left (show 2*b-a ≤ -1 by omega)
      (show 0 ≤ 2^t*u by omega)
    rw [mul_neg_one] at this
    exact hx.1 (by omega)
  · intro hn
    exact hx.2 (add_nonneg (mul_nonneg (by omega) hn) hr)

theorem replicate (hf : Full S) (h : Laws S Q E) :
    ∃ t u r, Proper t u r ∧ Full (fun x => S (2^t*u*x+r)) := by
  by_contra! hthin
  exact impossible ⟨S,Q,E,hf,h,hthin⟩

theorem unbounded (hf : Full S) (h : Laws S Q E) (n : ℕ) :
    ∃ x : ℤ, S x ∧ (n:ℤ) < x := by
  induction n generalizing S Q E with
  | zero => exact ⟨9,hf _ (by decide) (by decide),by decide⟩
  | succ n ih =>
    obtain ⟨t,u,r,hp,hc⟩ := replicate hf h
    obtain ⟨x,hx,hx'⟩ := ih hc (h.project hp)
    obtain ⟨_,hm,hr,_⟩ := hp
    have := mul_le_mul_of_nonneg_right hm (show 0 ≤ x by omega)
    exact ⟨_,hx,by omega⟩

theorem at_most_nine {p : Data} {q : Preference} {n : ℕ} (h : Covers p n)
    (hp : Packet p) (hs : SortedBy p q) : n ≤ 9 := by
  by_contra! hn
  have hf : Full (· ∈ p.S) := fun x hx hx' => h x hx (by omega)
  obtain ⟨x,hx,hlarge⟩ := unbounded hf (laws_of_packet hp hs) p.cap
  exact hlarge.not_ge (p.bounded _ hx).2.1

end Erdos195.Packets.BitPacket
