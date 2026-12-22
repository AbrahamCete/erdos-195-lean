import Erdos195.BranchChannels

/-! # A uniform transfer with an explicit dyadic price -/

namespace Erdos195.Branch.Grid
open Beacon

variable {M : Budget} {T j l a b H : ℤ} {k d n : ℕ} {v : Grid M k}

/-- A high pivot in one specified slot reflects the *whole* low fast
class. The testimony from the two rays need not start at the same rank. -/
theorem pay (h : Bank v n T 3) (lv : v.Live 2) (hf : fee M (k+2) ≤ T) (hj : Phase v.q j)
    (hl : Phase (v.down (1-j)).q l) (ha : Low v n T a) (hap : a%2 = j)
    (hb : 128*T ≤ v.u b) (hbp : b%4 = 1-j+2*l) : v.q (2*b-a) < v.q b := by
  have hf' := (fee_mono v.pos.le (show k+1 ≤ k+2 by omega)).trans hf
  have ht := h.trim (show 2 ≤ 3 by decide)
  have he := ht.light (lv.trim (by decide)) hf' hj
  have he' := (h.down (1-j)).light (lv.down _) hf hl
  have hc := (fee_mono v.pos.le (show k ≤ k+1 by omega)).trans hf'
  have := hj.bit
  have := hl.bit
  have := ha.2
  have := v.enough
  have hi := ht.from_slot (lv.trim (by decide)) hf' hj hl ha hap (by omega : 32*T ≤ v.u b) hbp
  refine reflect (lv.trim (by decide)) (by omega) he hap (by omega) hi (by rw [v.echo];omega) (by omega)
    (by rw [v.fourth,v.echo];omega) (.inr (he'.incoming hl.bit ?_ (by omega)))
  rw [v.sub,v.fourth]
  omega

/-- Spending one bit, reflect all low representatives into the fast
child of a single old pivot. -/
theorem double (h : Bank v n T (d+1)) (lv : v.Live 2) (hd : 2 ≤ d) (hf : fee M (k+2) ≤ T)
    (hj : Phase v.q j) (hl : Phase (v.down (1-j)).q l)
    (hb : High v n H b) (hH : 128*T ≤ H) (hbp : b%4 = 1-j+2*l) :
    Cover (High (v.down j) n (2*H-T)) d := by
  apply ((h.down j).low.shift (b-j)).mono
  intro x hx
  have ha := Low.down.mp hx
  have := hj.bit
  apply High.down.mpr
  rw [show 2*x+j=2*b-(2*(b-j-x)+j) by ring]
  refine ⟨(pay (h.trim (by omega)) lv hf hj hl ha (by omega) (hH.trans hb.2) hbp).trans hb.1,?_⟩
  rw [v.echo]
  have := ha.2
  have := hb.2
  omega

end Erdos195.Branch.Grid
