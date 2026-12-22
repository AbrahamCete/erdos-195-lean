import Erdos195.YardGang

/-! # A full doubling grid makes an impossibly long descending 3/2 chain -/

namespace Erdos195.Yard
open Erdos195.Helm Erdos195.Spar Erdos195.RayMerge

open Erdos195.Mast
variable {A : Ray} {M R T : ℕ}

theorem chain (m t : ℕ) (g : ∀ i : ℕ, 0 < i → i ≤ 2^m*3^m →
    clock A (3*(i*t)) < clock A (2*(i*t))) (mp : 0 < m) :
    clock A (2*(3^m*t)) < clock A (2*(2^m*t)) := by
  have q (i) (h : i < m) : clock A (2*(rung 2 m (i+1)*t)) <
      clock A (2*(rung 2 m i*t)) := by
    rw [←mul_assoc,rung.up h,mul_assoc]
    exact g _ (rung.pos (by decide) m i) (rung.cap (by decide) h.le)
  have last (i : ℕ) (u : i ≤ m) :
      clock A (2*(rung 2 m i*t)) ≤ clock A (2*(rung 2 m 0*t)) := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (q i u).le.trans (ih (by omega))
  have v := (q (m-1) (by omega)).trans_le (last _ (by omega))
  rw [Nat.sub_add_cancel mp] at v
  simpa [rung] using v

theorem crash (f : Drift M (Lift A)) (p : 0 < M) (a : Function.Injective A)
    (b : Far R T (clock A)) (l : T ≤ M)
    (fall : ∀ {t : ℕ}, M ≤ t → Lift A t → clock A (3*t) < clock A (2*t)) : False := by
  obtain ⟨m,mp,q⟩ := Keel.stretch (show 2<3 by decide) (by decide) R
  obtain ⟨s,h,v⟩ := ignite a p
  obtain ⟨t,z,g⟩ := f.grid h v (2^m*3^m)
  have ht := h.trans z
  have high := chain (A := A) m t
    (fun i ip ie => fall (ht.trans (Nat.le_mul_of_pos_left _ ip)) (g i ip ie)) mp
  have small : T ≤ 2*(2^m*t) := by
    have := Nat.le_mul_of_pos_left t (show 0<2^m by positivity);omega
  apply high.not_ge
  apply le_of_lt
  apply b small
  rw [show R*(2*(2^m*t))=2*(R*2^m*t) by ring]
  gcongr

end Erdos195.Yard
