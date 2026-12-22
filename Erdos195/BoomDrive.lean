import Erdos195.BoomFork

/-! # A common engine for the two directions of propagation -/

namespace Erdos195.Boom
open Erdos195.Keel Erdos195.Mast

/-- A rising edge doubles its distance to a fixed anchor. -/
def Rises (r : ℕ → ℕ → Prop) (t : ℕ) := r t (2*t)

/-- Each successful transfer can follow two multiplicative paths with
ratio 3/2. Only this interface, not the sign of the angular error,
is needed to obtain a contradiction. -/
structure Drive (L E M H : ℕ) (r : ℕ → ℕ → Prop) : Prop where
  start : 0 < L
  rate : 0 < E
  chart : Track r
  far : ∀ {x y}, L ≤ x → M*x ≤ y → y ≤ H → r x y
  fall : ∀ {t}, L ≤ t → 3*t ≤ H → Rises r t → r (3*t) (2*t)
  fork : ∀ {t}, 0 < t → L ∣ t → Rises r t → 3*(t*(3*E)) ≤ H →
    Rises r (t*(2*E)) ∧ Rises r (t*(3*E))

variable {M H N : ℕ} {r : ℕ → ℕ → Prop}

theorem Fence.drive (f : Fence M (1+H) r) (budget : 16*M ≤ N) :
    Drive (3*N) (3^(N-1)) (2*M) H (fun x y => r (1+x) (1+y)) := by
  have p := f.pos
  refine ⟨by omega,by positivity,?_,?_,?_,?_⟩
  · have g := f.chart
    exact ⟨fun x y => g.trans x y,fun x y => g.asymm x y,fun ne => g.total (by omega)⟩
  · intro x y le a b
    have := Nat.le_mul_of_pos_right M (show 0<x by omega)
    rw [mul_assoc] at a
    exact f.far (by omega) (by rw [mul_add,mul_one];omega) (by omega)
  · intro t h e q
    exact f.fall (by omega) (by omega) q
  intro t h d q c
  rw [show 3*3^(N-1)=3^N by rw [←pow_succ',Nat.sub_add_cancel (by omega)]] at c
  exact f.fork budget h d q (by omega)

end Erdos195.Boom
