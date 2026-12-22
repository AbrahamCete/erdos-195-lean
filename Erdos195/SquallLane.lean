import Erdos195.SquallRate
import Erdos195.SquallBoard

/-! # Each quiet residue supplies its own time-reversed board -/

namespace Erdos195.Squall
open Erdos195.Span

def Up (p : Ranking) (x t : ℕ) :=
  p x < p (↑(x+t)) ∧ p (↑(x+t)) < p (↑(x+2*t))

def Hit (p : Ranking) (X d B a : ℕ) :=
  ∃ x t : ℕ, X ≤ x ∧ 0 < t ∧ x+2*t ≤ 10*X ∧ x%d = a%d ∧ d ∣ t ∧
    Fast X d B t ∧ Up p x t

def signed (p : Ranking) (a d : ℕ) : Clock :=
  fun i => -(p (a+d*i):ℤ)

variable {p : Ranking} {X d B a c n : ℕ}

theorem Hit.modulo (h : Hit p X d B a) (e : a%d=c%d) :
    Hit p X d B c := by
  obtain ⟨x,t,hx,ht,hu,hr,hf⟩ := h
  exact ⟨x,t,hx,ht,hu,hr.trans e,hf⟩

/-- A raw outward witness on the padded span of a shifted row. -/
def Echo (p : Ranking) (a d R L : ℕ) :=
  ∃ x t : ℕ, a ≤ x+1048576*R ∧ x+2*t ≤ a+L+1048577*R ∧ 0 < t ∧
    t ≤ 1048576*R ∧ x%d = a%d ∧ d ∣ t ∧ Up p x t

theorem quiet (hp : Function.Injective p) (h4 : Protected p X)
    {m : ℕ} (width : Dy m) (mesh : 0 < d) (lo : 2*X ≤ a)
    (room' : 1048576*(d*m) ≤ X) (no : ¬Echo p a d (d*m) (n*(d*m))) :
    Board (signed p a d) m n := by
  apply Strip.board
  have hd : (0:ℤ) < d := by exact_mod_cast mesh
  have room : (d:ℤ)*(pad*m) ≤ X := by
    rw [show (d:ℤ)*(pad*m)=1048576*(d*(m:ℤ)) by unfold pad;ring]
    exact_mod_cast room'
  have low (i : ℤ) (h : -pad*m ≤ i) : (X:ℤ) ≤ a+d*i := by
    have gg := mul_le_mul_of_nonneg_left h hd.le
    rw [neg_mul,mul_neg] at gg
    omega
  refine ⟨width,by omega,?_,?_,?_⟩
  · intro i j eq
    unfold signed at eq
    exact mul_left_cancel₀ hd.ne' (add_left_cancel (hp (Int.ofNat_inj.mp (neg_inj.mp eq))))
  · intro i j k l hi hj hk hl _ _ _ _ ij kl e f g
    have hs := h4 _ _ (low _ hl) (low _ hk)
    rw [show 2*((a:ℤ)+d*k)-(a+d*l)=a+d*j by rw [show j=2*k-l by omega];ring,
      show 3*((a:ℤ)+d*k)-2*(a+d*l)=a+d*i by rw [show i=3*k-2*l by omega];ring] at hs
    unfold signed at e f g
    exact hs (low _ hj) (low _ hi) (by omega) (by omega) (by omega)
  · intro i h hi hu ht hv f g
    have hs := low i hi
    have hh := mul_le_mul_of_nonneg_left hu hd.le
    have hz : (0:ℤ) ≤ a+d*i := by omega
    let x := ((a:ℤ)+d*i).toNat
    let t := d*h.toNat
    have ex : (x:ℤ)=a+d*i := Int.toNat_of_nonneg hz
    have et : (t:ℤ)=d*h := by unfold t;rw [Nat.cast_mul,Int.toNat_of_nonneg ht.le]
    have ey : (↑(x+t):ℤ)=a+d*(i+h) := by rw [Nat.cast_add,ex,et];ring
    have ez : (↑(x+2*t):ℤ)=a+d*(i+2*h) := by push_cast;rw [ex,et];ring
    apply no
    refine ⟨x,t,?_,?_,Nat.mul_pos mesh (by omega),?_,?_,dvd_mul_right _ _,?_⟩
    · have h₀ := mul_le_mul_of_nonneg_left hi hd.le
      rw [neg_mul,mul_neg,show (d:ℤ)*(pad*m)=1048576*(d*(m:ℤ)) by unfold pad;ring] at h₀
      omega
    · have e : (d:ℤ)*(((n:ℤ)+1)*m+pad*m) =
          ↑(n*(d*m)+1048577*(d*m)) := by unfold pad;push_cast;ring
      rw [e] at hh
      omega
    · have hh := mul_le_mul_of_nonneg_left hv hd.le
      rw [show (d:ℤ)*(pad*m)=1048576*(d*(m:ℤ)) by unfold pad;ring,←et] at hh
      exact_mod_cast hh
    · have eq : (x:ℤ)%d=(a:ℤ)%d := by rw [ex,Int.add_mul_emod_self_left]
      exact_mod_cast eq
    · unfold Up
      rw [ex,ey,ez]
      unfold signed at f g
      omega

/-- All short outward tests lie inside the original octave; the shift
can skip arbitrarily many complete rows up to the physical budget. -/
theorem Deal.board (w : Deal X d B) (hp : Function.Injective p) (h4 : Protected p X)
    (lo : 2*X ≤ a) (hi : a+(n+1)*(d*w.m) ≤ 9*X)
    (no : ¬Hit p X d B a) :
    Board (signed p a d) w.m n := by
  have hr := (Nat.le_mul_of_pos_right _ w.pos).trans w.room
  apply quiet hp h4 w.width w.mesh lo hr
  rintro ⟨x,t,hx,hu,ht,hb,he,hg,hw⟩
  rw [Nat.succ_mul] at hi
  exact no ⟨x,t,by omega,ht,by omega,he,hg,w.step.mono hb,hw⟩

end Erdos195.Squall
