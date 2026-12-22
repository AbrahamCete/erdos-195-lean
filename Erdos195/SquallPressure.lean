import Erdos195.SquallBill
import Erdos195.SquallFull

/-! # A single drop pays for all grids and all vertex-cover scales -/

namespace Erdos195.Squall
open Erdos195.Span Finset

def Pulse (p : Ranking) (X B : ℕ) :=
  ∃ T, mass p blank T (2*X) + 256/B < mass p blank T X

variable {p : Ranking} {X P L R n r k D a b i j T B d : ℕ} {E : Finset ℕ}

theorem Pulse.many (h : Pulse p X B) (hp : Function.Injective p) (h4 : Protected p X)
    (hd : 0 < d) (hb : 0 < B) (hf : Fits X d B) :
    1/(B:ℝ) < density (Hit p X d B) d := by
  obtain ⟨T,ht⟩ := h
  have hh := fall hp h4 hd hb hf T
  have h₀ : (0:ℝ)<1/B := by positivity
  rw [div_eq_mul_inv] at h₀
  simp only [div_eq_mul_inv,one_mul] at h₀ ht hh ⊢
  linarith

private theorem compared (f : ℕ → ℕ) (lo : 2*X ≤ a) (hi : a+2*X ≤ 8*X) :
    count f a (2*X) ≤ count f (2*X) (6*X) := by
  have ha := count.grow f (2*X) (show (a-2*X)+2*X ≤ 6*X by omega)
  rw [count.add,show 2*X+(a-2*X)=a by omega] at ha
  omega

private theorem step (p : Ranking) (T L : ℕ) (lo : 2*X ≤ a) (hi : a+2*X ≤ 8*X) :
    count (tick p blank T) a (2*X) ≤
      count (tick p blank T) (a+L) (2*X)+count (loss p L T) (2*X) (6*X) := by
  apply le_trans _ (Nat.add_le_add_left (compared (loss p L T) lo hi) _)
  unfold count
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [add_right_comm a L]
  unfold tick blank loss
  split_ifs <;> grind

private theorem push (p : Ranking) (T : ℕ) (hu : L*i ≤ 4*X) :
    count (tick p blank T) (2*X) (2*X) ≤
      count (tick p blank T) (2*X+L*i) (2*X)+i*count (loss p L T) (2*X) (6*X) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ] at hu ⊢
    have hh := step (X := X) (a := 2*X+L*i) p T L (by omega) (by omega)
    rw [←add_assoc, Nat.succ_mul i]
    specialize ih (by omega)
    omega

theorem pressure (p : Ranking) (T : ℕ) (hx : 0 < X) (he : X=L*P) :
    mass p blank T X ≤ mass p blank T (2*X) +
      (6*(P:ℝ)*count (loss p L T) (2*X) (6*X))/(4*X) := by
  have h₁ := push (X := X) (L := L) (i := 2*P) p T (by rw [he];nlinarith)
  have h₂ := push (X := X) (L := L) (i := 4*P) p T (by rw [he,mul_left_comm])
  rw [show 2*X+L*(2*P)=4*X by rw [he];ring, mul_assoc 2 P] at h₁
  rw [show 2*X+L*(4*P)=6*X by rw [he];ring, mul_assoc 4 P] at h₂
  let f := tick p blank T
  have hc := count.add f (4*X) (2*X) (2*X)
  rw [show 2*X+2*X=4*X by omega,show 4*X+2*X=6*X by omega] at hc
  have hg : 2*count f (2*X) (2*X) ≤ count f (4*X) (4*X)+6*P*count (loss p L T) (2*X) (6*X) := by
    rw [mul_assoc 6 P]
    unfold f at *
    omega
  have hv : 2*(count f (2*X) (2*X):ℝ) ≤
      count f (4*X) (4*X)+6*(P:ℝ)*count (loss p L T) (2*X) (6*X) := by
    exact_mod_cast hg
  unfold mass
  rw [show 2*(2*X)=4*X by omega,Nat.cast_mul (α := ℝ) 2,Nat.cast_ofNat,show 2*(2*(X:ℝ))=4*X by ring,←add_div]
  field_simp
  unfold f at hv
  linarith

/-- A drop of size 256/B forces more than P·D/r vertex-disjointness
budget (in the form of a lower bound on every hitting set). -/
theorem Suite.force (q : Suite X P L R n r k D) (hp : Function.Injective p)
    (h4 : Protected p X) (h : Pulse p X B) (hb : 0 < B)
    (hR : 8*(B*P)*D*w^k ≤ R) (v : Cover p X (1048576*R) D E) :
    P*D < r*E.card := by
  by_contra! hbad
  have hx := q.length.trans_le q.small
  obtain ⟨T,ht⟩ := h
  have hh := pressure p T hx q.scale
  have hs : 256/(B:ℝ) < 6*P*count (loss p L T) (2*X) (6*X)/(4*X) := by linarith
  have hl : 256*(4*X) < 6*P*count (loss p L T) (2*X) (6*X)*B := by
    exact_mod_cast (div_lt_div_iff₀ (by positivity) (by positivity)).mp hs
  have hu : count (loss p L T) (2*X) (6*X) ≤ n*(65*w^k)*(10*(P*D)) := by
    apply (q.bill v hp h4 T).trans
    rw [mul_left_comm r 4,mul_assoc 6 P]
    exact Nat.mul_le_mul_left _ (by omega)
  apply (not_lt_of_ge _ hl)
  calc
    _ ≤ 6*P*(n*(65*w^k)*(10*(P*D)))*B := by gcongr
    _ = 3900*(n*P)*(B*P*D*w^k) := by ring
    _ ≤ 256*(4*(n*R*P)) := by
      have hh := Nat.mul_le_mul_left (n*P) hR
      linarith only [hh,Nat.zero_le (n*R*P)]
    _ = _ := by rw [←q.steps,←q.scale]

end Erdos195.Squall
