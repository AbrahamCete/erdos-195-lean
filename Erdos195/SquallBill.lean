import Erdos195.SquallBark
import Erdos195.SquallTail

/-! # A four-window multiplicity bound for arbitrary vertex covers -/

namespace Erdos195.Squall
open Erdos195.Span Finset

/-- An arithmetic progression is paid for if at least one of its
three sites was deleted, independently of the order of the deletions. -/
def Paid (E : Finset ℕ) (x t : ℕ) :=
  x ∈ E ∨ x+t ∈ E ∨ x+2*t ∈ E

def Cover (p : Ranking) (X H D : ℕ) (E : Finset ℕ) :=
  ∀ x t : ℕ, 3*X ≤ 2*x → x+2*t ≤ 10*X → 0 < t → t ≤ H → D ∣ t → Up p x t → Paid E x t

def beside (E : Finset ℕ) (a L : ℕ) :=
  E.filter fun e => a < e+L ∧ e < a+3*L

structure Suite (X P L R n r k D : ℕ) : Prop where
  scale : X=L*P
  zoom : 0 < P
  length : 0 < L
  mesh : 0 < D
  width : R=D*2^r
  steps : L=n*R
  room : 2097152*R ≤ L
  rate : n ≤ u^k

variable {p : Ranking} {X P L R n r k D a b i j T : ℕ} {E : Finset ℕ}

theorem incidence (E : Finset ℕ) (a N : ℕ) :
    ∑ i ∈ range N, #(beside E (a+L*i) L) ≤ 4*E.card := by
  let f (i e : ℕ) := a+L*i < e+L ∧ e < a+L*i+3*L
  have one (e : ℕ) : #{i ∈ range N | f i e} ≤ 4 := by
    let s := (range N).filter fun i => f i e
    by_cases h : s.Nonempty
    · have h₀ := (mem_filter.mp (min'_mem s h)).2
      have hh : s ⊆ Ico (s.min' h) (s.min' h+4) := by
        intro i hi
        have h₁ := (mem_filter.mp hi).2
        refine mem_Ico.mpr ⟨min'_le _ _ hi,?_⟩
        by_contra! hbad
        have hu := Nat.mul_le_mul_left L hbad
        rw [mul_add,mul_comm L 4] at hu
        unfold f at h₀ h₁
        omega
      exact (card_le_card hh).trans (by rw [Nat.card_Ico];omega)
    change s.card ≤ 4
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    omega
  calc
    _ = ∑ i ∈ range N, ∑ e ∈ E, if f i e then (1:ℕ) else 0 := by
      exact sum_congr rfl fun i _ => by rw [sum_boole,Nat.cast_id];rfl
    _ = ∑ e ∈ E, ∑ i ∈ range N, if f i e then (1:ℕ) else 0 := sum_comm
    _ ≤ ∑ _ ∈ E, 4 := by
      refine sum_le_sum fun e _ => ?_
      rw [sum_boole,Nat.cast_id]
      exact one e
    _ = _ := by simp [mul_comm]

namespace Suite

variable (q : Suite X P L R n r k D) (v : Cover p X (1048576*R) D E)
include q

theorem small : L ≤ X := by rw [q.scale];exact Nat.le_mul_of_pos_right _ q.zoom

theorem room' : 1048576*R ≤ X := by have := q.room;have := q.small;omega

include v

private theorem listens (lo : 2*X ≤ a) (hi : a+L ≤ 8*X) (hb : a ≤ b) (hu : b+R ≤ a+L) :
    Listens p b R L D (beside E a L) := by
  intro c d h₀ h₁ _ dv
  rintro ⟨x,t,hx,hz,ht,hb',hs,hd',hw⟩
  have hl := q.room
  have hs' := q.small
  have he : x+2*t < a+3*L := by
    have hh := q.width
    have := q.mesh
    have hp : 0 < R := by rw [hh];positivity
    omega
  have hh := v x t (by omega) (by omega) ht hb' (dv.trans hd') hw
  obtain ⟨z,hz'⟩ := hd'
  rcases hh with f|f|f
  · exact ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨f,by omega⟩,hs⟩⟩
  · exact ⟨x+t,mem_filter.mpr ⟨mem_filter.mpr ⟨f,by omega⟩,by
      rw [hz',Nat.add_mul_mod_self_left,hs]⟩⟩
  exact ⟨x+2*t,mem_filter.mpr ⟨mem_filter.mpr ⟨f,by omega⟩,by
    rw [hz',mul_left_comm 2,Nat.add_mul_mod_self_left,hs]⟩⟩

theorem slab (hp : Function.Injective p) (h4 : Protected p X)
    (lo : 2*X ≤ a) (hi : a+L ≤ 8*X) (T : ℕ) :
    count (loss p L T) a L ≤ n*(65*w^k)*(D+r*#(beside E a L)) := by
  have hh : L=R*n := q.steps.trans (mul_comm ..)
  conv => lhs;rw [show count (loss p L T) a L = count (loss p L T) a (R*n) from
    congrArg (count (loss p L T) a) hh,count.mult]
  rw [mul_assoc n]
  apply le_trans _ (show (range n).card*(65*w^k*(D+r*#(beside E a L))) ≤ _ by rw [card_range])
  rw [←smul_eq_mul]
  apply sum_le_card_nsmul
  intro i hi'
  have hu := Nat.mul_le_mul_left R (show i+1 ≤ n from mem_range.mp hi')
  rw [Nat.mul_succ,←hh] at hu
  exact losses hp h4 (by omega) q.room' q.mesh q.width q.steps q.rate
    (q.listens v lo hi (by omega) (by omega)) T

theorem bill (hp : Function.Injective p) (h4 : Protected p X) (T : ℕ) :
    count (loss p L T) (2*X) (6*X) ≤ n*(65*w^k)*(6*P*D+r*(4*E.card)) := by
  have hh : 6*X=L*(6*P) := by rw [q.scale];ring
  rw [hh,count.mult]
  have hw (i : ℕ) (hi : i ∈ range (6*P)) :
      count (loss p L T) (2*X+L*i) L ≤ n*(65*w^k)*(D+r*#(beside E (2*X+L*i) L)) := by
    have hu := Nat.mul_le_mul_left L (show i+1 ≤ 6*P from mem_range.mp hi)
    rw [Nat.mul_succ,←hh] at hu
    exact q.slab v hp h4 (by omega) (by omega) T
  refine (sum_le_sum hw).trans ?_
  rw [←Finset.mul_sum,sum_add_distrib,sum_const,card_range,smul_eq_mul,
    ←Finset.mul_sum]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (incidence E _ _)) _)

end Suite

end Erdos195.Squall
