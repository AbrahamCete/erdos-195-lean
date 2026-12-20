import Erdos195.StackGrid

/-!
# An arbitrary finite exception at each node cannot make the two bits coincide
-/

namespace Erdos195.Stack

open Beacon

def Late (p : Ranking) (N : ℕ) (i j : ℤ) := ∀ a b, N ≤ p a → Arm p a b →
  (a < b → b%2=i) ∧ (b < a → b%2=j)

def LateBits (p : Ranking) := ∃ i j : ℤ, ∃ N : ℕ, (0 ≤ i ∧ i < 2) ∧
  (0 ≤ j ∧ j < 2) ∧ Late p N i j

variable {p : Ranking} {i j x : ℤ} {n N : ℕ}

theorem LateBits.rev (h : LateBits p) : LateBits (Beacon.rev p) := by
  obtain ⟨i,j,L,hi,hj,t⟩ := h
  refine ⟨j,i,L,hj,hi,?_⟩
  rintro a b he ⟨ha,hb,hc⟩
  have g : Arm p (-a) (-b) := by
    refine ⟨by omega,hb,?_⟩
    rw [show 2*(-b)- -a = -(2*b-a) by omega]
    exact hc
  have := t (-a) (-b) he g
  constructor <;> intro <;> omega

theorem rev_nodes (h : AtNodes LateBits p) : AtNodes LateBits (rev p) := by
  intro k r
  rw [show zoom (rev p) k r=rev (zoom p k (-r)) by
    funext a; unfold zoom rev; congr 1; ring]
  exact (h k (-r)).rev

theorem positive_peak (hp : Function.Injective p) (h : LateBits p) :
    ∃ (i : ℤ) (M : ℕ), ∀ n, M ≤ n → ∀ x, Peak p n x → x%2=i := by
  obtain ⟨i,j,N,hi,_,f⟩ := h
  obtain ⟨C,hc⟩ := prior hp N
  let a := C+(i-C)%2
  obtain ⟨B,hb⟩ := prior hp (p a + 1)
  let d := max B (a+1)
  refine ⟨i,p d+1,fun n he x hx => ?_⟩
  have hd := hx.2 d he
  have ha : a < x := by unfold d at hd; omega
  by_contra hn
  have hu : p x < p (2*x-a) :=
    lt_of_lt_of_le hx.1 (le_of_not_gt (fun hm => by have := hx.2 _ hm; omega))
  exact hn ((f a x (hc _ (by unfold a; omega))
    ⟨by unfold a; omega,hb _ ((le_max_left _ _).trans hd),hu⟩).1 ha)

theorem bits (hp : Function.Injective p) (h : AtNodes LateBits p) :
    ∃ (z : ℤ) (N : ℕ), ∀ n, N ≤ n → ∀ x, Peak p n x → x%4=z := by
  obtain ⟨i,M,f⟩ := positive_peak hp h.root
  obtain ⟨j,N,g⟩ := positive_peak (child_inj hp i) (h.descend i).root
  refine ⟨2*j+i,max M N,fun n he x hx => ?_⟩
  have h₀ := f n (by omega) x hx
  have h₁ := g n (by omega) _ (hx.project h₀)
  omega

theorem Late.mirror (h : Late p N i i) (hp : Function.Injective p)
    {b a : ℤ} (hb : b%2 ≠ i) (ha : a%2=i) (ht : p a < p b) (he : N ≤ p a) :
    p (2*b-a) < p b := by
  rcases lt_or_gt_of_ne (hp.ne (show 2*b-a ≠ b by omega)) with hh|hh
  · exact hh
  have := h a b he ⟨by omega,ht,hh⟩
  omega

private theorem top (hp : Function.Injective p) (N : ℕ) :
    ∃ M : ℕ, ∀ n, M ≤ n → ∃ x, Peak p n x ∧ N ≤ p x := by
  classical
  obtain ⟨B,hb⟩ := prior hp N
  refine ⟨p B+1,?_⟩
  intro n hn
  have hf := finite_pre hp n
  have he : B ∈ hf.toFinset := hf.mem_toFinset.mpr hn
  let x := hf.toFinset.max' ⟨B,he⟩
  have hx : Peak p n x := ⟨hf.mem_toFinset.mp (Finset.max'_mem _ _),
    fun t h' => Finset.le_max' _ t (hf.mem_toFinset.mpr h')⟩
  exact ⟨x,hx,hb x (hx.2 B hn)⟩

theorem no_same (hp : Function.Injective p) (h : AtNodes LateBits p)
    (hi : 0 ≤ i ∧ i < 2) (f : Late p N i i) : False := by
  have q := h.descend i
  have hq := child_inj hp i
  obtain ⟨A,M,g⟩ := bits hq q
  obtain ⟨B,D,k⟩ := bits (rev_inj hq) (rev_nodes q)
  obtain ⟨P,u⟩ := top hq N
  obtain ⟨Q,w⟩ := top (rev_inj hq) N
  obtain ⟨T,ht⟩ := prior hp (max (max P Q) (max M D))
  let b := T + (1-i-T)%2
  have calc_eq (a : ℤ) (ha : T ≤ a) (ho : a%2 ≠ i) : a%4=(A+i-B)%4 := by
    have hu := ht a ha
    obtain ⟨x,hx,he⟩ := u (p a) (by omega)
    obtain ⟨y,hy,hz⟩ := w (p a) (by omega)
    have h₁ : x+i-a ≤ y := by
      apply hy.2
      unfold rev child
      rw [show 2*(-(x+i-a))+i=2*a-(2*x+i) by omega]
      exact f.mirror hp ho (by omega) hx.1 he
    have h₂ : a+y-i ≤ x := by
      apply hx.2
      unfold child
      rw [show 2*(a+y-i)+i=2*a-(2*(-y)+i) by omega]
      exact f.mirror hp ho (by omega) hy.1 hz
    have := g (p a) (by omega) _ hx
    have := k (p a) (by omega) _ hy
    omega
  have := calc_eq b (by unfold b; omega) (by unfold b; omega)
  have := calc_eq (b+2) (by unfold b; omega) (by unfold b; omega)
  omega

end Erdos195.Stack
