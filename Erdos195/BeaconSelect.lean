import Erdos195.BeaconHarvest

/-!
# Two independent parity choices per split

Even allowing separate prescribed centre parities for rises and
falls cannot protect every split. First, a perfect centre parity
would force the two extrema of a sibling's history to sum to a
prescribed value. Their low bits stabilize independently.
-/

namespace Erdos195.Beacon

/-- Rising and falling triples are specified in temporal order
by their first and middle points. -/
def Select (p : Ranking) (i j : ℤ) := ∀ a b, a%2 ≠ b%2 →
  p a < p b → p b < p (2*b-a) → (a < b → b%2=i) ∧ (b < a → b%2=j)

def Choice (p : Ranking) := ∃ i j : ℤ, (0 ≤ i ∧ i < 2) ∧ (0 ≤ j ∧ j < 2) ∧ Select p i j

def Peak (p : Ranking) (n : ℕ) (x : ℤ) :=
  p x < n ∧ ∀ t, p t < n → t ≤ x

variable {p : Ranking} {i j x : ℤ} {n : ℕ}

theorem Choice.rev (h : Choice p) : Choice (Beacon.rev p) := by
  obtain ⟨i,j,hi,hj,t⟩ := h
  refine ⟨j,i,hj,hi,?_⟩
  intro a b e ht hu
  have g := t (-a) (-b) (by omega) ht
  rw [show 2*(-b)- -a = -(2*b-a) by omega] at g
  have h' := g hu
  constructor <;> intro <;> omega

theorem rev_nodes (h : AtNodes Choice p) : AtNodes Choice (rev p) := by
  intro k r
  rw [show zoom (rev p) k r=rev (zoom p k (-r)) by
    funext a; unfold zoom rev; congr 1; ring]
  exact (h k (-r)).rev

theorem positive_peak (hp : Function.Injective p) (h : Choice p) :
    ∃ (i : ℤ) (N : ℕ), ∀ n, N ≤ n → ∀ x, Peak p n x → x%2=i := by
  obtain ⟨i,j,hi,_,f⟩ := h
  obtain ⟨B,hb⟩ := prior hp (p i + 1)
  let a := max B (i+1)
  refine ⟨i,p a+1,fun n he x hx => ?_⟩
  have ha := hx.2 a he
  by_contra hn
  have hu : p x < p (2*x-i) :=
    lt_of_lt_of_le hx.1 (le_of_not_gt (fun hm => by have := hx.2 _ hm; unfold a at ha; omega))
  exact hn ((f i x (by omega) (hb _ ((le_max_left _ _).trans ha)) hu).1
    (by unfold a at ha; omega))

theorem Peak.project (h : Peak p n x) (hi : x%2=i) :
    Peak (child p i) n (x/2) := by
  refine ⟨by unfold child; rw [show 2*(x/2)+i=x by omega]; exact h.1,fun t ht => ?_⟩
  have := h.2 (2*t+i) ht
  omega

theorem bits (hp : Function.Injective p) (h : AtNodes Choice p) :
    ∃ (z : ℤ) (N : ℕ), ∀ n, N ≤ n → ∀ x, Peak p n x → x%4=z := by
  obtain ⟨i,M,f⟩ := positive_peak hp h.root
  obtain ⟨j,N,g⟩ := positive_peak (child_inj hp i) (h.descend i).root
  refine ⟨2*j+i,max M N,fun n he x hx => ?_⟩
  have h₀ := f n (by omega) x hx
  have h₁ := g n (by omega) _ (hx.project h₀)
  omega

theorem Select.mirror (h : Select p i i) (hp : Function.Injective p)
    {b a : ℤ} (hb : b%2 ≠ i) (ha : a%2=i) (ht : p a < p b) : p (2*b-a) < p b := by
  rcases lt_or_gt_of_ne (hp.ne (show 2*b-a ≠ b by omega)) with he|he
  · exact he
  obtain ⟨f,g⟩ := h a b (by omega) ht he
  omega

private theorem sum_law (hp : Function.Injective p) (h : Select p i i)
    (hi : 0 ≤ i ∧ i < 2) (b : ℤ) (hb : b%2 ≠ i) (ht : p i < p b) :
    ∃ x, Peak (child p i) (p b) x ∧ Peak (rev (child p i)) (p b) (x+i-b) := by
  classical
  have hf := finite_pre (child_inj hp i) (p b)
  have he : 0 ∈ hf.toFinset := hf.mem_toFinset.mpr (by simpa [child] using ht)
  let x := hf.toFinset.max' ⟨0,he⟩
  have hx : Peak (child p i) (p b) x :=
    ⟨hf.mem_toFinset.mp (Finset.max'_mem _ _),
      fun t h' => Finset.le_max' _ t (hf.mem_toFinset.mpr h')⟩
  refine ⟨x,hx,?_,?_⟩
  · unfold rev child
    rw [show 2*(-(x+i-b))+i=2*b-(2*x+i) by omega]
    exact h.mirror hp hb (by omega) hx.1
  · intro t h'
    have hm : child p i (b+t-i) < p b := by
      unfold child
      rw [show 2*(b+t-i)+i=2*b-(2*(-t)+i) by omega]
      exact h.mirror hp hb (by omega) h'
    have := hx.2 _ hm
    omega

theorem no_same (hp : Function.Injective p) (h : AtNodes Choice p)
    (hi : 0 ≤ i ∧ i < 2) (f : Select p i i) : False := by
  have q := h.descend i
  have hq := child_inj hp i
  obtain ⟨A,M,g⟩ := bits hq q
  obtain ⟨B,N,k⟩ := bits (rev_inj hq) (rev_nodes q)
  obtain ⟨T,ht⟩ := prior hp (max (p i+1) (max M N))
  let b := T + (1-i-T)%2
  have calc_eq (a : ℤ) (ha : T ≤ a) (ho : a%2 ≠ i) : a%4=(A+i-B)%4 := by
    have hu := ht a ha
    obtain ⟨x,hx,hy⟩ := sum_law hp f hi a ho (by omega)
    have := g (p a) (by omega) _ hx
    have := k (p a) (by omega) _ hy
    omega
  have := calc_eq b (by unfold b; omega) (by unfold b; omega)
  have := calc_eq (b+2) (by unfold b; omega) (by unfold b; omega)
  omega

end Erdos195.Beacon
