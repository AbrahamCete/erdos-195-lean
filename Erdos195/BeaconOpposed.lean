import Erdos195.BeaconMirror

/-!
# Opposite eventual phases are compulsory

The octaves select the two different legs of the long comparison.
A maximum inside the original finite history returns as a larger point
in precisely the same residue and in that same history.
-/

namespace Erdos195.Beacon

variable {p : Ranking} {j : ℤ} {K : ℕ}

def lane (p : Ranking) (r : ℤ) : Ranking := fun x => p (8*x+r)

theorem Budget.lane (h : Budget p K) (r : ℤ) : Budget (Beacon.lane p r) K := by
  rw [show Beacon.lane p r = child (child (child p r) 0) 0 by
    funext x; unfold Beacon.lane child; congr 1; ring]
  exact ((h.down r).down 0).down 0

private theorem peak (h : Budget p K) (a : ℤ) (n : ℕ) (ha : p a < n) :
    ∃ x, a ≤ x ∧ p x < n ∧ ∀ t, p t < n → t ≤ x := by
  classical
  have hf := finite_pre h.inj n
  have he : a ∈ hf.toFinset := hf.mem_toFinset.mpr ha
  have hn : hf.toFinset.Nonempty := ⟨a,he⟩
  exact ⟨_,Finset.le_max' _ a he,hf.mem_toFinset.mp (Finset.max'_mem _ hn),
    fun t ht => Finset.le_max' _ t (hf.mem_toFinset.mpr ht)⟩

theorem Budget.opposed (h : Budget p K) (f : Phase p j) (g : Phase (Beacon.rev p) j) : False := by
  obtain ⟨k,hk⟩ := (h.down j).phase
  obtain ⟨l,hl⟩ := (h.rev.down (1-j)).phase
  obtain ⟨A,ha⟩ := h.positive f hk
  obtain ⟨B,hb⟩ := h.negative g hl
  let α := j+2*k
  let ρ := 1-j+2*l
  let τ := α+2*ρ
  have right := h.lane α
  have left := h.rev.lane τ
  obtain ⟨m,hm⟩ := right.phase
  obtain ⟨n,hn⟩ := left.phase
  obtain ⟨M,_,hw⟩ := right.boost hm
  obtain ⟨N,hN,hu⟩ := left.boost hn
  obtain ⟨H,hh⟩ := prior h.inj (Beacon.lane (Beacon.rev p) τ N + 1)
  have := f.bit
  have := hk.bit
  have := hl.bit
  have := hm.bit
  have := hn.bit
  have hα : 0 ≤ α ∧ α ≤ 3 := by unfold α; omega
  have hρ : 0 ≤ ρ ∧ ρ ≤ 3 := by unfold ρ; omega
  have hτ : 0 ≤ τ ∧ τ ≤ 9 := by unfold τ; omega
  let w := max 20 (max (max H M) (max A B))
  let δ := 2*w+1+m-n
  let b := 4*δ-ρ
  have big : M ≤ δ ∧ 20 ≤ b ∧ A ≤ b ∧ B ≤ b ∧ H ≤ b := by
    unfold b δ w
    omega
  obtain ⟨x,hx,h₀,top⟩ := peak left N (p b) (hh b big.2.2.2.2)
  have ex : x%2 = n := by
    by_contra he
    have := top (2*x-n) ((hu x hx he).trans h₀)
    omega
  have hy : (x+δ)%2 ≠ m := by unfold δ; omega
  have fwd := ha b (8*x+τ) big.2.2.1 (by omega)
    (by unfold b ρ; omega) (by unfold b τ α; omega) h₀
  rw [show 2*b+(8*x+τ)=8*(x+δ)+α by unfold b τ; ring] at fwd
  have step := (hw (x+δ) (by omega) hy).trans fwd
  let t := 2*(x+δ)-m
  have back := hb b (8*t+α) big.2.2.2.1
    (by unfold b t; omega) (by unfold α; omega) (by unfold b ρ; omega) step
  rw [show 2*b-(8*t+α) = -(8*(t-δ)+τ) by unfold b τ; ring] at back
  have := top (t-δ) back
  unfold t at this
  omega

end Erdos195.Beacon
