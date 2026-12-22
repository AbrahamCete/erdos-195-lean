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

theorem Compass.lane (h : Compass p) (r : ℤ) : Compass (Beacon.lane p r) := by
  rw [show Beacon.lane p r = child (child (child p r) 0) 0 by
    funext x; unfold Beacon.lane child; congr 1; ring]
  exact ((h.down r).down 0).down 0

private theorem peak (h : Function.Injective p) (a : ℤ) (n : ℕ) (ha : p a < n) :
    ∃ x, a ≤ x ∧ p x < n ∧ ∀ t, p t < n → t ≤ x := by
  classical
  have hf := finite_pre h n
  have he : a ∈ hf.toFinset := hf.mem_toFinset.mpr ha
  have hn : hf.toFinset.Nonempty := ⟨a,he⟩
  exact ⟨_,Finset.le_max' _ a he,hf.mem_toFinset.mp (Finset.max'_mem _ hn),
    fun t ht => Finset.le_max' _ t (hf.mem_toFinset.mpr ht)⟩

/-- A slow point on each octave must send an earlier point sufficiently
far to the right. The bounded displacement need not be prescribed. -/
def Recoil (p : Ranking) := ∃ j M : ℤ, Phase p j ∧ 2 ≤ M ∧ ∀ b, M ≤ b → b%2 ≠ j →
  ∃ t, 2*b-M < t ∧ p t < p b

theorem Compass.recoil (h : Compass p) : Recoil p := by
  obtain ⟨j,f⟩ := h.phase
  obtain ⟨M,hm,hb⟩ := h.boost f
  have := f.bit
  exact ⟨j,M,f,hm,fun b hu he => ⟨2*b-j,by omega,hb _ hu he⟩⟩

theorem polarity {k l : ℤ} (hi : Function.Injective p) (f : Phase p j)
    (hk : Phase (child p j) k) (hl : Phase (child (rev p) (1-j)) l)
    (up : ∃ T : ℤ, ∀ b M, T ≤ b → 0 ≤ M → b%2 ≠ j → (2*b+M)%4 = j+2*k →
      p (-M) < p b → p (2*b+M) < p b)
    (backward : ∃ T : ℤ, ∀ b X, T ≤ b → 3*b ≤ X → X%2=j → (b+1-j+2*l)%4=0 →
      p X < p b → p (2*b-X) < p b)
    (east : ∀ r, Recoil (lane p r)) (west : ∀ r, Recoil (lane (rev p) r)) : False := by
  obtain ⟨A,ha⟩ := up
  obtain ⟨B,hb⟩ := backward
  let α := j+2*k
  let ρ := 1-j+2*l
  let τ := α+2*ρ
  obtain ⟨m,M,hm,_,hw⟩ := east α
  obtain ⟨n,N,hn,hN,hu⟩ := west τ
  have left : Function.Injective (lane (rev p) τ) := by
    intro x y he
    have := (rev_inj hi) (show (rev p) (8*x+τ) = (rev p) (8*y+τ) from he)
    omega
  obtain ⟨H,hh⟩ := prior hi (Beacon.lane (Beacon.rev p) τ N + 1)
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
    obtain ⟨t,ht,ht'⟩ := hu x hx he
    have := top t (ht'.trans h₀)
    omega
  have hy : (x+δ)%2 ≠ m := by unfold δ; omega
  have fwd := ha b (8*x+τ) big.2.2.1 (by omega)
    (by unfold b ρ; omega) (by unfold b τ α; omega) h₀
  rw [show 2*b+(8*x+τ)=8*(x+δ)+α by unfold b τ; ring] at fwd
  obtain ⟨t,ht,hg⟩ := hw (x+δ) (by omega) hy
  have step := hg.trans fwd
  have back := hb b (8*t+α) big.2.2.2.1
    (by unfold b; omega) (by unfold α; omega) (by unfold b ρ; omega) step
  rw [show 2*b-(8*t+α) = -(8*(t-δ)+τ) by unfold b τ; ring] at back
  have := top (t-δ) back
  omega

theorem Compass.opposed (h : Compass p) (f : Phase p j) (g : Phase (Beacon.rev p) j) : False := by
  obtain ⟨k,hk⟩ := (h.down j).phase
  obtain ⟨l,hl⟩ := (h.rev.down (1-j)).phase
  exact polarity h.inj f hk hl (h.positive f hk) (h.negative g hl)
    (fun r => (h.lane r).recoil) (fun r => (h.rev.lane r).recoil)

theorem Budget.lane (h : Budget p K) (r : ℤ) : Budget (Beacon.lane p r) K := by
  rw [show Beacon.lane p r = child (child (child p r) 0) 0 by
    funext x; unfold Beacon.lane child; congr 1; ring]
  exact ((h.down r).down 0).down 0

theorem Budget.opposed (h : Budget p K) (f : Phase p j) (g : Phase (Beacon.rev p) j) : False :=
  Compass.opposed h.compass f g

end Erdos195.Beacon
