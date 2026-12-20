import Erdos195.SieveRank

/-! # Choosing cutoffs for a prescribed set of complete valuation levels -/

namespace Erdos195.Sieve

structure Road where
  R : ℕ → Row
  growth : ∀ i, 10*((R i).cap+(R i).M+1) < (R (i+1)).M
  depth : ∀ i, (R i).K < (R (i+1)).L
  keeps : ∀ i, (R i).A ⊆ (R (i+1)).A

def Road.Guards (r : Road) (D : Set ℕ) : Prop :=
  ∀ i k, k < (r.R i).K → k ∈ D → k ∈ (r.R i).A

def Road.Promotes (r : Road) : Prop := ∀ i k, k < (r.R i).L → k ∈ (r.R i).A

def Road.Bands (r : Road) (T : ℕ) (g : ℕ → ℕ) : Prop :=
  T < (r.R 0).L ∧ ∀ i, (r.R i).top + g (r.R i).top < (r.R (i+1)).L

variable {D : Set ℕ}

theorem Diverges.row (H : Diverges D) (t : ℕ) :
    ∃ r : Row, t < r.M ∧ t < r.L ∧ r.A = Set.Iio r.L ∪ D := by
  let M := t+1
  let L := 4*M+4
  let A := Set.Iio L ∪ D
  obtain ⟨N,hN⟩ := (H.prefix L).spill (paid A (floor₀ M) + 1)
  have he : 2*2^N < 2^(N+L+2) := by
    rw [mul_comm,← pow_succ]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  exact ⟨⟨M,L,N+L+2,N,A,le_rfl,by omega,hN,he⟩,Nat.lt_succ_self _,
    by change t < L; unfold L M; omega,rfl⟩

theorem Diverges.road (H : Diverges D) (T : ℕ) (g : ℕ → ℕ) :
    ∃ r : Road, r.Guards D ∧ r.Promotes ∧ r.Bands T g := by
  choose mk hm hl ha using H.row
  let bump (r : Row) := 10*(r.cap+r.M+1) + r.K + r.top + g r.top
  let t : ℕ → ℕ := Nat.rec T (fun _ n => bump (mk n))
  let R (i : ℕ) := mk (t i)
  have he (i : ℕ) : (R i).A = Set.Iio (R i).L ∪ D := ha (t i)
  have h₁ (i : ℕ) : 10*((R i).cap+(R i).M+1) < (R (i+1)).M := by
    have h : bump (R i) < (R (i+1)).M := hm (t (i+1))
    unfold bump at h
    omega
  have h₂ (i : ℕ) : bump (R i) < (R (i+1)).L := hl (t (i+1))
  have h₃ (i : ℕ) : (R i).K < (R (i+1)).L := by
    have := h₂ i
    unfold bump at *
    omega
  have h₄ (i : ℕ) : (R i).A ⊆ (R (i+1)).A := by
    rw [he i,he (i+1)]
    exact Set.union_subset_union (Set.Iio_subset_Iio (((R i).gap.trans (h₃ i)).le))
      Set.Subset.rfl
  let r : Road := ⟨R,h₁,h₃,h₄⟩
  refine ⟨r,?_,?_,hl T,?_⟩
  · intro i k _ hd
    change k ∈ (R i).A
    rw [he]
    exact .inr hd
  · intro i k hk
    change k ∈ (R i).A
    rw [he]
    exact .inl hk
  · intro i
    have := h₂ i
    unfold bump at this
    change (R i).top + g (R i).top < (R (i+1)).L
    omega

end Erdos195.Sieve
