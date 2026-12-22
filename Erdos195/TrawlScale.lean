import Erdos195.TrawlCount

/-!
# Descending to the first real split

The number of sparse anchors is bounded independently of their
location and of how far apart the two rays have been merged.
-/

namespace Erdos195.Trawl
open Erdos195.RayMerge Erdos195.Ferry Finset

variable {q : Ray} {N j K r : ℕ} {S : Finset ℕ}

private theorem split (a : Function.Injective q) (b : ∀ j ∈ S, j < N)
    (u : ∀ j ∈ S, (sites q N j).card ≤ K)
    (e : ∃ j ∈ S, j%2 = 0) (o : ∃ j ∈ S, j%2 ≠ 0) :
    S.card ≤ 144*K := by
  obtain ⟨i,hi,ie⟩ := e
  obtain ⟨l,hl,lo⟩ := o
  have t : ∀ j ∈ S, (faults q N j).card ≤ K := fun j m => by
    rw [faults_card]
    exact u j m
  have first : (S.filter fun j => j%2 = 0).card ≤ 72*K := by
    apply fan a (b _ hl) _ _ _ (t _ hl)
    · exact fun _ h => b _ (mem_filter.mp h).1
    · exact fun _ h => by rw [(mem_filter.mp h).2]; exact Ne.symm lo
    exact fun _ h => t _ (mem_filter.mp h).1
  have last : (S.filter fun j => ¬ j%2 = 0).card ≤ 72*K := by
    apply fan a (b _ hi) _ _ _ (t _ hi)
    · exact fun _ h => b _ (mem_filter.mp h).1
    · exact fun _ h => by rw [ie]; exact (mem_filter.mp h).2
    exact fun _ h => t _ (mem_filter.mp h).1
  have h := card_filter_add_card_filter_not (s := S) (fun j => j%2 = 0)
  omega

/-- On a column of anchors take the complementary column on the test ray. -/
def child (q : Ray) (r : ℕ) : Ray := fun x => q (2*x+(1-r))

private theorem lift (e : j%2 = r) :
    (sites (child q r) N (j/2)).card ≤ (sites q (2*N) j).card := by
  apply card_le_card_of_injOn (fun x => 2*x+(1-r))
  · intro x h
    obtain ⟨m,w,c⟩ := mem_sites.mp h
    apply mem_sites.mpr
    dsimp only
    refine ⟨by omega,by omega,?_⟩
    unfold Shot Turn child at *
    rw [show 2*(2*x+(1-r))+j+1 = 2*(2*x+j/2+1)+(1-r) by omega,
      show 3*(2*x+(1-r))+2*j+2 = 2*(3*x+2*(j/2)+2)+(1-r) by omega]
    exact c
  intro i _ k _ h
  dsimp at h
  omega

/-- Apart from the singleton case, at most 144K anchors can each
have at most K faults on this common scale. -/
theorem sparse (a : Function.Injective q) (k : ℕ)
    (b : ∀ j ∈ S, j < 2^k)
    (u : ∀ j ∈ S, (sites q (2^k) j).card ≤ K) :
    S.card ≤ 1 ∨ S.card ≤ 144*K := by
  induction k generalizing q S with
  | zero =>
    left
    apply card_le_one.mpr
    intro i m j n
    have := b _ m
    have := b _ n
    simp only [pow_zero] at *
    omega
  | succ k ih =>
    rw [pow_succ'] at b u
    by_cases v : ∃ j ∈ S, j%2 = 0
    · by_cases w : ∃ j ∈ S, j%2 ≠ 0
      · exact .inr (split a b u v w)
      push Not at w
      exact descend ih a b u w
    push Not at v
    exact descend ih a b u (r := 1) (fun j e => by have := v j e; omega)
where
  descend {M : ℕ} (ih : ∀ {p : Ray} {F : Finset ℕ}, Function.Injective p →
      (∀ j ∈ F, j < M) → (∀ j ∈ F, (sites p M j).card ≤ K) →
      F.card ≤ 1 ∨ F.card ≤ 144*K)
      {q : Ray} {S : Finset ℕ} {r : ℕ} (a : Function.Injective q)
      (b : ∀ j ∈ S, j < 2*M) (u : ∀ j ∈ S, (sites q (2*M) j).card ≤ K)
      (w : ∀ j ∈ S, j%2 = r) : S.card ≤ 1 ∨ S.card ≤ 144*K := by
    have h : (S.image (fun i => i/2)).card = S.card := by
      apply card_image_iff.mpr
      intro i g j z e
      have := w i g
      have := w j z
      dsimp at e
      omega
    rw [← h]
    apply ih (p := child q r)
    · intro i j e
      have := a e
      omega
    · intro i e
      obtain ⟨j,g,rfl⟩ := mem_image.mp e
      have := b j g
      omega
    intro i e
    obtain ⟨j,g,rfl⟩ := mem_image.mp e
    exact (lift (w j g)).trans (u j g)

/-- Choose a dyadic test inside the announced band. -/
theorem select (h : 0 < N) : ∃ k : ℕ, N ≤ 2^k ∧ 2^k ≤ 2*N := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases t : n = 0
    · exact ⟨0,by simp [t], by simp [t]⟩
    obtain ⟨k,b,c⟩ := ih (by omega)
    by_cases v : n+1 ≤ 2^k
    · exact ⟨k,v,by omega⟩
    exact ⟨k+1,by rw [pow_succ]; omega, by rw [pow_succ]; omega⟩

end Erdos195.Trawl
