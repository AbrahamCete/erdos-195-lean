import Erdos195.SurfChorus

/-! # Localizing a signed factor to near-total mass

A fixed z may support only a small fraction of paths. Nevertheless
there are cylinders, of arbitrarily fine resolution, in which this
same z works on almost all paths simultaneously for every tail cut.
-/

namespace Erdos195.Surf
open Erdos195.Span Shoal Filter Finset

variable {F : Chorus} {C z : ℤ} {ε : ℝ}

/-- A directed family of masks with uniformly positive limiting mass
has deep cylinders with uniformly near-total conditional mass. -/
theorem concentrate {ι : Type} [Nonempty ι] {S : ι → Stop} {R : ℝ} (hr : 0 ≤ R) (h : ∀ n, 1 ≤ R*(S n).size)
    (ht : ∀ F : Finset ι, ∃ t, ∀ n ∈ F, ∀ k r, ((S t).part k r).size ≤ ((S n).part k r).size)
    (he : 0 < ε) (I : ℕ) :
    ∃ k ≥ I, ∃ r ∈ row (2^k), ∀ n, 1-ε < ((S n).part k r).size := by
  classical
  by_contra! hbad
  let m := ⨅ n, (S n).size
  have hm (n : ι) : m ≤ (S n).size :=
    ciInf_le ⟨0,by rintro _ ⟨j,rfl⟩;exact (S j).size_nonneg⟩ n
  have hp : 0 < m := by
    refine lt_of_lt_of_le (by positivity : 0 < 1/(R+1)) (le_ciInf ?_)
    intro n
    rw [div_le_iff₀ (by positivity)]
    linarith [h n,(S n).size_nonneg]
  obtain ⟨n,hn⟩ := exists_lt_of_ciInf_lt
    (show (⨅ n, (S n).size) < m+ε*(m/2) from lt_add_of_pos_right _ (by positivity))
  obtain ⟨i,hi⟩ := exists_lt_of_lt_ciSup
    (show m/2 < ⨆ j, (S n).share j by change m/2 < (S n).size;linarith [hm n])
  let k := max i I
  have hk : m/2 < (S n).share k := hi.trans_le ((S n).mono (le_max_left _ _))
  choose! g hg using hbad k (le_max_right _ _)
  obtain ⟨t,htt⟩ := ht (insert n ((row (2^k)).image g))
  have hc : (S t).size ≤ (S n).size - ε*(S n).share k := by
    rw [←(S t).split_size k,←(S n).split_size k,Stop.share,frac,←avg_mul,←avg_sub]
    apply avg_mono
    intro x hx
    unfold flag
    split
    · rename_i h₀
      rw [Stop.packed h₀,mul_one]
      exact (htt _ (mem_insert_of_mem (mem_image_of_mem g hx)) k x).trans (hg x hx)
    rw [mul_zero,sub_zero]
    exact htt n (mem_insert_self ..) k x
  linarith [hm t,mul_lt_mul_of_pos_left hk he]

theorem carries.focus (w : carries C (F z)) (hf : Staged F) (he : 0 < ε) (I : ℕ) :
    ∃ k ≥ I, ∃ a ∈ row (2^k), ∀ L N J, 1-ε < ((trace (F z L N) J).part k a).size := by
  let S (i : ℕ) := trace (F z i i) i
  have hm (k : ℕ) (r : ℤ) (L N J i : ℕ) (hl : L ≤ i) (hn : N ≤ i) (hj : J ≤ i) :
      ((S i).part k r).size ≤ ((trace (F z L N) J).part k r).size := by
    apply Stop.size_mono
    intro n
    apply frac_mono
    rintro x _ ⟨j,h₁,h₂,y,hy,hd⟩
    exact ⟨j,hj.trans h₁,h₂,y,hf _ _ _ _ hl hn _ _ hy,hd⟩
  obtain ⟨k,hk,a,ha,hh⟩ := concentrate (S := S) (R := (keys C).card) (by positivity)
    (fun n => w n n n) (by
      intro F
      refine ⟨F.sup id,fun i hi k r => ?_⟩
      have h : i ≤ F.sup id := le_sup (f := id) hi
      exact hm k r _ _ _ _ h h h) he I
  exact ⟨k,hk,a,ha,fun L N J => (hh (L+N+J)).trans_le
    (hm k a L N J _ (by omega) (by omega) (by omega))⟩

end Erdos195.Surf
