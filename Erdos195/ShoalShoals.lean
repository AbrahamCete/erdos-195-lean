import Erdos195.ShoalCrest

/-! # A divergent logarithmic mass on every subcylinder, same step family -/

namespace Erdos195.Shoal

def RichAt (p : Ranking) (K : ℕ) (r d z : ℤ) :=
  ∀ L N, Crest K (wakes p (fun _ => 1) r d z L N)

def Shoals (p : Ranking) (K : ℕ) (r d z : ℤ) :=
  ∀ (a : ℤ) (i : ℕ), d ∣ a-r → RichAt p K a (d*2^i) z

variable {J R K : ℕ} {p : Ranking} {r d z : ℤ}

theorem Fleet.rich (t : Fleet p (dial R J K) (fun _ => 1) r d z)
    (hr : 2 ≤ R) (hk : 0 < K) : RichAt p K r d z :=
  fun L N => (t L N).crest hr hk

theorem Shoals.rich (t : Shoals p K r d z) : RichAt p K r d z := by
  simpa only [pow_zero,mul_one] using t r 0 (by simp)

/-- An absolute odd alphabet for a given accuracy. On each arithmetic
lattice one fixed signed factor works for every time cut and aperture.
A (possibly different) factor works uniformly on a whole subcylinder. -/
theorem logarithmic (K : ℕ) (hk : 0 < K) :
    ∃ C : ℤ, 0 < C ∧ ∀ p : Ranking, Function.Injective p → FourFree p →
    ∀ r d : ℤ, 0 < d →
    (∃ z : ℤ, |z| ≤ C ∧ z%2 = 1 ∧ RichAt p K r d z) ∧
    ∃ (z a : ℤ) (i : ℕ), |z| ≤ C ∧ z%2 = 1 ∧ d ∣ a-r ∧ Shoals p K a (d*2^i) z := by
  obtain ⟨J,Q,R,hr,hs,w⟩ := log_schedule hk
  obtain ⟨b,h,⟨v⟩⟩ := w.mint
  refine ⟨2^h,by positivity,?_⟩
  intro p hp h4 r d hd
  obtain ⟨z,hz,ho,ht⟩ := v.lattice hs hp h4 r d hd
  obtain ⟨y,a,i,hy,hy',ha,hp'⟩ := v.cylinder hs hp h4 r d hd
  exact ⟨⟨z,hz,ho,ht.rich hr hk⟩,y,a,i,hy,hy',ha,fun c k hc =>
    (hp' c k hc).rich hr hk⟩

theorem RichAt.many (t : RichAt p (2*K) r d z) (hk : 0 < K) (L N M I : ℕ) :
    ∃ j : ℕ, I ≤ j ∧ (M*2^j)^K <
      (j+1)^(K+1)*(sites (wakes p (fun _ => 1) r d z L N) j).card^K :=
  (t L N).many hk M I

theorem permutation (K : ℕ) (hk : 0 < K) :
    ∃ C : ℤ, 0 < C ∧ ∀ f : ℕ ≃ ℤ, HasMonotoneAP f 4 ∨ ∀ r d : ℤ, 0 < d →
      ∃ (z a : ℤ) (i : ℕ), |z| ≤ C ∧ z%2 = 1 ∧ d ∣ a-r ∧
        Shoals f.symm K a (d*2^i) z := by
  obtain ⟨C,hC,h⟩ := logarithmic K hk
  exact ⟨C,hC,fun f => or_iff_not_imp_left.mpr fun h4 r d hd =>
    (h f.symm f.symm.injective ((fourFree_iff f).mpr h4) r d hd).2⟩

end Erdos195.Shoal
