import Erdos195.RillFixed

/-! # A whole cylinder has the same signed factor

For fixed K and d the successful anchors of each factor are closed in
the dyadic topology of the lattice: one failed price at depth J excludes
the entire J-cylinder. Finite avoidance needs no compactness theorem.
-/

namespace Erdos195.Rill

variable {p : Ranking} {K m n : ℕ} {r b d z : ℤ}

private theorem nearby (h : d*2^m ∣ b-r) (hn : m ≤ n) : d*2^m ∣ b+d*2^n*z-r := by
  rw [show b+d*2^n*z-r=b-r+d*2^n*z by ring]
  exact dvd_add h (dvd_mul_of_dvd_left (mul_dvd_mul_left d (pow_dvd_pow _ hn)) _)

private theorem open_failure (h : ¬ Fires p K r d z) (m : ℕ) :
    ∃ n : ℕ, m ≤ n ∧ ∀ b : ℤ, d*2^n ∣ b-r → ¬ Fires p K b d z := by
  unfold Fires at h
  push Not at h
  obtain ⟨a,ha,J,N,L,hL,h⟩ := h
  refine ⟨max m J,le_max_left _ _,?_⟩
  intro b hb f
  obtain ⟨j,k,x,w⟩ := f _ ha J N L hL
  refine h j k x {w with base := ?_}
  rw [show x-r=x-b+(b-r) by omega]
  exact dvd_add w.base ((mul_dvd_mul_left d (pow_dvd_pow _ (le_max_right _ _))).trans hb)

private theorem localize (S : Finset ℤ) (r : ℤ) (m : ℕ)
    (h : ∀ c : ℤ, d*2^m ∣ c-r → ∃ z ∈ S, Fires p K c d z) :
    ∃ (z b : ℤ) (n : ℕ), z ∈ S ∧ m ≤ n ∧ d*2^m ∣ b-r ∧
      ∀ c : ℤ, d*2^n ∣ c-b → Fires p K c d z := by
  induction S using Finset.induction_on generalizing r m with
  | empty => obtain ⟨z,hz,_⟩ := h r (by simp);simp at hz
  | @insert z S _ ih =>
    by_cases hz : ∀ c : ℤ, d*2^m ∣ c-r → Fires p K c d z
    · exact ⟨z,r,m,Finset.mem_insert_self _ _,le_rfl,by simp,hz⟩
    push Not at hz
    obtain ⟨a,ha,hf⟩ := hz
    obtain ⟨n,hn,hw⟩ := open_failure hf m
    have hl (c : ℤ) (hc : d*2^n ∣ c-a) : d*2^m ∣ c-r := by
      obtain ⟨t,ht⟩ := hc
      rw [show c=a+d*2^n*t by omega]
      exact nearby ha hn
    have he (c : ℤ) (hc : d*2^n ∣ c-a) : ∃ w ∈ S, Fires p K c d w := by
      obtain ⟨w,hh,f⟩ := h c (hl c hc)
      exact ⟨w,(Finset.mem_insert.mp hh).resolve_left (by rintro rfl;exact hw c hc f),f⟩
    obtain ⟨w,b,k,h₁,h₂,h₃,h₄⟩ := ih a n he
    exact ⟨w,b,k,Finset.mem_insert_of_mem h₁,hn.trans h₂,hl b h₃,h₄⟩

theorem cylinder (s : Setup K) (hp : Function.Injective p) (h4 : FourFree p) (hk : 0 < K)
    (r d : ℤ) (hd : 0 < d) (m : ℕ) :
    ∃ (z b : ℤ) (n : ℕ), |z| ≤ price s.Z ∧ z%2 = 1 ∧ m ≤ n ∧ d*2^m ∣ b-r ∧
      ∀ c : ℤ, d*2^n ∣ c-b → Fires p K c d z := by
  let S := (Finset.Icc (-(price s.Z)) (price s.Z)).filter (fun z => z%2 = 1)
  have he (c : ℤ) (_ : d*2^m ∣ c-r) : ∃ z ∈ S, Fires p K c d z := by
    obtain ⟨z,hz,ho,f⟩ := fixed s hp h4 hk c d hd
    exact ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hz),ho⟩,f⟩
  obtain ⟨z,b,n,hz,h⟩ := localize S r m he
  obtain ⟨hw,ho⟩ := Finset.mem_filter.mp hz
  exact ⟨z,b,n,abs_le.mpr (Finset.mem_Icc.mp hw),ho,h⟩

end Erdos195.Rill
