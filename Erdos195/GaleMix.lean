import Erdos195.GaleFuel

/-! # Local parity law at any individual cut avoiding straddling triples -/

namespace Erdos195.Gale

def rim (k : ℕ) (D : ℤ) := (20*(quota k:ℤ))*D

variable {p : Ranking} {T : ℕ} {l r v a b x y D : ℤ} {k n : ℕ}

private theorem walk (w : Field p T l r) (h : Fault p T v a b) (hd : b-a ≤ D)
    (hu : D ≤ 2^k) (hf : (ledger k (b-a)).card ≤ n)
    (hl : l+20*(n:ℤ)*D ≤ a) (hr : b+20*(n:ℤ)*D ≤ r) :
    ∃ i : ℤ, l ≤ i ∧ i+1 ≤ r ∧ Tag p T i ∧ stripe p T i = v := by
  induction n generalizing a b with
  | zero =>
    have hp := h.lt
    have bg : (ledger k (b-a)).Nonempty := by
      have hm : (1,0,0,-4) ∈ purse k := by simp [purse]
      exact ⟨(1,0,0,-4),Finset.mem_filter.mpr ⟨hm,by norm_num [face];omega⟩⟩
    have := Finset.card_pos.mpr bg
    omega
  | succ n ih =>
    have hp := h.lt
    have hD : 0 < D := by omega
    push_cast at hl hr
    by_cases e : b=a+1
    · have pos : 0 ≤ 20*((n:ℤ)+1)*D := by positivity
      refine ⟨a,by omega,by omega,?_,h.left⟩
      unfold Tag
      rw [←e]
      exact (stripe_eq h.odd).mp (h.left.trans h.right.symm)
    have hn : 1 < b-a := by omega
    rw [mul_add,add_mul] at hl hr
    obtain ⟨i,j,g,u,z,hv⟩ := w.shorten h hn (by nlinarith) (by nlinarith)
    exact ih g (hv.drop.le.trans hd)
      (by have := hv.pay (hd.trans hu);omega) (by omega) (by omega)

theorem Field.single (w : Field p T l r) (hd : D ≤ 2^k)
    (h : Fault p T v a b) (hg : b-a ≤ D)
    (hl : l+rim k D ≤ a) (hr : b+rim k D ≤ r) :
    ∃ i : ℤ, l ≤ i ∧ i+1 ≤ r ∧ Tag p T i ∧ stripe p T i = v :=
  walk w h hg hd (ledger.bound k (b-a)) hl hr

theorem Field.lock (w : Field p T l r) (hd : D ≤ 2^k)
    {t : ℤ} (e : Fault p T v a b) (f : Fault p T t x y)
    (eg : b-a ≤ D) (fg : y-x ≤ D)
    (el : l+rim k D ≤ a) (er : b+rim k D ≤ r)
    (fl : l+rim k D ≤ x) (fr : y+rim k D ≤ r) : v=t := by
  obtain ⟨i,hi,hu,gi,rfl⟩ := w.single hd e eg el er
  obtain ⟨j,hj,hv,gj,rfl⟩ := w.single hd f fg fl fr
  rcases le_total i j with h|h
  · exact w.phase hi hv h gi gj
  · exact (w.phase hj hu h gj gi).symm

/-- If an early point of each parity is followed by a late point of
each parity in a short core, there must be a straddling triple in the
larger interval. No clause restricts triples contained in one color. -/
theorem Field.block (w : Field p T l r) (hd : D ≤ 2^k)
    (ha : paint p T a = 1) (hx : paint p T x = 1)
    (hb : paint p T b = 0) (hy : paint p T y = 0)
    (pa : a%2=0) (px : x%2=1) (pb : b%2=1) (py : y%2=0)
    (e : a < b) (f : x < y) (eg : b-a ≤ D) (fg : y-x ≤ D)
    (el : l+rim k D ≤ a) (er : b+rim k D ≤ r)
    (fl : l+rim k D ≤ x) (fr : y+rim k D ≤ r) : False := by
  have ea : Fault p T 1 a b := ⟨e,by omega,by unfold stripe;omega,by unfold stripe;omega⟩
  have ex : Fault p T 0 x y := ⟨f,by omega,by unfold stripe;omega,by unfold stripe;omega⟩
  exact one_ne_zero (w.lock hd ea ex eg fg el er fl fr)

end Erdos195.Gale
