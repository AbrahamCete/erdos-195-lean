import Erdos195.StackGrid

/-!
# Both rules fail on a single ray and in a common narrow annulus

A line budget is only used to initialize the process at the very top.
All renewal steps work for arbitrary proper rankings.
-/

namespace Erdos195.Stack

open Beacon

variable {V R H U j a b r : ℤ} {K k M : ℕ} {p q : Ranking}

theorem settled (h : Budget p M) (f : Phase p j) (g : Phase (rev p) (1-j)) :
    ∃ B : ℤ, ∀ T R : ℤ, B ≤ T → 64 ≤ R → ∀ a b, ¬Hit p id T R j AnyHeight a b := by
  obtain ⟨A,_,ha⟩ := h.oriented f
  obtain ⟨C,_,hc⟩ := h.rev.oriented g
  refine ⟨max 1 (max A C),?_⟩
  rintro T D ht hr x y ⟨hx,hy,h₀,h₁,_,hn⟩
  change T ≤ x at h₀
  change D*x ≤ y at h₁
  have := mul_le_mul_of_nonneg_right hr (show 0 ≤ x by omega)
  have := f.bit
  have he := h.inj.ne (show 2*y-x ≠ y by omega)
  have he' := h.inj.ne (show 2*x-y ≠ x by omega)
  apply hn
  constructor
  · intro hm
    by_contra ht'
    apply hy
    apply ha y (y-x) (by omega) (by omega) (by omega)
    · rwa [show y-(y-x)=x by omega]
    · rw [show y+(y-x)=2*y-x by omega]; omega
  · intro hm
    by_contra ht'
    have hz := hc (-x) (y-x) (by omega) (by omega) (by omega)
    unfold rev at hz
    rw [show -(-x-(y-x))=y by omega,neg_neg,show -(-x+(y-x))=2*x-y by omega] at hz
    have := hz hm (by omega)
    omega

def Band (K : ℕ) (p : Ranking) (V R : ℤ) := ∃ (k : ℕ) (r H U : ℤ), Narrow R H U ∧
  ∀ j : ℤ, 0 ≤ j ∧ j < 2 → Uniform K (zoom p k r)
    (Hit (zoom p k r) (fun x => 2^k*x+r) V R j (Shell H U))

theorem local_of (hp : Function.Injective p) (hk : 1 ≤ K) (hn : ¬Band K p V R)
    {T : ℤ} (ht : V ≤ T) : Local (2*K) p id T R := by
  intro k r H U hs
  by_contra! h
  apply hn
  refine ⟨k,r,H,U,hs,?_⟩
  intro i hi
  have g : Grid (2*K) (Hit (zoom p k r) (fun x => id (2^k*x+r)) T R i (Shell H U)) :=
    h i hi
  have u := g.uniform hk (zoom_inj hp k r) (fun _ _ e he => e.2.1 (he ▸ e.1))
  exact u.mono (fun _ _ e => ⟨e.1,e.2.1,ht.trans e.2.2.1,e.2.2.2⟩)

theorem cylinder (h : Budget p M) (hk : 1 ≤ K) (hv : 1 ≤ V) (hr : 64 ≤ R) :
    Band K p V R ∨ Band K (rev p) V R := by
  obtain ⟨i,hi⟩ := h.phase
  obtain ⟨j,hj⟩ := h.rev.phase
  have := hi.bit
  have := hj.bit
  have he : i ≠ j := fun e => h.opposed hi (e.symm ▸ hj)
  rw [show j=1-i by omega] at hj
  obtain ⟨A,ha⟩ := settled h hi hj
  have hi' : Phase (rev (rev p)) (1-(1-i)) := by
    rwa [show rev (rev p)=p by funext x; simp [rev],show 1-(1-i)=i by omega]
  obtain ⟨B,hb⟩ := settled h.rev hj hi'
  let T := max V (max A B)
  have ht : V ≤ T := le_max_left _ _
  by_contra! hn
  apply startup h.inj (hv.trans ht) hr (local_of h.inj hk hn.1 ht)
    (local_of h.rev.inj hk hn.2 ht) hi.bit
  · rintro ⟨X,Y,hx,hy,f⟩
    obtain ⟨x,xe⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
    obtain ⟨y,ye⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
    exact ha T R (by unfold T; omega) hr x y (f x xe y ye)
  · rintro ⟨X,Y,hx,hy,f⟩
    obtain ⟨x,xe⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
    obtain ⟨y,ye⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
    exact hb T R (by unfold T; omega) hr x y (f x xe y ye)

def FlankGrid (K : ℕ) (p : Ranking) (V R : ℤ) :=
  ∃ (k : ℕ) (r H U j : ℤ), Narrow R H U ∧ Phase (zoom p k r) j ∧
    Uniform K (zoom p k r) (fun a b =>
      Hit (zoom p k r) (fun x => 2^k*x+r) V R j (Shell H U) a b ∧ a < b ∧
      ((zoom p k r a < zoom p k r b ∧ Flanked (line (zoom p k r) a (b-a))) ∨
       (zoom p k r b < zoom p k r a ∧ Flanked (line (zoom p k r) (2*a-b) (b-a)))))

theorem Band.flank (e : Band K p V R) (h : Budget p M) (hv : 1 ≤ V) (hr : 64 ≤ R) :
    FlankGrid K p V R := by
  obtain ⟨k,r,H,U,hs,f⟩ := e
  have g := h.sub k r
  obtain ⟨j,hj⟩ := g.phase
  refine ⟨k,r,H,U,j,hs,hj,?_⟩
  apply (f j hj.bit).mono
  intro x y he
  have lt : x < y := by
    have hx : V ≤ 2^k*x+r := he.2.2.1
    have hy : R*(2^k*x+r) ≤ 2^k*y+r := he.2.2.2.1
    have := mul_le_mul_of_nonneg_right hr (show 0 ≤ 2^k*x+r by omega)
    exact lt_of_mul_lt_mul_left (by omega) (show (0:ℤ) ≤ 2^k by positivity)
  exact ⟨he,lt,g.wrong hj lt he.1 he.2.1 he.2.2.2.2.2⟩

theorem flanks (h : Budget p M) (hk : 1 ≤ K) (hv : 1 ≤ V) (hr : 64 ≤ R) :
    FlankGrid K p V R ∨ FlankGrid K (rev p) V R :=
  (cylinder h hk hv hr).imp (fun e => e.flank h hv hr) (fun e => e.flank h.rev hv hr)

end Erdos195.Stack
