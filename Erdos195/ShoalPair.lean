import Erdos195.ShoalPull

/-! # The common-step obstruction for arbitrary pairs of clean rays -/

namespace Erdos195.Shoal
open Surge RayMerge

/-- All dyadic refinements of one cylinder, with the same positive
odd factor. H takes the anchor, modulus and factor, in that order. -/
def Zone (H : ℤ → ℤ → ℤ → Prop) (C r d : ℤ) :=
  ∃ (z a : ℤ) (i : ℕ), 0 < z ∧ z ≤ C ∧ z%2 = 1 ∧ d ∣ a-r ∧
    ∀ (c : ℤ) (j : ℕ), d*2^i ∣ c-a → H c (d*2^i*2^j) z

variable {J Q R b h : ℕ} {u V F Γ : ℕ → ℕ} {A B : Ray}

theorem Zone.imp {G H : ℤ → ℤ → ℤ → Prop} {C r d : ℤ}
    (t : Zone G C r d) (hd : 0 < d)
    (h : ∀ a e z, 0 < e → z%2 = 1 → G a e z → H a e z) : Zone H C r d := by
  obtain ⟨z,a,i,hz,hb,ho,ha,hh⟩ := t
  exact ⟨z,a,i,hz,hb,ho,ha,fun c j hc => h _ _ _ (by positivity) ho (hh c j hc)⟩

theorem Uniform.pair {C : ℤ} (w : Uniform Γ V C) (hg : Gentle V) (hw : Monotone Γ)
    (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : RayMerge.Clean A) (cb : RayMerge.Clean B) (nc : NoCross A B)
    (r d : ℤ) (hd : 0 < d) :
    Zone (Fleet (clock A) Γ V) C r d ∨
    Zone (Fleet (clock B) Γ V) C (-1-r) d := by
  obtain ⟨p,hp,h4,ht⟩ := (merge_iff ha hb).mpr ⟨ca,cb,nc⟩
  obtain ⟨z,a,i,hz,ho,he,hh⟩ := w.cylinder hg hw hp h4 r d hd
  rcases lt_or_gt_of_ne (show z ≠ 0 by omega) with hn|hn
  · refine .inr ⟨-z,-1-a,i,by omega,by rwa [abs_of_neg hn] at hz,by omega,?_,?_⟩
    · rw [show -1-a-(-1-r)= -(a-r) by ring];exact dvd_neg.mpr he
    intro c j hc
    have h' := hh (-1-c) j (by
      rw [show -1-c-a= -(c-(-1-a)) by ring];exact dvd_neg.mpr hc)
    have h₁ := h'.west hb hg (by positivity) hn ht.2
    rwa [show -1-(-1-c)=c by ring] at h₁
  exact .inl ⟨z,a,i,hn,by rwa [abs_of_pos hn] at hz,ho,he,fun c j hc =>
    (hh c j hc).east ha hg (by positivity) hn ht.1⟩

theorem Mint.pair (v : Mint J Q R b h u F Γ) (hs : Slow Γ J)
    (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : RayMerge.Clean A) (cb : RayMerge.Clean B) (nc : NoCross A B)
    (r d : ℤ) (hd : 0 < d) :
    Zone (Fleet (clock A) Γ (aperture J F)) (2^h) r d ∨
    Zone (Fleet (clock B) Γ (aperture J F)) (2^h) (-1-r) d := by
  exact Uniform.pair (Γ := Γ) (V := aperture J F) (C := 2^h)
    (fun _ => v.lattice hs) v.road.gentle hs.mono ha hb ca cb nc r d hd

def Test (H : Ray → ℤ → ℤ → ℤ → Prop) (C : ℤ) :=
  ∀ {A B : Ray}, Function.Injective A → Function.Injective B →
    RayMerge.Clean A → RayMerge.Clean B → NoCross A B →
    ∀ r d : ℤ, 0 < d → Zone (H A) C r d ∨ Zone (H B) C (-1-r) d

theorem pair (K : ℕ) (hk : 0 < K) :
    ∃ C : ℤ, 0 < C ∧ Test (fun A => RichAt (clock A) K) C := by
  obtain ⟨J,Q,R,hr,hs,w⟩ := log_schedule hk
  obtain ⟨b,h,⟨v⟩⟩ := w.mint
  refine ⟨2^h,by positivity,?_⟩
  intro A B ha hb ca cb nc r d hd
  exact (v.pair hs ha hb ca cb nc r d hd).imp
    (fun t => t.imp hd fun _ _ _ _ _ f => f.rich hr hk)
    (fun t => t.imp hd fun _ _ _ _ _ f => f.rich hr hk)

theorem power_pair (c d m : ℕ) (hd : d < c) (hm : 2 ≤ m) :
    ∃ C : ℤ, 0 < C ∧ Test (fun A => Broad (clock A) c d m) C := by
  obtain ⟨J,Q,R,A',s⟩ := power_setup hd hm
  obtain ⟨b,h,⟨v⟩⟩ := s.road.mint
  refine ⟨2^h,by positivity,?_⟩
  intro A B ha hb ca cb nc r D hD
  exact (v.pair s.slow ha hb ca cb nc r D hD).imp
    (fun t => t.imp hD fun _ _ _ he ho f => f.broad s he ho)
    (fun t => t.imp hD fun _ _ _ he ho f => f.broad s he ho)

theorem Test.rectangle {H : Ray → ℤ → ℤ → ℤ → Prop} {C r d : ℤ}
    (q : Test H C) (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : RayMerge.Clean A) (cb : RayMerge.Clean B)
    (hd : 0 < d) (ea : ¬Zone (H A) C r d) (eb : ¬Zone (H B) C (-1-r) d) :
    ∃ x x' y y', A x ≤ A x' ∧ B y ≤ B y' ∧ Ahead A B x' y ∧ Ahead B A y' x := by
  by_contra! h
  have nc : NoCross A B := h
  exact eb ((q ha hb ca cb nc _ _ hd).resolve_left ea)

end Erdos195.Shoal
