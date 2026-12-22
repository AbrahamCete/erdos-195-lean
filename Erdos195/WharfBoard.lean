import Erdos195.WharfVerdict

/-! # A dense rectangular board at every pair of independent rank cuts -/

namespace Erdos195.Wharf
open Finset Erdos195.RayMerge

variable {A B : Ray} {s t X Y U V H : Finset ℕ} {R : ℕ → ℕ → Prop}
    {r k n m l x y : ℕ} {b : Bool}

/-- The order on the whole board is uniform. In each row a small
exceptional set may still be needed for the long exterior arms. -/
structure Board (A B : Ray) (R : ℕ → ℕ → Prop) (s t U V H : Finset ℕ)
    (r k n l : ℕ) (X Y : Finset ℕ) (b : Bool) : Prop where
  rows : X ⊆ s
  cols : Y ⊆ t
  height : #X = k
  width : #Y = n
  orient : ∀ x ∈ X, ∀ y ∈ Y, Oriented R b x y
  pay : ∀ x ∈ X, ∃ E : Finset ℕ, #E ≤ l ∧ ∀ y ∈ Y, y ∉ E →
    Fresh s t U V H r x y ∧ Verdict A B b x y

def Deck (A B : Ray) (R : ℕ → ℕ → Prop) (s t U V H : Finset ℕ) (r k n : ℕ) :=
  ∃ X Y b, Board A B R s t U V H r k n (tax r (2*k) U V H) X Y b

theorem Rim.deck (a : Function.Injective A) (b : Function.Injective B)
    (p : RayMerge.Path A B R) (u : Early A s) (v : Early B t)
    (f : Rim s t X (2*k)) (l : 2*n ≤ #t) (d : 0 < k) (w : 2 ≤ r)
    (U V H : Finset ℕ) : Deck A B R s t U V H r k n := by
  obtain ⟨I,J,c,i,j,g,e,o⟩ := turn p f.1.card.ge l d
  refine ⟨I,J,c,i.trans f.1.sub,j,g,e,o,fun x z => ?_⟩
  obtain ⟨E,m,h⟩ := f.screen (i z) U V H r
  refine ⟨E,m,fun y q t => ?_⟩
  have B := h y (j q) t
  exact ⟨B,verdict a b p u v (f.1.sub (i z)) (j q) B w (o x z y q)⟩

/-- Neither a synchronized visit time nor comparable spatial diameters
are assumed. The masks U,V concern future sites and H forbids steps. -/
theorem board (a : Function.Injective A) (b : Function.Injective B)
    (p : RayMerge.Path A B R) (u : Early A s) (v : Early B t)
    (i : 2*k ≤ #s) (j : 2*k ≤ #t) (l : 2*n ≤ #s) (m : 2*n ≤ #t)
    (d : 0 < k) (w : 2 ≤ r) (U V H : Finset ℕ) :
    Deck A B R s t U V H r k n ∨ Deck B A (dual R) t s V U H r k n := by
  rcases rim i j (by omega) with ⟨_,f⟩|⟨_,f⟩
  · exact Or.inl (f.deck a b p u v m d w U V H)
  exact Or.inr (f.deck b a p.flip v u l d w V U H)

theorem pair (a : Function.Injective A) (b : Function.Injective B) (h : NoCross A B)
    (u : Early A s) (v : Early B t) (i : 2*k ≤ #s) (j : 2*k ≤ #t)
    (l : 2*n ≤ #s) (m : 2*n ≤ #t) (d : 0 < k) (w : 2 ≤ r) (U V H : Finset ℕ) :
    Deck A B (RayMerge.Demand A B) s t U V H r k n ∨
    Deck B A (dual (RayMerge.Demand A B)) t s V U H r k n :=
  board a b h.minimal u v i j l m d w U V H

end Erdos195.Wharf
