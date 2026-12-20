import Erdos195.Join

/-!
# Absorbing the earlier stages

Cofinality for unmarked packets implies cofinality with any finite
set of prescribed earlier entries, even if a prescribed finite initial
binary tree must be used. This step avoids any compatibility assumption
between the finite witnesses at different sizes.
-/

namespace Erdos195.Packets

open Ray

def single : Data where
  S := {0}
  r := fun _ => 0
  e := fun _ _ => 0
  cap := 1
  bounded := by simp
  inj := by intro x hx y hy _; simp_all

theorem single_packet : Packet single := by
  intro a _ b _ h
  exact False.elim (lt_irrefl _ h)

theorem single_service (j : ℤ) (hj : j = -1 ∨ j = 0) : Service single {j} := by
  intro a ha b hb hn _ _
  have : a = j := ha
  have hb' : b = 0 := hb
  have ha' : a = -1 := by omega
  rw [ha',hb']
  refine .inr (.inr ⟨by simp [single],by simp [single],.inr (.inr ⟨by decide,by decide,?_⟩)⟩)
  exact (root_lt _ (by decide)).mpr (by decide)

theorem Service.mono {p : Data} {A B : Set ℤ} (h : Service p A) (hs : B ⊆ A) :
    Service p B := fun a ha => h a (hs ha)

theorem Cofinal.solo (H : Cofinal) (j : ℤ) (hj : j = -1 ∨ j = 0) (n : ℕ) :
    ∃ p, Covers p n ∧ Packet p ∧ Service p {j} := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · exact ⟨single,fun x hx hx' => show x = 0 by omega, single_packet, single_service j hj⟩
    let m := (n+1)/2
    have hm : m < n := by unfold m; omega
    obtain ⟨s,hs,hs',hs''⟩ := ih m hm
    obtain ⟨t,ht,ht'⟩ := H (n+2*s.cap+3)
    let q : Preference := fun _ _ => 1 - j%2
    let C := fun i : ℤ => if i = j%2 then s else t
    have hsh : Shadows q C 1 := by
      intro b hb hslow x hfast hx hx'
      simp only [Fast, q] at hslow hfast
      have h₁ : b%2 = j%2 := by omega
      have h₂ : x%2 ≠ j%2 := by omega
      change b/2 ∈ (C (b%2)).S at hb
      change x/2 ∈ (C (x%2)).S
      simp only [C, ite_eq_left h₁] at hb
      simp only [C, ite_eq_right h₂]
      have := s.bounded _ hb
      apply ht <;> omega
    refine ⟨join q C,?_,join_packet hsh ?_,join_service hsh ?_ ?_⟩
    · intro x hx hx'
      change x/2 ∈ (C (x%2)).S
      unfold C
      split
      · apply hs
        · omega
        · unfold m; omega
      · apply ht <;> omega
    · intro i _ _
      unfold C
      split
      · exact hs'
      · exact ht'
    · intro a ha
      have : a = j := ha
      omega
    · intro i hi hi'
      unfold C
      split
      · apply hs''.mono
        intro a ha
        change 2*a+i = j at ha
        exact show a = j by omega
      · intro a ha
        change 2*a+i = j at ha
        omega

def central (k : ℕ) : Set ℤ := {x | -(2:ℤ)^k ≤ x ∧ x < 2^k}

theorem Cofinal.central_base (H : Cofinal) (n : ℕ) :
    ∃ p, Covers p n ∧ Packet p ∧ Service p (central 0) := by
  let q : Preference := fun _ _ => 0
  obtain ⟨C,hc,hs,h⟩ := choose_children q n 1
    (fun j p => Packet p ∧ Service p {-j}) (fun j hj hj' => H.solo (-j) (by omega))
  refine ⟨_,hc,join_packet hs (fun j hj hj' => (h j hj hj').1),join_service hs ?_ ?_⟩
  · intro a ha
    simpa [central] using (show -(2:ℤ)^0 ≤ a from ha.1)
  · intro j hj hj'
    apply (h j hj hj').2.mono
    intro x hx
    change -(2:ℤ)^0 ≤ 2*x+j ∧ 2*x+j < 2^0 at hx
    rw [pow_zero] at hx
    exact show x = -j by omega

theorem Cofinal.align (H : Cofinal) (k : ℕ) (q : Preference) (n : ℕ) :
    ∃ p, Covers p n ∧ Packet p ∧ Service p (central k) ∧ Aligned p q k := by
  induction k generalizing q n with
  | zero =>
    obtain ⟨p,hc,hp,hs⟩ := H.central_base n
    exact ⟨_,hc,hp,hs,⟨fun _ h => by omega, fun h => by omega⟩⟩
  | succ k ih =>
    obtain ⟨C,hc,hs,h⟩ := choose_children q n (2^(k+1))
      (fun j p => Packet p ∧ Service p (central k) ∧ Aligned p (sub q j) k)
      (fun j _ _ => ih (sub q j))
    refine ⟨_,hc,join_packet hs (fun j hj hj' => (h j hj hj').1),
      join_service hs ?_ ?_,join_aligned (fun j hj hj' => (h j hj hj').2.2)⟩
    · intro a ha
      push_cast
      exact ha.1
    · intro j hj hj'
      apply (h j hj hj').2.1.mono
      intro x hx
      change -(2:ℤ)^(k+1) ≤ 2*x+j ∧ 2*x+j < 2^(k+1) at hx
      rw [pow_succ] at hx
      exact ⟨by omega,by omega⟩

end Erdos195.Packets
