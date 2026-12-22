import Erdos195.AtollExtend

/-! # Visiting every odd lattice infinitely often -/

namespace Erdos195.Atoll
open Reef Filter

structure Job where
  r : ℤ
  d : ℤ
  pos : 0 < d
  odd : Odd d

theorem schedule : ∃ f : ℕ → Job, ∀ b : Job, ∀ m : ℕ, ∃ n ≥ m, f n = b := by
  let _ : Nonempty Job := ⟨0,1,by decide,by decide⟩
  let _ : Countable Job := Function.Injective.countable (f := fun b : Job => (b.r,b.d)) (by
    rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ h;simp at h;obtain ⟨rfl,rfl⟩ := h;rfl)
  obtain ⟨g,hg⟩ := exists_surjective_nat Job
  refine ⟨fun n => g n.unpair.1,fun b m => ?_⟩
  obtain ⟨i,rfl⟩ := hg b
  exact ⟨Nat.pair i m,Nat.right_le_pair _ _,by simp⟩

def width (n : ℕ) := 6*(n+1)

def charge : ℕ → ℕ
  | 0 => 0
  | n+1 => charge n + 416*width n

structure Leg (ρ : ℕ → ℕ) (n : ℕ) where
  len : ℕ
  col : ℤ
  early : n ≤ len
  paid : ∀ j ≥ len, charge (n+1) ≤ ρ j ∧ (n+1)*charge (n+1) ≤ j

variable {ρ : ℕ → ℕ} {n : ℕ} {p : Ranking}

theorem budget (hρ : Tendsto ρ atTop atTop) (n : ℕ) :
    ∃ L ≥ n, ∀ j ≥ L, charge (n+1) ≤ ρ j ∧ (n+1)*charge (n+1) ≤ j := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp (tendsto_atTop.mp hρ (charge (n+1)))
  exact ⟨max (max a n) ((n+1)*charge (n+1)),by omega,fun j hj => ⟨ha j (by omega),by omega⟩⟩

def Link (s : Script) (p : Ranking) (b : Job) (v : Leg ρ n) (w : Leg ρ (n+1)) :=
  v.len < w.len ∧ (2:ℤ)^v.len ∣ w.col-v.col ∧
  Band s w.col v.len w.len (n+1) (416*width n) ∧
  ∃ y z, w.col=b.r+b.d*y ∧ |z| ≤ colors ∧ z%2=1 ∧ Hit p (width n) b.r b.d z n w.len y

theorem next (s : Script) (hρ : Tendsto ρ atTop atTop) (hp : Function.Injective p)
    (h4 : FourFree p) (b : Job) (v : Leg ρ n) : ∃ w, Link s p b v w := by
  obtain ⟨J,hJ,hb⟩ := budget hρ (n+1)
  obtain ⟨j,y,z,hj,he,hz,ho,hs,hh⟩ := extend s (show 6 ≤ width n by unfold width;omega)
    (le_refl (6*(n+1))) hp h4 b.r b.pos b.odd v.len v.col J n
  exact ⟨⟨j,b.r+b.d*y,by omega,fun i hi => hb i (by omega)⟩,
    by change v.len < j;omega,he,hs,y,z,rfl,hz,ho,hh⟩

structure Voyage (s : Script) (p : Ranking) (ρ : ℕ → ℕ) where
  V : ∀ n : ℕ, Leg ρ n
  job : ℕ → Job
  covers : ∀ b : Job, ∀ m : ℕ, ∃ n ≥ m, job n = b
  link : ∀ n, Link s p (job n) (V n) (V (n+1))

theorem voyage (s : Script) (hρ : Tendsto ρ atTop atTop) (hp : Function.Injective p)
    (h4 : FourFree p) : Nonempty (Voyage s p ρ) := by
  obtain ⟨f,hf⟩ := schedule
  obtain ⟨L,hL,hb⟩ := budget hρ 0
  choose g hg using fun (i : ℕ) (v : Leg ρ i) => next s hρ hp h4 (f i) v
  let V : ∀ i, Leg ρ i := Nat.rec (motive := Leg ρ) ⟨L,0,hL,hb⟩ g
  exact ⟨V,f,hf,fun n => hg n (V n)⟩

end Erdos195.Atoll
