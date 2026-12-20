import Erdos195.Program
import Erdos195.Thin

/-! # A single enumeration with the requested gap schedule on both sets -/

namespace Erdos195.Thin

open Island Ray

/-- In fact the separation beats every constant multiple eventually. -/
def Wide (G : ℕ → ℕ) (S : Set ℤ) := ∀ D : ℕ, ∃ R : ℕ,
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R ≤ x.natAbs → D*(G x.natAbs+1) ≤ (x-y).natAbs

def Gaps (G : ℕ → ℕ) (S : Set ℤ) := ∀ x ∈ S, ∀ y ∈ S,
  x ≠ y → G x.natAbs ≤ (x-y).natAbs

def Tracks (G : ℕ → ℕ) (p : Plan) := ∀ i, Coding.Fine G (p.clock i)

variable {G g : ℕ → ℕ} {S T : Set ℤ} {p : Plan} {i j h l : ℕ}
    {r : Bool} {x y : ℤ}

theorem Band.reach (hx : Band p i h r x) : x.natAbs ≤ 100*p.limit i :=
  hx.upper.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hx.high)))

theorem Band.cost (hx : Band p i h r x) (ht : Tracks G p) (hg : Monotone G) :
    2*((p.K i+1)*(G x.natAbs+1)) ≤ x.natAbs := by
  obtain ⟨a,b,hn,ha,hb,hs⟩ := hx.live
  obtain ⟨k,s⟩ := split_exists hn
  have hh : 1024*((p.K i+1)*(G (100*scale (p.H i a))+1)) ≤ 2^k :=
    ht i s (ha.trans hb.symm)
  rw [ha] at hh
  have hd : 2^k ≤ (b-a).natAbs := le_of_not_gt (fun hl => lt_irrefl k (s.symm.low hl))
  have hl := hx.lower
  have := Nat.mul_le_mul_left (p.K i+1) (Nat.add_le_add_right (hg hx.upper) 1)
  omega

theorem Band.separated (hx : Band p i h r x) (hy : Band p j l r y)
    (ht : Tracks G p) (hg : Monotone G) (hne : x ≠ y) :
    (p.K i+1)*(G x.natAbs+1) ≤ (x-y).natAbs := by
  by_cases he : h = l
  · subst l
    obtain rfl := hx.stage_unique hy
    obtain ⟨k,a,b,s,ha,hb,hd⟩ := hx.paired hy hne
    have hh : 1024*((p.K i+1)*(G (100*scale (p.H i a))+1)) ≤ 2^k :=
      ht i s (ha.trans hb.symm)
    rw [ha] at hh
    have := Nat.mul_le_mul_left (p.K i+1) (Nat.add_le_add_right (hg hx.upper) 1)
    omega
  · have := hx.far hy he
    have := hx.cost ht hg
    omega

theorem Tracks.gaps (ht : Tracks G p) (hg : Monotone G) (r : Bool) :
    Gaps G (marks p r) := by
  rintro x ⟨i,h,hx⟩ y ⟨j,l,hy⟩ hne
  have := hx.separated hy ht hg hne
  exact le_trans (Nat.le_succ _) ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans this)

theorem Tracks.wide (ht : Tracks G p) (hg : Monotone G) (r : Bool) :
    Wide G (marks p r) := by
  intro D
  refine ⟨p.K D,?_⟩
  rintro x ⟨i,h,hx⟩ y ⟨j,l,hy⟩ hne hD
  have hi : D ≤ i := by
    by_contra! h
    have := p.inc.monotone (show i+1 ≤ D from h)
    have := p.jump i
    have := hx.reach
    omega
  exact (Nat.mul_le_mul_right _ (hi.trans (p.inc.id_le i) |>.trans (Nat.le_succ _))).trans
    (hx.separated hy ht hg hne)

theorem Wide.subset (h : Wide G S) (ht : T ⊆ S) : Wide G T := by
  intro D
  obtain ⟨R,hR⟩ := h D
  exact ⟨R,fun x hx y hy => hR x (ht hx) y (ht hy)⟩

theorem Gaps.subset (h : Gaps G S) (ht : T ⊆ S) : Gaps G T :=
  fun x hx y hy => h x (ht hx) y (ht hy)

theorem Plan.Realizes.marks {f : ℕ ≃ ℤ} (hf : p.Realizes f) :
    ends f ⊆ Thin.marks p false ∧ steps f ⊆ Thin.marks p true := by
  constructor
  · rintro x ⟨a,b,hw,hx⟩
    have ht := (hf.passage hw).endpoints
    simp only [← orient_last,orient_twice] at ht
    rcases hx with rfl | rfl
    · exact ht.1
    · exact ht.2
  · rintro x ⟨a,b,hw,hx⟩
    have ht := (hf.passage hw).differences
    simp only [orient_twice] at ht
    rcases hx with rfl | rfl
    · exact ht.1
    · exact ht.2

private def schedule (T : ℕ) (g : ℕ → ℕ) (P : ∀ K, Device K) : ℕ → ℕ
  | 0 => 100+T
  | i+1 => let k := schedule T g P i
           let V := scale (P k).cost
           k + 1 + 10000*V + g (100*V)

theorem plans (hg : Monotone G) (hG : Capacity G) (T : ℕ) (g : ℕ → ℕ) :
    ∃ p : Plan, Tracks G p ∧ T < p.K 0 ∧
      ∀ i, 100*p.limit i + g (100*p.limit i) < p.K (i+1) := by
  choose P hP using Coding.devices hg hG
  let p : Plan := {
    K := schedule T g P
    big := by
      intro i
      induction i with
      | zero => rw [schedule]; omega
      | succ i ih => rw [schedule]; omega
    clock := fun _ => P _
    next := by
      intro i
      conv => rhs; rw [schedule]
      omega }
  refine ⟨p,fun _ => hP _,?_,?_⟩
  · change T < 100+T
    omega
  · intro i
    change 100*scale (P (schedule T g P i)).cost + g (100*scale (P (schedule T g P i)).cost)
      < schedule T g P (i+1)
    conv => rhs; rw [schedule]
    omega

end Erdos195.Thin
