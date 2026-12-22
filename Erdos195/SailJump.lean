import Erdos195.SailPivot

/-!
# Paying at the moving endpoint

The long child supplies a jump only when the moving endpoint is in its
parity. Otherwise two units suffice; the stationary pivot pays nothing.
-/

namespace Erdos195.Sail
open Chord

variable {p : Ranking} {x y u L U r G Q : ℤ} {n : ℕ}

def Drop (L U r G Q : ℤ) (n : ℕ) (g a b : ℤ) :=
  (Pad L U r (margin G n) a b ∧ |b-a| ≤ G ∧ 2*|b-a| ≤ n*Q+2) ∨
    (Pad L U r (margin G (n+1)) a b ∧ |b-a| < g)

theorem Drop.swap {g : ℤ} (h : Drop L U r G Q n g x y) : Drop L U r G Q n g y x := by
  unfold Drop;rw [abs_sub_comm x y]
  exact h.imp (fun ⟨a,b⟩ => ⟨a.swap,b⟩) (fun ⟨a,b⟩ => ⟨a.swap,b⟩)

theorem Drop.apply {g : ℤ} (h : Drop L U r G Q n g x y) (ih : Run p L U r Q G n)
    (sh : Shorter p L U r G (n+1) g) (ho : (y-x)%2 = 1) (hf : Fast p 1 x) : p x < p y := by
  rcases h with ⟨w,a,b⟩|⟨w,a⟩
  · exact ih x y w ho a b hf
  · exact sh x y w ho a hf

private theorem move (h : Pad L U r (margin G (n+1)) u y)
    (hx : |x-u| ≤ 2*G) (he : x%2 = u%2)
    (hq : 1 ≤ Q) (ho : (y-x)%2 = 1) (hl : 1 < |y-x|) (hg : |y-x| ≤ G)
    (hb : 2*|y-x| ≤ (n+1)*Q+2) :
    ∃ m : ℤ, m%2 = 1 ∧ |m| ≤ Q ∧ (x%2 = r ∨ |m| ≤ 1) ∧
      Drop L U r G Q n |y-x| (x+2*m) y := by
  by_cases e : x%2 = r
  · obtain ⟨m,hm,hu,ha,hs,hd⟩ := hop hq hl ho hb
    refine ⟨m,hm,hu,.inl e,.inl ⟨h.spend ?_ ?_ (by omega) rfl,?_⟩⟩
    · have := abs_le.mp hx
      have := abs_le.mp ha
      apply abs_le.mpr;omega
    · rw [sub_self,abs_zero];omega
    · rw [show y-(x+2*m)=y-x-2*m by omega]
      exact ⟨hs.trans hg,hd⟩
  obtain ⟨m,hm,hu,ha⟩ := shift hl
  refine ⟨m,hm,hu.trans hq,.inr hu,.inr ⟨⟨fun h => False.elim (e (by omega)),h.2⟩,?_⟩⟩
  rwa [show y-(x+2*m)=y-x-2*m by omega]

/-- At the moved endpoint we get both the comparison at scale two
and conservation of the phase at scale one. -/
theorem jump (hp : Function.Injective p) (f : Flat p L U 2) (c : Pilot p L U r Q)
    (hr : 0 ≤ r ∧ r < 2) (h : Pad L U r (margin G (n+1)) u y)
    (hx : |x-u| ≤ 2*G) (he : x%2 = u%2) (ix : Band L U x)
    (hq : 1 ≤ Q) (ho : (y-x)%2 = 1) (hl : 1 < |y-x|) (hg : |y-x| ≤ G)
    (hb : 2*|y-x| ≤ (n+1)*Q+2) :
    ∃ a : ℤ, (y-a)%2 = 1 ∧ Drop L U r G Q n |y-x| a y ∧
      (Fast p 1 a ↔ Fast p 1 x) ∧
      (Fast p 2 x → p x < p a) ∧ (¬ Fast p 2 x → p a < p x) := by
  obtain ⟨m,hm,hu,hc,hd⟩ := move h hx he hq ho hl hg hb
  have ha : (y-(x+2*m))%2 = 1 := by omega
  have it : Band L U (x+2*m) := by
    rcases hd with ⟨a,b,_⟩|⟨a,b⟩
    · exact a.near hr ha b (margin_big (by omega) n)
    · exact a.near hr ha (b.le.trans hg) (margin_big (by omega) (n+1))
  refine ⟨x+2*m,ha,hd,f.preserve (by decide : (0:ℤ)<1) Beacon.one (by decide) ix it
    (show x+2*m=x+2*1*m by ring),?_,?_⟩
  · rcases hc with e|e
    · exact c _ _ m ix it e rfl hm hu
    exact f.unit hp (by decide : (0:ℤ)<2) Beacon.two le_rfl _ _ m ix it rfl hm e
  intro hn
  have ht := (f.toggle (by decide : (0:ℤ)<2) Beacon.two le_rfl ix it
    (show x+2*m=x+2*m by rfl) hm).mpr hn
  rcases hc with e|e
  · exact c _ _ (-m) it ix (by omega) (by ring) (by omega) (by rwa [abs_neg]) ht
  exact f.unit hp (by decide : (0:ℤ)<2) Beacon.two le_rfl _ _ (-m) it ix
    (by ring) (by omega) (by rwa [abs_neg]) ht

end Erdos195.Sail
