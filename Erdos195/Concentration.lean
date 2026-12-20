import Erdos195.ForkBarrier

/-!
# Concentration beyond a one-ray fan

Low representatives modulo 32 confine all sufficiently large elements to
one parity. Low representatives modulo 64 confine them to one class mod 4.
-/

namespace Erdos195.Packets.Fan

variable {e : Preference} {S : Set ℤ} {T x y a b r j : ℤ}

def Part (j : ℤ) (S : Set ℤ) := {x : ℤ | 2*x + j ∈ S}

theorem finite_part (hf : S.Finite) (j : ℤ) : (Part j S).Finite :=
  Set.Finite.preimage (f := fun x => 2*x + j) (fun x _ y _ he => by
    change 2*x+j = 2*y+j at he
    omega) hf

theorem Law.part (h : Law e S) (hj : 0 ≤ j) (hj' : j < 2) :
    Law (sub e j) (Part j S) := by
  intro a ha b hb hl he
  have hu := h (2*a+j) ha (2*b+j) hb (by omega)
    ((child_lt e hj hj' a b).mpr he)
  rw [show 2*(2*b+j)-(2*a+j) = 2*(2*b-a)+j by ring,
      show 3*(2*b+j)-2*(2*a+j) = 2*(3*b-2*a)+j by ring] at hu
  exact hu

theorem no_trigger (hf : S.Finite) (h : Law e S) (ht : Trigger e S T) : False := by
  obtain ⟨x,hx,_⟩ := ht.2
  obtain ⟨B,_,_,_,hm⟩ := top (W := fun _ => True) hf hx trivial
  obtain ⟨y,hy,hB⟩ := escape hf h ht B.natAbs
  have := hm _ hy trivial
  omega

def Net (m : ℤ) (S : Set ℤ) (T : ℤ) : Prop :=
  ∀ r : ℤ, ∃ a ∈ S, 0 ≤ a ∧ a ≤ T ∧ a%m = r%m

/-- A high slow point would produce a trigger in the fast child. -/
theorem fast (hf : S.Finite) (h : Law e S) (hl : Net 32 S T)
    (hb : b ∈ S) (hb' : 2*T < b) : b%2 = F e := by
  by_contra hs
  have ht := F_bound e
  have hlo : Low S T := by
    intro r
    obtain ⟨x,hx,hx₀,hxT,hxr⟩ := hl r
    exact ⟨_,hx,hx₀,hxT,by omega⟩
  have hlf : Low (Child e S) (T/2) := by
    intro r
    obtain ⟨x,hx,hx₀,hxT,hxr⟩ := hl (2*r+F e)
    refine ⟨x/2,?_,by omega,by omega,by omega⟩
    change 2*(x/2)+F e ∈ S
    rwa [show 2*(x/2)+F e = x by omega]
  apply no_trigger (finite_child hf e) h.child (T := T/2)
  obtain ⟨r,hr⟩ := late_exists (sub e (F e))
  obtain ⟨y,hy,hyr,hyb⟩ := outrun hf hlo h hb hb' (at_zero (x := 2*r+F e) (by omega) hs)
  obtain ⟨_,_,hlo',hup,_⟩ := hl 0
  refine ⟨hlf,y/2,?_,?_,by omega⟩
  · change 2*(y/2)+F e ∈ S
    rwa [show 2*(y/2)+F e = y by omega]
  · obtain ⟨hr₁,hr₂⟩ := hr
    unfold Late
    rw [show y/2%2 = r%2 by omega]
    exact ⟨hr₁,by omega⟩

theorem same_four (hf : S.Finite) (h : Law e S) (hl : Net 64 S T)
    (hx : x ∈ S) (hy : y ∈ S) (hx' : 2*T+1 < x) (hy' : 2*T+1 < y) :
    x%4 = y%4 := by
  have h₁ : Net 32 S T := by
    intro r
    obtain ⟨a,ha,ha₀,haT,har⟩ := hl r
    exact ⟨_,ha,ha₀,haT,by omega⟩
  have h₂ : Net 32 (Child e S) (T/2) := by
    intro r
    obtain ⟨a,ha,ha₀,haT,har⟩ := hl (2*r+F e)
    have := F_bound e
    refine ⟨a/2,?_,by omega,by omega,by omega⟩
    change 2*(a/2)+F e ∈ S
    rwa [show 2*(a/2)+F e = a by omega]
  have hp (z) (hz : z ∈ S) (hz' : 2*T+1 < z) :
      z%2 = F e ∧ z/2%2 = F (sub e (F e)) := by
    have hc := fast hf h h₁ hz (by omega)
    refine ⟨hc,fast (finite_child hf e) h.child h₂ ?_ (by omega)⟩
    change 2*(z/2)+F e ∈ S
    rwa [show 2*(z/2)+F e = z by omega]
  have := hp x hx hx'
  have := hp y hy hy'
  omega

end Erdos195.Packets.Fan
