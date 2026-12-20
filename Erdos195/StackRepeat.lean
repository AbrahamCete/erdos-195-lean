import Erdos195.StackRange

/-! # A renewable pair of classes with a common shell -/

namespace Erdos195.Stack.Tower

variable {V R H U T j t i z D E : ℤ} {K s m L w n : ℕ} {v : Tower K V R}

private theorem resupply (h : ((v.down (1-i)).down z).High n H U (w+3) m) :
    v.Pair n (w+4) m H U i (2*z+(1-i)) := by
  refine ⟨by omega,?_⟩
  intro l _ _
  apply (h (2^(w+2)*l)).map (fun a => 2*(2*a+z)+(1-i))
  · rintro a ⟨ha,hu,b,hb⟩
    exact ⟨ha,hu,b,by rw [hb]; ring⟩
  · intro a b _ _ he
    omega

private theorem seed (c : Kit K s m L V R) (hk : w+5 ≤ L) (lo : v.Low n T (w+4) m)
    (hf : v.Floor n T) (h : v.High n H U (w+4) m) (large : R*T ≤ H)
    (hs : Narrow R H U) (pack : v.Low n (2*E) (w+5) m) (ht : T < 2*E)
    (span : Order R E (2^(w+2)*(H-T)+T) (2^(w+2)*U)) :
    ∃ i u, v.Phase n (w+4) m (2*E) (2*(2^(w+2)*(H-T)+T)-2*E) (2*(2^(w+2)*U)) i u := by
  obtain ⟨a,ha,fa⟩ := v.base span.next
  let Z := v.down (1-a)
  obtain ⟨b,hb,fb⟩ := Z.base span.narrow
  let Y := Z.down (1-b)
  have ya : Y.Low n T (w+2) m :=
    Net.down (Net.down lo (1-a)) (1-b)
  have yb : Y.High n H U (w+2) m := Net.down (Net.down h (1-a)) (1-b)
  have far := multiply c (show w+2 ≤ L by omega) ya yb ((hf.down _).down _) large hs
  have zone : Supply (14*m) (fun x => Z.p x < n ∧ x%2 ≠ b ∧
      Shell (2^(w+2)*(H-T)+T) (2^(w+2)*U) (Z.u x)) := by
    apply far.map (fun x => 2*x+(1-b))
    · exact fun _ hx => ⟨hx.1,by omega,hx.2⟩
    · intro x y _ _ he
      omega
  have clean : Z.Low n (2*E) (w+4) m := Net.down pack (1-a)
  obtain ⟨S,hs',pass⟩ := clean.rich c (show w+4 ≤ L by omega) fb
  have := c.pos
  obtain ⟨x,⟨hx,hz,hu⟩,hn⟩ := zone.pick (by omega : m < 14*m) hs'
  have floor := hf.weaken ht.le
  have seed' := (pass x hn).images hb hu.1 hu.2 c.start
    (returns c (floor.down (1-a)) hx hu hz (span.large.trans hu.1))
  exact ⟨a,_,pack,floor,span.next,span.scale,ha,fa,resupply seed'⟩

namespace Phase

theorem advance (f : v.Phase n (w+4) m T H U j t)
    (c : Kit K s m L V R) (hk : w+5 ≤ L) (hr : R ≤ (2:ℤ)^w) :
    T < 2*U ∧ ∃ P Q i u, (v.down j).Phase n (w+4) m (2*U) P Q i u := by
  obtain ⟨B,hb,far⟩ := f.lift c hk
  have ht := c.start.trans (Low.scale f.low c.pos)
  have h₀ := f.large
  have h₁ := hb.1
  have h₂ := hb.2
  have := mul_le_mul_of_nonneg_right c.big (show 0 ≤ T by omega)
  have hs := narrow c.big ht (h₀.trans h₁)
  have span := predict c hr ht h₀ f.span hb
  unfold front back at span
  rw [show 2*B-2*T = 2*B-T-T by omega] at span
  have pack := f.renew c (by omega)
  have lo : (v.down j).Low n T (w+4) m := Net.down f.low j
  refine ⟨by omega,?_⟩
  exact ⟨_,_,seed c hk lo (f.floor.down j) far (by omega) hs pack (by omega) span⟩

end Phase
end Erdos195.Stack.Tower
