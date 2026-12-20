import Erdos195.Carriers

/-! # An early cohort of reflecting centres and two later cohorts -/

namespace Erdos195.Torrent

open Finset

variable {p : Ranking} {t a b n : ℕ} {Q : ℤ → Prop}

theorem Few.at_time (hp : Function.Injective p) (t : ℕ) :
    Few 1 (fun x => p x = t) := by
  rintro ⟨A,ha,hA⟩
  have hc : A.card ≤ 1 := card_le_one.mpr (fun x hx y hy => hp ((hA x hx).trans (hA y hy).symm))
  omega

theorem Many.before (h : Many n Q) (hp : Function.Injective p) (hn : a+b+1 ≤ n) :
    ∃ t, Many a (fun x => Q x ∧ p x < t) ∧ Many b (fun x => Q x ∧ t ≤ p x) := by
  classical
  have ex : ∃ t, Many a (fun x => Q x ∧ p x ≤ t) := by
    obtain ⟨A,ha,hA⟩ := h
    exact ⟨A.sup p,A,by omega,fun x hx => ⟨hA x hx,le_sup hx⟩⟩
  let t := Nat.find ex
  have he : Many a (fun x => Q x ∧ p x ≤ t) := Nat.find_spec ex
  have hf : Few a (fun x => Q x ∧ p x < t) := by
    intro hs
    obtain ⟨x,_,hx⟩ := hs.sample (Nat.succ_pos _)
    apply Nat.find_min ex (show t-1 < Nat.find ex by change t-1 < t; omega)
    exact (hs.weaken (Nat.le_succ a)).mono (fun y hy => ⟨hy.1,by omega⟩)
  have hrem : Many (b+1) (fun x => Q x ∧ t ≤ p x) :=
    h.drop hf (by omega) (fun x hx h => ⟨hx,le_of_not_gt (fun h' => h ⟨hx,h'⟩)⟩)
  refine ⟨t+1,he.mono (fun x hx => ⟨hx.1,Nat.lt_succ_iff.mpr hx.2⟩),?_⟩
  exact hrem.drop (Few.at_time hp t) (by omega) (fun _ hx h => ⟨hx.1,by omega⟩)

namespace Scene

variable {v : Scene} {f g r : ℤ} {T L D s u : ℕ}

def Early (v : Scene) (f g : ℤ) (t T L D s : ℕ) := ∀ r : ℤ, Angle f g r →
  Many (50000*v.P) (fun b => v.Post f g t T L D b ∧ b%32 = r%32 ∧ v.p b < s)

structure Slots (v : Scene) (f g : ℤ) (t T L D s u : ℕ) (r : ℤ) : Prop where
  early : v.Early f g t T L D s
  mid : Many (4096*v.P) (fun b => v.Post f g t T L D b ∧
    b%32 = r%32 ∧ s ≤ v.p b ∧ v.p b < u)
  last : Many (4096*v.P) (fun b => v.Post f g t T L D b ∧ b%32 = r%32 ∧ u ≤ v.p b)

theorem Gear.slots (E : v.Gear f g t T L D) : ∃ s u r, v.Slots f g t T L D s u r := by
  classical
  have hP := v.pos
  have ex : ∃ s, v.Early f g t T L D s := by
    refine ⟨v.n,?_⟩
    intro r hr
    exact ((E.posts r hr).weaken (by omega)).mono (fun _ hx => ⟨hx.1,hx.2,hx.1.old⟩)
  let s := Nat.find ex
  have hs : v.Early f g t T L D s := Nat.find_spec ex
  have hs' : 0 < s := by
    have := E.fast.bit
    have := E.inner.bit
    obtain ⟨b,_,_,hb⟩ := (hs (2*g+1-f) (by unfold Angle; omega)).sample (by omega)
    omega
  have hbad : ¬ v.Early f g t T L D (s-1) :=
    Nat.find_min ex (show s-1 < Nat.find ex by change s-1 < s; omega)
  unfold Early at hbad
  push Not at hbad
  obtain ⟨r,hr,hfail⟩ := hbad
  let R (b : ℤ) := v.Post f g t T L D b ∧ b%32 = r%32
  have hf : Few (50000*v.P) (fun b => R b ∧ v.p b < s-1) :=
    fun h => hfail ((h.weaken (Nat.le_succ _)).mono
      (fun _ hb => ⟨hb.1.1,hb.1.2,hb.2⟩))
  have hm : Many (10000*v.P) (fun b => R b ∧ s-1 ≤ v.p b) := by
    apply (E.posts r hr).drop hf (by omega)
    exact fun _ hb h => ⟨hb,le_of_not_gt (fun hh => h ⟨hb,hh⟩)⟩
  have hl : Many (9000*v.P) (fun b => R b ∧ s ≤ v.p b) :=
    hm.drop (Few.at_time v.inj (s-1)) (by omega) (fun _ hb h => ⟨hb.1,by omega⟩)
  obtain ⟨u,h₁,h₂⟩ := hl.before (a := 4096*v.P) (b := 4096*v.P) v.inj (by omega)
  exact ⟨s,u,r,hs,h₁.mono (fun _ h => ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩),
    h₂.mono (fun _ h => ⟨h.1.1.1,h.1.1.2,h.2⟩)⟩

end Scene
end Erdos195.Torrent
