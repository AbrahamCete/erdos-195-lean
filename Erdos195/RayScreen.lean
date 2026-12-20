import Erdos195.ForkLaw

/-!
# A screened policy from two separately clean rays

A breach with a factor-two separation points wholly into one strict
ray. Since the priorities agree, the exceptional rectangles can cover
at most a fixed number of the offending pairs at each activated node.
-/

namespace Erdos195

variable {p : Ranking} {n : ℕ} {R : RelationZ} {M : ℤ}

namespace Cascade.Beam

variable {s : Beam} {f : ℤ}

theorem Sound.screen (h : s.Sound p n) (w : Lab p n R M) (hp : Function.Injective p)
    (hc : Closed (fun x => p (s.u x)) n)
    (hf : s.Signal R M 1 f) (hg : s.Signal R M (-1) f) :
    Screen (fun x => p (s.u x)) n 16 3 s.u f := by
  obtain ⟨x,y,hpos⟩ := Signal.exception h w (.inl rfl) hf
  obtain ⟨u,v,hneg⟩ := Signal.exception h w (.inr rfl) hg
  refine ⟨{3*x-2*y,3*u-2*v},{2*x-y,2*u-v},two _ _,two _ _,?_⟩
  intro a b hb hbad
  obtain ⟨hd,hab,hb',hc',hd'⟩ := hbad.exposed (hp.comp h.inj) hc
  have ha := (h.old a).mpr (hab.trans hb')
  have hb₀ := (h.old b).mpr hb'
  have hu : 2*b-a ∉ s.S := fun hm => not_lt_of_ge hc' ((h.old _).mp hm)
  have hv : 3*b-2*a ∉ s.S := fun hm => not_lt_of_ge hd' ((h.old _).mp hm)
  have := hf.lo
  have := hf.hi
  have := s.third a b
  have hgap := hbad.2.1
  unfold Gap at hgap
  have hs : (0 < s.u (2*b-a) ∧ s.u a < s.u b) ∨ (s.u (2*b-a) < 0 ∧ s.u b < s.u a) := by
    omega
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rcases hs with hs | hs
  · have := hpos _ _ (h.shadow w (.inl rfl) ha hb₀ hab (by omega) (by omega)
      hu hv (by omega) (by omega))
    omega
  · have := hneg _ _ (h.shadow w (.inr rfl) ha hb₀ hab (by omega) (by omega)
      hu hv (by omega) (by omega))
    omega

end Cascade.Beam

open Cascade

theorem Lab.policy (w : Lab p n R M) (hp : Function.Injective p) :
    Policy p n 16 3 id := by
  intro k r hr
  let s : Beam := {
    S := {x | zoom p k r x < n}
    finite := finite_pre (zoom_inj hp k r) n
    u := viewMap id k r
    third := by intros; simp only [viewMap,id_eq]; ring
    fourth := by intros; simp only [viewMap,id_eq]; ring }
  have hs : s.Sound p n :=
    ⟨fun _ => Iff.rfl,r,2^k,by positivity,by intro x; exact add_comm _ _⟩
  rcases hr with h | ⟨T,hl,hh⟩
  · omega
  obtain ⟨f,hf,hg⟩ := hs.aligned w hp (T := T) hl hh
  exact ⟨f,hf.lo,hf.hi,hs.screen w hp ((w.closed hp).zoom k r) hf hg⟩

namespace Cascade.View

theorem Base.less {v : View} {t T k l : ℕ} (h : v.Base t T k) (hle : l ≤ k) :
    v.Base t T l := by
  intro r
  obtain ⟨a,ha,hm,i,hi⟩ := h r
  obtain ⟨z,hz⟩ := pow_dvd_pow (2:ℤ) hle
  exact ⟨a,ha,hm,z*i,by rw [hi,hz]; ring⟩

end Cascade.View

/-- Finite data in one cut suffice: a low net and, later, one far
representative in each class modulo 65536. -/
theorem finite_ray_cascade (hp : Function.Injective p) {t T H : ℕ}
    (hn : ∀ r : ℤ, ∃ a : ℤ, p a < t ∧ a.natAbs ≤ T ∧ a%8388608 = r%8388608)
    (ht : ∀ a : ℤ, H ≤ a.natAbs → t ≤ p a) (hH : 5*T < H)
    (hh : ∀ r : ℤ, ∃ a : ℤ, p a < n ∧ H ≤ a.natAbs ∧ a%65536 = r%65536) :
    ¬ Lab p n R M := by
  intro w
  let v : View := ⟨p,n,finite_pre hp n,16,3,id,w.policy hp,fun _ _ => rfl,fun _ _ => rfl⟩
  have net : v.Net t T 5 := by
    intro r
    obtain ⟨a,ha,ha',hr⟩ := hn r
    exact ⟨a,ha.le,ha',(a-r)/8388608,by norm_num [v,View.w]; omega⟩
  have high : v.Rich H 16 := by
    intro r
    obtain ⟨a,ha,ha',hr⟩ := hh r
    exact ⟨a,ha,ha',(a-r)/65536,by norm_num; omega⟩
  have base : v.Base t T 16 := net.base.less (by change 16 ≤ 5+16; decide)
  obtain ⟨a,ha,ha',_⟩ := hh 0
  have htn : t < v.n := (ht a ha').trans_lt ha
  have h₀ := base.room high htn (.inr hH) (by change 16-1 ≤ (16:ℕ); decide)
  have h₁ (i : ℤ) : Room (v.down i).p v.n v.D (v.down i).axis :=
    (base.down i).room (high.down i) htn (.inr hH) (by change 16-1 ≤ (15:ℕ); decide)
  exact View.barren h₀ h₁ net ht (by omega) (.inr (by omega)) (high.less (by decide))

end Erdos195
