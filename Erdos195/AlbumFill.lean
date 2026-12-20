import Erdos195.AlbumSeed

/-! # The finite extension lemma, with a prescribed fast path -/

namespace Erdos195.Album

variable {w u v : Word} {s : Signal} {j : ℕ}

theorem Guard.extend (h : Guard w j) (e : Ext w u) {b : ℕ} (hb : w.has b)
    (he : b%2 ≠ j) : Early u j b ∨ Late u j b := by
  rcases h b hb he with g|g
  · left
    intro a ha hr
    obtain ⟨hu,hh⟩ := g a ha hr
    refine ⟨e.has hu,fun x hx hm => ?_⟩
    rw [e.order hu hx]
    by_cases hw : w.has x
    · exact .inr (hh x hw hm)
    exact .inl hw
  · right
    intro x hx hr
    obtain ⟨hu,hh⟩ := g x hx hr
    exact ⟨e.has hu,by rwa [e.same hu,e.same hb]⟩

private theorem after (hj : j ≤ 1) (h : Ext (w.pull j) u) (g : Ext (w.pull (1-j)) v)
    (hw : Guard w j) (hc : Full u (2*v.height+2)) :
    Guard (append w j u v) j := by
  intro b hb he
  by_cases hn : w.has b
  · exact hw.extend (append_ext hj h g) hn he
  have hb' : 2*(b/2)+(1-j) = b := by omega
  have hv := v.space ((right_has hj u v w (b/2)).mp (by rwa [hb']))
  right
  intro x hx hr
  have ha := hc (x/2) (by omega)
  have he' : 2*(x/2)+j = x := by omega
  have hm := append_cross (w := w) (v := v) (y := b/2) hj ha (by rwa [hb'])
  exact ⟨by simpa only [he'] using (left_has hj u v w _).mpr ha,by rwa [hb',he'] at hm⟩

def Rich (s : Signal) (w : Word) : Prop :=
  ∀ N : ℕ, ∃ u, Tree s u ∧ Ext w u ∧ Full u N

/-- Request the slow word first. Its largest point determines how much
fast coverage to request. Append the two *new* parts in reverse order. -/
theorem fill (g : Guard w s.head) (f : Rich s.next (w.pull s.head))
    (l : Rich ones (w.pull (1-s.head))) : Rich s w := by
  intro N
  obtain ⟨v,hv,he,hc⟩ := l N
  obtain ⟨u,hu,hd,hb⟩ := f (N+2*v.height+2)
  have hj : s.head ≤ 1 := s.bit 0
  have hw := after hj hd he g (fun x hx => hb x (by omega))
  refine ⟨_,.fork hw (hu.copy (append_left hj hd he)) (hv.copy (append_right hj hd he)),
    append_ext hj hd he,fun x hx => ?_⟩
  by_cases h : x%2 = s.head
  · have hh := (left_has hj u v w (x/2)).mpr (hb _ (by omega))
    rwa [show 2*(x/2)+s.head = x by omega] at hh
  have hh := (right_has hj u v w (x/2)).mpr (hc _ (by omega))
  rwa [show 2*(x/2)+(1-s.head) = x by omega] at hh

/-- A singleton may have its only point on the fast side. Split again,
but only until the first one in the signal. -/
private theorem singleton_at (n : ℕ) (hs : s.read n = 1) (h : Single w) :
    Rich s w := by
  induction n generalizing s w with
  | zero => exact open_seed s hs h
  | succ n ih =>
    by_cases he : s.head = 1
    · exact open_seed s he h
    have hz : s.head = 0 := by
      have hh : s.head ≤ 1 := s.bit 0
      omega
    apply fill (Tree.guard (.single h))
    · apply ih (s := s.next) hs
      intro x
      change w.has (2*x+s.head) ↔ _
      rw [h]; omega
    · intro N
      obtain ⟨v,hv,hc,_⟩ := seed ones N
      have ht (x : ℕ) (hx : (w.pull (1-s.head)).has x) : False := by
        have := (h _).mp hx
        omega
      exact ⟨v,hv,⟨fun hx => (ht _ hx).elim,fun hx => (ht _ hx).elim,
        fun hx => (ht _ hx).elim⟩,fun x hx => (hc x).mpr (hx.trans Nat.lt_two_pow_self)⟩

theorem Tree.rich (h : Tree s w) : Rich s w := by
  induction h with
  | @single s w e =>
    obtain ⟨n,_,hn⟩ := s.live 0
    exact singleton_at n hn e
  | fork g _ _ f l => exact fill g f l

end Erdos195.Album
