import Erdos195.AlbumTree

/-!
# Initial words

A full binary interval is listed slow half first at each node.
When the head bit is one, zero is first: the slow child always has
the all-ones signal. This condition matters when extending a singleton.
-/

namespace Erdos195.Album

variable {s : Signal} {w u v : Word} {N j : ℕ}

def Starts (w : Word) := ∀ x, w.has x → w.time 0 ≤ w.time x

def Exact (w : Word) (N : ℕ) := ∀ x, w.has x ↔ x < N

private theorem from_empty (i : ℕ) (u : Word) : Ext (empty.pull i) u :=
  ⟨fun h => False.elim h,fun h => False.elim h,fun h => False.elim h⟩

private theorem cover_both (hj : j ≤ 1) (f : Exact u N) (g : Exact v N) :
    Exact (append empty j u v) (2*N) := by
  intro x
  by_cases hx : x%2 = j
  · have hh := left_has hj u v empty (x/2)
    rw [show 2*(x/2)+j = x by omega,f] at hh
    rw [hh]
    omega
  have hh := right_has hj u v empty (x/2)
  rw [show 2*(x/2)+(1-j) = x by omega,g] at hh
  rw [hh]
  omega

private theorem left_before (hj : j ≤ 1) {x y : ℕ}
    (hx : (append empty j u v).has x) (hi : x%2 = j) (hy : y%2 ≠ j) :
    (append empty j u v).time x < (append empty j u v).time y := by
  have a : 2*(x/2)+j = x := by omega
  have b : 2*(y/2)+(1-j) = y := by omega
  have hh := (left_has hj u v empty (x/2)).mp (a.symm ▸ hx)
  simpa only [a,b] using append_cross (w := empty) (v := v) (y := y/2) hj hh (by simp [empty])

private theorem seed_step (h : Tree s.next v) (g : Tree ones u)
    (f : Exact u N) (e : Exact v N) (z : Starts u) :
    let a := append empty (1-s.head) u v
    Tree s a ∧ Exact a (2*N) ∧ (s.head = 1 → Starts a) := by
  let j := 1-s.head
  have hj : j ≤ 1 := by unfold j; omega
  have hf : 1-j = s.head := by have := s.bit 0; unfold j Signal.head; omega
  let a := append empty j u v
  have hl := append_left hj (from_empty j u) (from_empty (1-j) v)
  have hr := append_right hj (from_empty j u) (from_empty (1-j) v)
  have hc := cover_both hj f e
  have ha : Tree s.next (a.pull s.head) := by
    rw [← hf]
    exact h.copy hr
  have hb : Tree ones (a.pull (1-s.head)) := g.copy hl
  refine ⟨.fork ?_ ha hb,hc,?_⟩
  · intro b hw he
    refine .inl (fun x hx hm => ?_)
    have := (hc b).mp hw
    have hh := (hc x).mpr (by omega)
    exact ⟨hh,fun y _ hy => left_before hj hh (by omega) (by omega)⟩
  · intro hs x hx
    have hz : j = 0 := by unfold j; omega
    by_cases h₀ : x%2 = j
    · have hq : u.has (x/2) := (left_has hj u v empty (x/2)).mp
        (by rwa [show 2*(x/2)+j = x by omega])
      have h₀' : u.time 0 ≤ u.time (x/2) := z _ hq
      have hh := (hl.lt hq g.zero).not
      simp only [not_lt,Word.pull,show 2*(x/2)+j = x by omega,show 2*0+j = 0 by omega] at hh
      exact hh.mp h₀'
    have h₀' := (hc x).mp hx
    exact (left_before hj ((hc 0).mpr (by omega)) (by omega) h₀).le

theorem seed (s : Signal) (k : ℕ) :
    ∃ w, Tree s w ∧ Exact w (2^k) ∧ (s.head = 1 → Starts w) := by
  induction k generalizing s with
  | zero =>
    exact ⟨atom,.single (fun _ => Iff.rfl),by intro x; simp [atom],fun _ _ _ => le_rfl⟩
  | succ k ih =>
    obtain ⟨u,hu,hu',hz⟩ := ih ones
    obtain ⟨v,hv,hv',_⟩ := ih s.next
    rw [pow_succ']
    exact ⟨_,seed_step hv hu hu' hv' (hz rfl)⟩

def Word.rebase (w : Word) (h : Starts w) (d : ℕ) : Word where
  has := w.has
  time x := d + (w.time x - w.time 0)
  height := w.height
  cap := d+w.cap
  space h := w.space h
  bound he := by have := w.bound he; omega
  inj hx hy ht := by
    apply w.inj hx hy
    have := h _ hx
    have := h _ hy
    omega

private theorem rebased (h : Starts w) (d : ℕ) : Copy w (w.rebase h d) := by
  refine ⟨fun _ => Iff.rfl,fun hx hy => ?_⟩
  have := h _ hx
  have := h _ hy
  simp only [Word.rebase]
  omega

theorem open_seed (s : Signal) (hs : s.head = 1) (hw : Single w) (N : ℕ) :
    ∃ u, Tree s u ∧ Ext w u ∧ Full u N := by
  obtain ⟨u,hu,e,hz⟩ := seed s N
  have h := hz hs
  let v := u.rebase h (w.time 0)
  have hh : Tree s v := hu.copy (rebased h _)
  refine ⟨v,hh,⟨?_,?_,?_⟩,fun x hx =>
    (e x).mpr (hx.trans (Nat.lt_two_pow_self (n := N)))⟩
  · intro x hx
    rw [(hw x).mp hx]
    exact hh.zero
  · intro x hx
    rw [(hw x).mp hx]
    simp [v,Word.rebase]
  · intro x y hx hy he
    have hy' : u.has y := hy
    have hl := h _ hy'
    have hn : u.time y ≠ u.time 0 := fun hq => he ((hw y).mpr (u.inj hy' hu.zero hq))
    rw [(hw x).mp hx]
    simp only [v,Word.rebase]
    omega

end Erdos195.Album
