import Erdos195.FC

/-!
# An extensible finite word on the nonnegative ray

A word carries arbitrary distinct natural time stamps on its finite
support. An extension keeps the existing stamps and appends all new
points afterwards. The two child words may be extended independently;
new points from the preferred child are appended first.
-/

namespace Erdos195.Album

structure Word where
  has : ℕ → Prop
  time : ℕ → ℕ
  height : ℕ
  cap : ℕ
  space : ∀ {x}, has x → x ≤ height
  bound : ∀ {x}, has x → time x ≤ cap
  inj : ∀ {x y}, has x → has y → time x = time y → x = y

structure Ext (w u : Word) : Prop where
  has : ∀ {x}, w.has x → u.has x
  same : ∀ {x}, w.has x → u.time x = w.time x
  after : ∀ {x y}, w.has x → u.has y → ¬ w.has y → u.time x < u.time y

structure Copy (w u : Word) : Prop where
  has : ∀ x, w.has x ↔ u.has x
  lt : ∀ {x y}, w.has x → w.has y → (w.time x < w.time y ↔ u.time x < u.time y)

variable {j i x y : ℕ} {w u v : Word}

theorem Ext.refl (w : Word) : Ext w w := ⟨id,rfl_of,fun _ hy hn => (hn hy).elim⟩
  where rfl_of {x : ℕ} (_ : w.has x) : w.time x = w.time x := rfl

theorem Ext.trans (h : Ext w u) (g : Ext u v) : Ext w v := by
  refine ⟨fun hx => g.has (h.has hx),fun hx => (g.same (h.has hx)).trans (h.same hx),?_⟩
  intro x y hx hy he
  by_cases hu : u.has y
  · rw [g.same (h.has hx),g.same hu]
    exact h.after hx hu he
  exact g.after (h.has hx) hy hu

def empty : Word where
  has _ := False
  time _ := 0
  height := 0
  cap := 0
  space h := h.elim
  bound h := h.elim
  inj h := h.elim

def atom : Word where
  has x := x = 0
  time _ := 0
  height := 0
  cap := 0
  space h := le_of_eq h
  bound _ := le_rfl
  inj hx hy _ := hx.trans hy.symm

def Word.pull (w : Word) (i : ℕ) : Word where
  has x := w.has (2*x+i)
  time x := w.time (2*x+i)
  height := w.height
  cap := w.cap
  space h := by have := w.space h; omega
  bound h := w.bound h
  inj hx hy he := by have := w.inj hx hy he; omega

theorem Copy.pull (h : Copy w u) (i : ℕ) : Copy (w.pull i) (u.pull i) :=
  ⟨fun _ => h.has _,fun hx hy => h.lt hx hy⟩

theorem Ext.order (h : Ext w u) {x y : ℕ} (hx : w.has x) (hy : u.has y) :
    u.time x < u.time y ↔ (¬ w.has y ∨ w.time x < w.time y) := by
  by_cases e : w.has y
  · simp [e,h.same hx,h.same e]
  simp [e,h.after hx hy e]

def Full (w : Word) (N : ℕ) := ∀ x : ℕ, x < N → w.has x

def Single (w : Word) := ∀ x : ℕ, w.has x ↔ x = 0

/- Within each child all old points retain the same relative order
as all points of that child in the new word. -/
noncomputable section
open Classical

private def incl (j : ℕ) (u v : Word) (x : ℕ) :=
  if x%2 = j%2 then u.has (x/2) else v.has (x/2)

private def stamp (w : Word) (j : ℕ) (u v : Word) (x : ℕ) :=
  if w.has x then w.time x else if x%2 = j%2 then w.cap+1+u.time (x/2)
  else w.cap+1+u.cap+1+v.time (x/2)

noncomputable def append (w : Word) (j : ℕ) (u v : Word) : Word where
  has := incl j u v
  time := stamp w j u v
  height := 2*u.height+2*v.height+1
  cap := w.cap+1+u.cap+1+v.cap
  space := by
    intro x h
    unfold incl at h
    split at h
    · have := u.space h; omega
    · have := v.space h; omega
  bound := by
    intro x h
    unfold incl at h
    unfold stamp
    split
    · next he => have := w.bound he; omega
    split
    · next he => rw [ite_eq_left he] at h; have := u.bound h; omega
    · next he => rw [ite_eq_right he] at h; have := v.bound h; omega
  inj := by
    intro x y hx hy he
    unfold incl at hx hy
    unfold stamp at he
    by_cases h : w.has x
    · rw [ite_eq_left h] at he
      by_cases g : w.has y
      · rw [ite_eq_left g] at he
        exact w.inj h g he
      rw [ite_eq_right g] at he
      have := w.bound h
      split at he <;> omega
    rw [ite_eq_right h] at he
    by_cases g : w.has y
    · rw [ite_eq_left g] at he
      have := w.bound g
      split at he <;> omega
    rw [ite_eq_right g] at he
    have hj : j%2 ≤ 1 := by omega
    by_cases a : x%2 = j%2
    · rw [ite_eq_left a] at he hx
      by_cases b : y%2 = j%2
      · rw [ite_eq_left b] at he hy
        have := u.inj hx hy (by omega)
        omega
      rw [ite_eq_right b] at he
      have := u.bound hx
      omega
    rw [ite_eq_right a] at he hx
    by_cases b : y%2 = j%2
    · rw [ite_eq_left b] at he hy
      have := u.bound hy
      omega
    rw [ite_eq_right b] at he hy
    have := v.inj hx hy (by omega)
    omega

theorem left_has (hj : j ≤ 1) (u v w : Word) (x : ℕ) :
    (append w j u v).has (2*x+j) ↔ u.has x := by
  change incl _ _ _ _ ↔ _
  rw [incl,ite_eq_left (show (2*x+j)%2 = j%2 by omega),show (2*x+j)/2 = x by omega]

theorem right_has (hj : j ≤ 1) (u v w : Word) (x : ℕ) :
    (append w j u v).has (2*x+(1-j)) ↔ v.has x := by
  change incl _ _ _ _ ↔ _
  rw [incl,ite_eq_right (show (2*x+(1-j))%2 ≠ j%2 by omega),show (2*x+(1-j))/2 = x by omega]

theorem append_ext (hj : j ≤ 1) (h : Ext (w.pull j) u) (g : Ext (w.pull (1-j)) v) :
    Ext w (append w j u v) := by
  refine ⟨?_,fun hx => ite_eq_left hx,?_⟩
  · intro x hx
    by_cases ha : x%2 = j
    · change incl _ _ _ _
      rw [incl,ite_eq_left (show x%2 = j%2 by omega)]
      apply h.has
      change w.has _
      rwa [show 2*(x/2)+j = x by omega]
    change incl _ _ _ _
    rw [incl,ite_eq_right (show x%2 ≠ j%2 by omega)]
    apply g.has
    change w.has _
    rwa [show 2*(x/2)+(1-j) = x by omega]
  · intro x y hx _ hy
    change stamp _ _ _ _ _ < stamp _ _ _ _ _
    rw [stamp,ite_eq_left hx,stamp,ite_eq_right hy]
    have := w.bound hx
    split <;> omega

theorem append_cross (hj : j ≤ 1) (hx : u.has x)
    (hy : ¬ w.has (2*y+(1-j))) :
    (append w j u v).time (2*x+j) < (append w j u v).time (2*y+(1-j)) := by
  change stamp _ _ _ _ _ < stamp _ _ _ _ _
  rw [stamp,stamp,ite_eq_right hy,ite_eq_right (show (2*y+(1-j))%2 ≠ j%2 by omega)]
  by_cases he : w.has (2*x+j)
  · rw [ite_eq_left he]
    have := w.bound he
    omega
  rw [ite_eq_right he,ite_eq_left (show (2*x+j)%2 = j%2 by omega),show (2*x+j)/2 = x by omega]
  have := u.bound hx
  omega

private theorem matching (h : Ext w u) (h' : Ext w v)
    (e : ∀ x, u.has x ↔ v.has x) (c : ℕ) (g : ∀ x, ¬w.has x → v.time x = c+u.time x) :
    Copy u v := by
  refine ⟨e,?_⟩
  intro x y hx hy
  by_cases ha : w.has x
  · rw [h.order ha hy,h'.order ha ((e y).mp hy)]
  by_cases hb : w.has y
  · exact iff_of_false (not_lt_of_ge (h.after hb hx ha).le)
      (not_lt_of_ge (h'.after hb ((e x).mp hx) ha).le)
  rw [g _ ha,g _ hb,Nat.add_lt_add_iff_left]

theorem Ext.pull (h : Ext w u) (i : ℕ) : Ext (w.pull i) (u.pull i) :=
  ⟨fun hx => h.has hx,fun hx => h.same hx,fun hx hy he => h.after hx hy he⟩

theorem append_left (hj : j ≤ 1) (h : Ext (w.pull j) u) (g : Ext (w.pull (1-j)) v) :
    Copy u ((append w j u v).pull j) := by
  apply matching h ((append_ext hj h g).pull j) (fun x => (left_has hj u v w x).symm)
    (w.cap+1)
  intro x hx
  change stamp w j u v (2*x+j) = _
  rw [stamp,ite_eq_right (show ¬w.has (2*x+j) from hx),ite_eq_left (show (2*x+j)%2 = j%2 by omega),
    show (2*x+j)/2 = x by omega]

theorem append_right (hj : j ≤ 1) (h : Ext (w.pull j) u) (g : Ext (w.pull (1-j)) v) :
    Copy v ((append w j u v).pull (1-j)) := by
  apply matching g ((append_ext hj h g).pull (1-j)) (fun x => (right_has hj u v w x).symm)
    (w.cap+1+u.cap+1)
  intro x hx
  change stamp w j u v (2*x+(1-j)) = _
  rw [stamp,ite_eq_right (show ¬w.has (2*x+(1-j)) from hx),ite_eq_right (show (2*x+(1-j))%2 ≠ j%2 by omega),
    show (2*x+(1-j))/2 = x by omega]

end
end Erdos195.Album
