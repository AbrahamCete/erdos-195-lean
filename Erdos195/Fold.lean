import Erdos195.Swaps
import Erdos195.RayBits

/-!
# Folded binary orders

Put the complement of an arbitrary set B first, in binary order, then
B in reverse binary order. Ordered triples may occur, but ordered
fours are impossible. A finite prefix has an exact test against such
a tail involving just two types of obligations and one implication.
-/

namespace Erdos195.Fold

open Ray

def Before (e : Preference) (B : Set ℤ) (x y : ℤ) : Prop :=
  (code e x < code e y ∧ x ∉ B) ∨ (code e y < code e x ∧ y ∈ B)

variable {e : Preference} {B : Set ℤ} {x y z a b : ℤ}

theorem line (e : Preference) (B : Set ℤ) : Line (Before e B) := by
  constructor
  · rintro a b (⟨h,ha⟩ | ⟨h,hb⟩) (⟨h',hb'⟩ | ⟨h',ha'⟩)
    · exact lt_asymm h h'
    · exact ha ha'
    · exact hb' hb
    · exact lt_asymm h' h
  · rintro a b c (⟨h,ha⟩ | ⟨h,hb⟩) (⟨h',hb'⟩ | ⟨h',hc⟩)
    · exact Or.inl ⟨h.trans h',ha⟩
    · rcases lt_trichotomy (code e a) (code e c) with hh | hh | hh
      · exact Or.inl ⟨hh,ha⟩
      · exact (ha (code_injective e hh ▸ hc)).elim
      · exact Or.inr ⟨hh,hc⟩
    · exact (hb' hb).elim
    · exact Or.inr ⟨h'.trans h,hc⟩
  · intro a b hn
    rcases code_cases hn e with h | h
    · by_cases ha : a ∈ B
      · exact Or.inr (Or.inr ⟨h,ha⟩)
      · exact Or.inl (Or.inl ⟨h,ha⟩)
    · by_cases hb : b ∈ B
      · exact Or.inl (Or.inr ⟨h,hb⟩)
      · exact Or.inr (Or.inl ⟨h,hb⟩)

theorem triple :
    Before e B x y ∧ Before e B y (2*y-x) ↔
      code e x < code e y ∧ x ∉ B ∧ 2*y-x ∈ B := by
  by_cases h : x = y
  · subst y
    exact iff_of_false (fun h => (line e B).asymm h.1 h.1) (fun h => lt_irrefl _ h.1)
  obtain ⟨k,s⟩ := split_exists h
  have he := s.order_third e
  constructor
  · rintro ⟨⟨hxy,hx⟩ | ⟨hyx,hy⟩,⟨hyz,hy'⟩ | ⟨hzy,hz⟩⟩
    · exact (binary_no_three hxy hyz).elim
    · exact ⟨hxy,hx,hz⟩
    · exact (hy' hy).elim
    · exact (lt_asymm hyx (he.mp hzy)).elim
  · rintro ⟨hxy,hx,hz⟩
    exact ⟨Or.inl ⟨hxy,hx⟩,Or.inr ⟨he.mpr hxy,hz⟩⟩

theorem free (h₁ : Before e B a b) (h₂ : Before e B b (2*b-a))
    (h₃ : Before e B (2*b-a) (3*b-2*a)) : False := by
  rw [show 3*b-2*a = 2*(2*b-a)-b by ring] at h₃
  exact binary_no_three (triple.mp ⟨h₁,h₂⟩).1 (triple.mp ⟨h₂,h₃⟩).1

variable {p : Ranking} {n : ℕ} {R : RelationZ}

/-- Two old terms, followed by two new ones, force a single Boolean
membership test. -/
theorem reverse :
    Before e B y x ↔ (code e x < code e y → x ∈ B) ∧ (code e y < code e x → y ∉ B) ∧
      x ≠ y := by
  constructor
  · rintro (⟨h,h'⟩ | ⟨h,h'⟩)
    · exact ⟨fun h₀ => (lt_asymm h h₀).elim,fun _ => h',
        fun he => h.ne (congrArg (code e) he.symm)⟩
    · exact ⟨fun _ => h',fun h₀ => (lt_asymm h h₀).elim,fun he => h.ne (congrArg (code e) he)⟩
  · rintro ⟨ha,hb,hne⟩
    exact (code_cases hne e).elim (fun h => Or.inr ⟨h,ha h⟩)
      (fun h => Or.inl ⟨h,hb h⟩)

/-- One old and three new points: if the last is on the back of the
fold then the second must be there too, at the indicated orientation. -/
def Link (p : Ranking) (n : ℕ) (e : Preference) (x b : ℤ) : Prop :=
  ∃ a : ℤ, p a < n ∧ n ≤ p b ∧ n ≤ p (2*b-a) ∧ n ≤ p x ∧
    x = 3*b-2*a ∧ code e b < code e (2*b-a)

def Test (p : Ranking) (n : ℕ) (e : Preference) (B : Set ℤ) : Prop :=
  Closed p n ∧ (∀ x y, Demand p n x y → Before e B y x) ∧
  ∀ x b, Link p n e x b → x ∈ B → b ∈ B

def Agrees (p : Ranking) (n : ℕ) (R : RelationZ) (e : Preference) (B : Set ℤ) :=
  ∀ x y, n ≤ p x → n ≤ p y → (R x y ↔ Before e B x y)

theorem required (hp : Function.Injective p) (h : Completion p n R)
    (ht : Agrees p n R e B) : Test p n e B := by
  refine ⟨h.closed hp,fun x y hd => (ht y x hd.2.2.2 hd.2.2.1).mp (h.demands hd),?_⟩
  rintro x b ⟨a,ha,hb,hc,hd,rfl,hlt⟩ hx
  by_contra hn
  rw [show 3*b-2*a = 2*(2*b-a)-b by ring] at hx hd
  obtain ⟨hbc,hcd⟩ := triple.mpr ⟨hlt,hn,hx⟩
  have := h.free _ _ (h.agree _ _ ha (ha.trans_le hb)) ((ht _ _ hb hc).mpr hbc)
  rw [show 3*b-2*a = 2*(2*b-a)-b by ring] at this
  exact this ((ht _ _ hc hd).mpr hcd)

theorem Test.finish (h : Test p n e B) (hp : Function.Injective p) :
    ∃ R, Completion p n R ∧ Agrees p n R e B := by
  let L : RelationZ := fun x y =>
    (p x < n ∧ p x < p y) ∨ (n ≤ p x ∧ n ≤ p y ∧ Before e B x y)
  have ht := line e B
  have hl : Line L := by
    constructor
    · rintro a b (⟨ha,h⟩ | ⟨ha,hb,h⟩) (⟨hb',h'⟩ | ⟨hb',ha',h'⟩) <;>
        first | omega | exact ht.asymm h h'
    · rintro a b c (⟨ha,h⟩ | ⟨ha,hb,h⟩) (⟨hb',h'⟩ | ⟨hb',hc',h'⟩)
      · exact Or.inl ⟨ha,h.trans h'⟩
      · exact Or.inl ⟨ha,ha.trans_le hc'⟩
      · omega
      · exact Or.inr ⟨ha,hc',ht.trans h h'⟩
    · intro a b hne
      by_cases h : n ≤ p a ∧ n ≤ p b
      · exact (ht.total hne).elim (fun hh => Or.inl (Or.inr ⟨h.1,h.2,hh⟩))
          (fun hh => Or.inr (Or.inr ⟨h.2,h.1,hh⟩))
      · have := hp.ne hne
        rcases lt_or_ge (p a) (p b) with hab | hab
        · exact Or.inl (Or.inl ⟨by omega,hab⟩)
        · exact Or.inr (Or.inl ⟨by omega,by omega⟩)
  have hnew {a b} (ha : n ≤ p a) (hab : L a b) : n ≤ p b ∧ Before e B a b :=
    (hab.resolve_left (fun h => not_lt_of_ge ha h.1)).2
  refine ⟨L,⟨hl,fun _ _ ha hab => Or.inl ⟨ha,hab⟩,?_⟩,
    fun x y hx hy => ⟨fun h => (hnew hx h).2,fun h => Or.inr ⟨hx,hy,h⟩⟩⟩
  intro a b hab hbc hcd
  by_cases hb : n ≤ p b
  · obtain ⟨hc,hu⟩ := hnew hb hbc
    obtain ⟨hd,hv⟩ := hnew hc hcd
    by_cases ha : n ≤ p a
    · exact free (hnew ha hab).2 hu hv
    have he : 3*b-2*a = 2*(2*b-a)-b := by ring
    rw [he] at hv
    obtain ⟨hlt,hb',hd'⟩ := triple.mp ⟨hu,hv⟩
    rw [← he] at hd'
    exact hb' (h.2.2 _ _ ⟨a,lt_of_not_ge ha,hb,hc,hd,rfl,hlt⟩ hd')
  have hab' := (hab.resolve_right (fun h => hb h.2.1)).2
  have hbc' := (hbc.resolve_right (fun h => hb h.1)).2
  rcases hcd with ⟨hc,hcd'⟩ | ⟨hc,hd,hcd'⟩
  · exact lt_asymm hcd' (h.1 _ _ hab' hbc' hc)
  · apply ht.asymm hcd' (h.2.1 _ _ ?_)
    unfold Demand
    rw [show 3*(2*b-a)-2*(3*b-2*a) = a by ring,
        show 2*(2*b-a)-(3*b-2*a) = b by ring]
    exact ⟨hab',lt_of_not_ge hb,hc,hd⟩

end Erdos195.Fold
