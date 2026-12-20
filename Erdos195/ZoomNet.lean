import Erdos195.Policy

/-!
# Early representatives and large representatives in the same cut

When passing to a child we keep both the original times and the original
absolute values. This separates the temporal and spatial estimates.
-/

namespace Erdos195.Cascade

structure View where
  p : Ranking
  n : ℕ
  finite : {x | p x < n}.Finite
  D : ℕ
  K : ℕ
  axis : ℤ → ℤ
  rule : Policy p n D K axis
  third : ∀ a b, axis (2*b-a) = 2*axis b-axis a
  fourth : ∀ a b, axis (3*b-2*a) = 3*axis b-2*axis a

namespace View

variable {v : View} {a b x y j f r : ℤ} {t T L H k : ℕ}

/-- The extra factor in the modulus supplies choices to avoid exceptions. -/
def w (v : View) : ℤ := 2^v.D*((v.K:ℤ)+1)

theorem w_pos (v : View) : 0 < v.w := by unfold w; positivity

theorem w_lower (v : View) : (v.K:ℤ)+1 ≤ v.w :=
  le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (by decide : (1:ℤ) ≤ 2))

theorem pick_lifts (v : View) {g : ℤ} (hg : 0 ≤ g) (hg' : g < 2)
    (s : Finset ℤ) (hs : s.card ≤ 2*v.K) :
    ∃ r : ℤ, r%2 = g ∧ 0 ≤ r ∧ r < 8*v.w ∧ r ∉ s ∧ r+8*v.w ∉ s := by
  let k := (v.w-1).toNat
  have := v.w_lower
  have he : v.w = (k:ℤ)+1 := by unfold k; omega
  rw [he]
  exact pick hg hg' s (by omega)

/-- An integer in the coordinates of the view, measured on the original line. -/
def m (v : View) (x : ℤ) := (v.axis x).natAbs

def down (v : View) (j : ℤ) : View where
  p := child v.p j
  n := v.n
  finite := v.finite.preimage (f := fun x => 2*x+j)
    (Function.Injective.injOn (by intro x y he; dsimp at he; omega))
  D := v.D
  K := v.K
  axis x := v.axis (2*x+j)
  rule := v.rule.down j
  third a b := by
    rw [show 2*(2*b-a)+j = 2*(2*b+j)-(2*a+j) by ring, v.third]
  fourth a b := by
    rw [show 2*(3*b-2*a)+j = 3*(2*b+j)-2*(2*a+j) by ring, v.fourth]

theorem mag3 (v : View) (a b : ℤ) :
    2*v.m b ≤ v.m (2*b-a)+v.m a ∧ v.m (2*b-a) ≤ 2*v.m b+v.m a := by
  unfold m
  rw [v.third]
  omega

theorem mag4 (v : View) (a b : ℤ) :
    3*v.m b ≤ v.m (3*b-2*a)+2*v.m a ∧ 2*v.m a ≤ v.m (3*b-2*a)+3*v.m b := by
  unfold m
  rw [v.fourth]
  omega

theorem mag3' (v : View) (a b : ℤ) : v.m a ≤ v.m (2*b-a)+2*v.m b := by
  unfold m
  rw [v.third]
  omega

/-- The pairs ending in the nonpreferred child fit in a small rectangle. -/
structure Fast (v : View) (f : ℤ) : Prop where
  lo : 0 ≤ f
  hi : f < 2
  quiet : Screen v.p v.n v.D v.K v.axis f

theorem fast_exists (v : View) (h : Room v.p v.n v.D v.axis) : ∃ f, v.Fast f := by
  obtain ⟨f,hf,hf',he⟩ := v.rule.root h
  exact ⟨f,hf,hf',he⟩

abbrev Bad (v : View) (a b : ℤ) := Breach v.p v.n v.D v.axis a b

def CleanA (v : View) (f a : ℤ) := ∀ b, b%2 ≠ f → ¬ v.Bad a b
def CleanB (v : View) (b : ℤ) := ∀ a, ¬ v.Bad a b

theorem Fast.sieve (hf : v.Fast f) :
    ∃ A B : Finset ℤ, A.card ≤ v.K ∧ B.card ≤ v.K ∧
    (∀ a, a ∉ A → v.CleanA f a) ∧ (∀ b, b%2 ≠ f → b ∉ B → v.CleanB b) := by
  obtain ⟨A,B,hA,hB,he⟩ := hf.quiet
  have := hf.lo
  have := hf.hi
  exact ⟨A,B,hA,hB,fun a ha b hb h => ha (he a b (by omega) h).1,
    fun b hb hB a h => hB (he a b (by omega) h).2⟩

theorem Fast.resolve (hf : v.Fast f) (ha : a%2 = f) (hb : b%2 ≠ f)
    (hg : Gap v.p v.D v.axis a b) (hbn : v.p b < v.n) (clear : ¬ v.Bad a b) :
    v.p (2*b-a) ≤ v.p b ∨ v.p (3*b-2*a) < v.n := by
  by_contra! h
  have := hf.lo
  exact clear ⟨by omega,hg,hbn,Or.inl h.1,h.2⟩

theorem Fast.returning (hf : v.Fast f) (ha : a%2 = f) (hb : b%2 ≠ f)
    (hab : v.p a < v.p b) (hm : 2*v.m b < v.m a) (hbn : v.p b < v.n) (clear : ¬ v.Bad a b) :
    v.p (2*b-a) < v.p b ∨ v.p (3*b-2*a) < v.n := by
  by_contra! h
  have := hf.lo
  exact clear ⟨by omega,Or.inr ⟨hab,hm⟩,hbn,by omega,h.2⟩

theorem largest (v : View) (P : ℤ → Prop) (hs : ∃ x, v.p x < v.n ∧ P x) :
    ∃ b, (v.p b < v.n ∧ P b) ∧ ∀ z, v.p z < v.n → P z → v.m z ≤ v.m b := by
  have hf : {x | v.p x < v.n ∧ P x}.Finite :=
    v.finite.subset (fun _ hx => hx.1)
  have he : hf.toFinset.Nonempty := by
    obtain ⟨x,hx⟩ := hs
    exact ⟨x,hf.mem_toFinset.mpr hx⟩
  obtain ⟨b,hb,hm⟩ := Finset.exists_max_image hf.toFinset v.m he
  exact ⟨b,hf.mem_toFinset.mp hb,fun z hz h => hm z (hf.mem_toFinset.mpr ⟨hz,h⟩)⟩

def Net (v : View) (t T k : ℕ) : Prop :=
  ∀ r : ℤ, ∃ a : ℤ, v.p a ≤ t ∧ v.m a ≤ T ∧ ∃ i : ℤ, a = r+2^k*v.w*i

/-- Expose the depth reserve when we need additional bits, not for lifting. -/
def Base (v : View) (t T k : ℕ) : Prop :=
  ∀ r : ℤ, ∃ a : ℤ, v.p a ≤ t ∧ v.m a ≤ T ∧ ∃ i : ℤ, a = r+2^k*((v.K:ℤ)+1)*i

theorem Net.base (h : v.Net t T k) : v.Base t T (k+v.D) := by
  unfold Net w at h
  intro r
  obtain ⟨a,ha,hm,i,hi⟩ := h r
  exact ⟨a,ha,hm,i,by rw [hi,pow_add]; ring⟩

theorem Base.down (h : v.Base t T (k+1)) (j : ℤ) : (v.down j).Base t T k := by
  intro r
  obtain ⟨a,ha,ha',i,hi⟩ := h (2*r+j)
  have he : a = 2*(r+2^k*((v.K:ℤ)+1)*i)+j := by rw [hi,pow_succ]; ring
  rw [he] at ha ha'
  exact ⟨_,ha,ha',i,rfl⟩

def Rich (v : View) (H k : ℕ) : Prop :=
  ∀ r : ℤ, ∃ a : ℤ, v.p a < v.n ∧ H ≤ v.m a ∧ ∃ i : ℤ, a = r+2^k*i

def Late (v : View) (t L : ℕ) : Prop := ∀ x, L ≤ v.m x → t ≤ v.p x

theorem Net.down (h : v.Net t T (k+1)) (j : ℤ) : (v.down j).Net t T k := by
  intro r
  obtain ⟨a,ha,ha',i,hi⟩ := h (2*r+j)
  have he : a = 2*(r+2^k*v.w*i)+j := by rw [hi,pow_succ]; ring
  rw [he] at ha ha'
  exact ⟨r+2^k*v.w*i,ha,ha',i,rfl⟩

/-- Dropping the extra factor allows us to insist that even the first
point of an exposure be clean at the present node. -/
theorem Base.thin (h : v.Base t T k) (hf : v.Fast f) (r : ℤ) :
    ∃ a : ℤ, v.p a ≤ t ∧ v.m a ≤ T ∧ v.CleanA f a ∧ ∃ i : ℤ, a = r+2^k*i := by
  obtain ⟨A,_,hA,_,ha,_⟩ := hf.sieve
  choose u hu hm z hz using fun i : ℕ => h (r+2^k*(i:ℤ))
  have he (i : ℕ) : u i = r+2^k*((i:ℤ)+((v.K:ℤ)+1)*z i) := by rw [hz]; ring
  have hi : ∀ i j : ℕ, i ≤ v.K → j ≤ v.K → u i = u j → i = j := by
    intro i j hi hj heq
    rw [he i, he j] at heq
    have hp : (2:ℤ)^k ≠ 0 := by positivity
    have hc := mul_left_cancel₀ hp (add_left_cancel heq)
    have hmod := congrArg (· % ((v.K:ℤ)+1)) hc
    rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega : 0 ≤ (i:ℤ)) (by omega),
        Int.emod_eq_of_lt (by omega : 0 ≤ (j:ℤ)) (by omega)] at hmod
    omega
  obtain ⟨i,_,hi⟩ := escape A u hA hi
  exact ⟨u i,hu i,hm i,ha _ hi,_,he i⟩

theorem Net.thin (h : v.Net t T k) (hf : v.Fast f) (r : ℤ) :
    ∃ a : ℤ, v.p a ≤ t ∧ v.m a ≤ T ∧ v.CleanA f a ∧ ∃ i : ℤ, a = r+2^k*i := by
  obtain ⟨a,ha,hm,hc,i,hi⟩ := h.base.thin hf r
  exact ⟨a,ha,hm,hc,2^v.D*i,by rw [hi,pow_add]; ring⟩

theorem Base.room (hn : v.Base t T k) (hr : v.Rich H k) (ht : t < v.n)
    (hH : v.D ≤ 1 ∨ 5*T < H) (hk : v.D-1 ≤ k) : Room v.p v.n v.D v.axis := by
  rcases hH with hH | hH
  · exact Or.inl hH
  obtain ⟨z,hz⟩ := pow_dvd_pow (2:ℤ) hk
  right
  refine ⟨T,?_,?_⟩
  · intro r
    obtain ⟨a,ha,hm,i,hi⟩ := hn r
    exact ⟨a,ha.trans_lt ht,hm,z*((v.K:ℤ)+1)*i,by rw [hi,hz]; ring⟩
  · intro r
    obtain ⟨a,ha,hm,i,hi⟩ := hr r
    exact ⟨a,ha,hH.trans_le hm,z*i,by rw [hi,hz]; ring⟩

theorem Rich.down (h : v.Rich H (k+1)) (j : ℤ) : (v.down j).Rich H k := by
  intro r
  obtain ⟨a,ha,ha',i,hi⟩ := h (2*r+j)
  have he : a = 2*(r+2^k*i)+j := by rw [hi,pow_succ]; ring
  rw [he] at ha ha'
  exact ⟨r+2^k*i,ha,ha',i,rfl⟩

theorem Late.down (h : v.Late t L) (j : ℤ) : (v.down j).Late t L :=
  fun x => h (2*x+j)

def Peak (v : View) (f b : ℤ) : Prop :=
  b%2 ≠ f ∧ v.p b < v.n ∧ ∀ z, v.p z < v.n → z%2 ≠ f → v.m z ≤ v.m b

theorem Peak.image (hf : v.Fast f) (hb : v.Peak f b) (ha : a%2 = f)
    (hat : v.p a ≤ v.p b) (ham : v.m a < v.m b)
    (hsep : v.D = 0 ∨ 2*v.m a < v.m b)
    (clear : v.CleanA f a) :
    v.p (2*b-a) ≤ v.p b := by
  rcases hf.resolve ha hb.1 (.inl ⟨hat,ham,hsep⟩) hb.2.1 (clear _ hb.1) with h | h
  · exact h
  · have := hb.2.2 _ h (by have := hb.1; omega)
    have := v.mag4 a b
    omega

/-- A single slow maximum with early low representatives creates a full
net of far-out representatives on the other side. -/
theorem Peak.spread (hf : v.Fast f) (hb : v.Peak f b)
    (hn : v.Base t T (k+1)) (ht : t ≤ v.p b) (hh : 2*T < v.m b)
    (hH : H+T ≤ 2*v.m b) : (v.down f).Rich H k := by
  intro r
  obtain ⟨a,ha,hm,clean,i,hi⟩ := hn.thin hf (2*b-(2*r+f))
  have he : 2*b-a = 2*(r+2^k*(-i))+f := by rw [hi,pow_succ]; ring
  have hc := hb.image hf (a := a) (by have := hf.lo; have := hf.hi; omega) (by omega) (by omega) (.inr (by omega)) clean
  have hcm := v.mag3 a b
  rw [he] at hc hcm
  exact ⟨r+2^k*(-i), hc.trans_lt hb.2.1,by change H ≤ v.m (2*(r+2^k*(-i))+f); omega,-i,rfl⟩

/-- Repeated amplification inside a well-populated residue class. -/
theorem Rich.gain (h : v.Rich H (k+1)) (hn : v.Base t T (k+1))
    (ht : v.Late t L) (hL : L ≤ H) (hT : 3*T < H) (hwide : v.D ≤ 1 ∨ 5*T < H) (hk : v.D-1 ≤ k+1)
    {U : ℕ} (hH : U+T ≤ 2*H) :
    ∃ f, (v.down f).Rich U k := by
  obtain ⟨x,hx,hx',_⟩ := h 0
  have he := (ht x (hL.trans hx')).trans_lt hx
  obtain ⟨f,hf⟩ := fast_exists v (hn.room h he hwide hk)
  obtain ⟨a,ha,ha',i,hi⟩ := h (1-f)
  have hpa : a%2 ≠ f := by
    have hu : a = (1-f)+2*(2^k*i) := by rw [hi,pow_succ]; ring
    have := hf.lo
    have := hf.hi
    omega
  obtain ⟨b,⟨hb,hb'⟩,hmax⟩ := v.largest (fun z => z%2 ≠ f) ⟨a,ha,hpa⟩
  have hba := hmax a ha hpa
  have hpeak : v.Peak f b := ⟨hb',hb,hmax⟩
  exact ⟨f,hpeak.spread hf hn (ht b (by omega)) (by omega) (by omega)⟩

end View
end Erdos195.Cascade
