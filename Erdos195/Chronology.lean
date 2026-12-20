import Erdos195.LiftNet

/-! # The return-time estimate for fast-child outliers -/

namespace Erdos195.Cascade.View

variable {v : View} {f g h a b x y z : ℤ} {t T : ℕ}

/-- Write W for the fast child, V for its slow child. In V, y is the
slow maximum. The later reflector b in the original slow child supplies
the time boundary for W. -/
structure Bridge (v : View) (f g h : ℤ) (t T : ℕ) (z b y : ℤ) : Prop where
  E : v.Engine f t T z
  hg : (v.down f).Fast g
  hh : ((v.down f).down (1-g)).Fast h
  peak : ((v.down f).down (1-g)).Peak h y
  deep : 4*v.m z+T < ((v.down f).down (1-g)).m y
  extra : v.D = 0 ∨ 4*v.m z+3*T < ((v.down f).down (1-g)).m y
  slow : b%2 ≠ f
  old : v.p b < v.n
  clean : v.CleanB b
  low : (v.down f).Net (v.p b) (2*v.m z+T) 5

theorem Engine.bridge (E : v.Engine f t T z) :
    ∃ g h b y, v.Bridge f g h t T z b y := by
  obtain ⟨b,hb,hb',cb,hn⟩ := E.lift
  obtain ⟨g,hg⟩ := fast_exists (v.down f) E.clearance.1
  let V := (v.down f).down (1-g)
  obtain ⟨h,hh⟩ := fast_exists V (E.clearance.2 _)
  have := hh.lo
  have := hh.hi
  obtain ⟨x,hx,hx',hD⟩ := E.deep (1-g) (1-h)
  obtain ⟨y,⟨hy,hy'⟩,hm⟩ := V.largest (fun u => u%2 ≠ h)
    ⟨2*x+(1-h),hx,by omega⟩
  have hxy := hm (2*x+(1-h)) hx (by omega)
  change 4*v.m z+T < V.m (2*x+(1-h)) at hx'
  exact ⟨g,h,b,y,E,hg,hh,⟨hy',hy,hm⟩,hx'.trans_le hxy,
    hD.imp_right (fun h => h.trans_le hxy),hb,hb',cb,hn⟩

namespace Bridge

variable (B : v.Bridge f g h t T z b y)

/-- Every sufficiently large W-point before b has a mirror before b,
in the opposite child of W. -/
theorem mirror (B : v.Bridge f g h t T z b y)
    (hx : (v.down f).p x < v.p b) (hm : 2*v.m z < (v.down f).m x) :
    ∃ u, (v.down f).p u < v.p b ∧ u%2 ≠ x%2 ∧
      (v.down f).m x ≤ (v.down f).m u + 2*v.m z := by
  have := B.E.fast.lo
  have := B.E.fast.hi
  have hb := B.E.peak.2.2 b B.old B.slow
  have hs := B.slow
  let a := 2*x+f
  have hap : a%2 = f := by unfold a; omega
  change 2*v.m z < v.m a at hm
  rcases B.E.fast.returning hap B.slow hx (by omega) B.old (B.clean _) with hc | hd
  · have he : 2*b-a = 2*(b-x-f)+f := by unfold a; ring
    have hu := v.mag3' a b
    rw [he] at hc hu
    exact ⟨b-x-f,hc,by omega,show v.m a ≤ v.m (2*(b-x-f)+f)+2*v.m z by omega⟩
  · have := v.mag4 a b
    have := B.E.peak.2.2 _ hd (by omega)
    omega

/-- Above the V slow maximum each old W-slow point has to be in the
fast part of V. It reflects the earlier W-fast points. -/
theorem reflector (B : v.Bridge f g h t T z b y)
    (hx : (v.down f).p x < v.n) (hp : x%2 ≠ g)
    (hm : ((v.down f).down (1-g)).m y < (v.down f).m x) :
    (v.down f).Reflector g t T x := by
  let W := v.down f
  let V := W.down (1-g)
  have := B.hg.lo
  have := B.hg.hi
  have he : 2*(x/2)+(1-g) = x := by omega
  have hx' : V.p (x/2) < v.n := by change W.p (2*(x/2)+(1-g)) < _; rwa [he]
  have hm' : V.m y < V.m (x/2) := by change V.m y < W.m (2*(x/2)+(1-g)); rwa [he]
  have ha : (x/2)%2 = h := by
    by_contra hn
    exact not_le_of_gt hm' (B.peak.2.2 _ hx' hn)
  have := B.E.big
  have hdeep : 4*v.m z+T < V.m y := B.deep
  have hmb : v.m z < V.m (x/2) := by omega
  have hr := reflector_of_peak B.hg B.peak ha hx'
    (((B.E.late.down f).down (1-g)) _ hmb.le)
    (T := T) (by change 2*T < V.m (x/2); omega) hm'
  change W.Reflector g t T (2*(x/2)+(1-g)) at hr
  rwa [he] at hr

/-- Maximizing over the prefix *before b* rules out a large W-slow point
there. First reflect about that point, then about b. The result is a
strictly larger W-slow point still before b. -/
theorem early_slow (B : v.Bridge f g h t T z b y)
    (hx : (v.down f).p x < v.p b) (hp : x%2 ≠ g) :
    (v.down f).m x ≤ ((v.down f).down (1-g)).m y := by
  let W := v.down f
  let V := W.down (1-g)
  by_contra! hlarge
  obtain ⟨X,⟨hX,hXp,hXt⟩,hmax⟩ := W.largest (fun u => u%2 ≠ g ∧ W.p u < v.p b)
    ⟨x,hx.trans B.old,hp,hx⟩
  have hm : V.m y < W.m X := hlarge.trans_le (hmax x (hx.trans B.old) ⟨hp,hx⟩)
  have hr := B.reflector hX hXp hm
  obtain ⟨a,ha,ha',clean,i,hi⟩ := (B.E.low.down f).thin B.hg g
  norm_num at hi
  have := B.hg.lo
  have := B.hg.hi
  have hp' : a%2 = g := by omega
  have h₁ := (hr.reflects a hp' ha ha' (clean _ hXp)).trans_lt hXt
  have h₂ := W.mag3 a X
  have h₃ : 4*v.m z+T < V.m y := B.deep
  have h₄ := B.E.big
  change W.m a ≤ T at ha'
  obtain ⟨u,hu,hu',hu''⟩ := B.mirror h₁ (by change 2*v.m z < W.m (2*X-a); omega)
  have h₅ := hmax u (hu.trans B.old) ⟨by omega,hu⟩
  change W.m (2*X-a) ≤ W.m u+2*v.m z at hu''
  omega

/-- The extra 2L pays for one reflection if the point is W-fast. -/
theorem early (B : v.Bridge f g h t T z b y) (hx : (v.down f).p x < v.p b) :
    (v.down f).m x ≤ ((v.down f).down (1-g)).m y + 2*v.m z := by
  by_cases hp : x%2 = g
  · by_cases hm : 2*v.m z < (v.down f).m x
    · obtain ⟨u,hu,hu',hu''⟩ := B.mirror hx hm
      have := B.early_slow hu (by omega)
      omega
    · omega
  · exact (B.early_slow hx hp).trans (Nat.le_add_right _ _)

end Bridge
end Erdos195.Cascade.View
