import Erdos195.JettyBoost

/-! # A fixed initial reserve suffices to start the amplified descent -/

namespace Erdos195.Jetty
open Branch Branch.Grid Reef Beacon Chord

namespace Boost
variable {M : Budget} {j L H : ℤ} {k d n N t : ℕ} {v : Grid M k}

theorem prime (g : Boost M N t) (a : Guide N) (b : ℕ) (hb : k+b=t)
    (s : Stock v n L H d) (hd : 16 ≤ d) (hd' : 16+t ≤ d+2*b)
    (hw : v.w = a.charge (cap t))
    (hp : 128*Branch.fee M (t+(16+t)) ≤ H) : False := by
  induction b generalizing k v L H d with
  | zero =>
    obtain ⟨B,hB⟩ := prior v.east.inj n
    exact g.exhausted a B.toNat hB (by omega)
      (by rw [show k=t by omega];exact g.exactBlocks) s (by omega)
      hw ((a.bound _ _).trans (by omega)) (by rwa [show k=t by omega])
  | succ b ih =>
    have lv : v.Live (16+1) := by
      unfold Live Grid.tax
      rw [hw]
      exact a.charge_live _ _ _ (by have := a.bound k v.r;unfold cap;omega)
    have := fee_mono v.pos.le (show k+(16+1) ≤ t+(16+t) by omega)
    obtain ⟨i,Z,hZ,hz⟩ := leap 1 s hd (by omega) lv (by omega)
    refine ih (v := v.down i) (by omega) hz (by omega) (by omega) hw ?_
    have := s.pos
    norm_num at hZ
    omega

theorem limit (g : Boost M N t) (a : Guide N) (v : Grid M k) (m : ℕ) (hk : k+m=9)
    (hw : v.w = a.charge (cap t)) : v.Ring m := by
  induction m generalizing k with
  | zero =>
    refine ⟨128*Branch.fee M (t+(16+t)),fun n L H s => ?_⟩
    have := g.long
    exact lt_of_not_ge (g.prime a (t-k) (by omega) s (by decide) (by omega) hw)
  | succ m ih => exact fun j _ => ih _ (by omega) hw

theorem overrun {p : Ranking} (g : Boost M N t) (a : Guide N) (hM : 10^26 ≤ M.scale)
    (e : Shoal.Local p M (a.charge (cap t)))
    (w : Shoal.Local (Beacon.rev p) M (a.rev.charge (cap t))) : False := by
  have hh : Shoal.Local (Beacon.rev (Beacon.rev p)) M (reverse (a.rev.charge (cap t))) := by
    rw [show Beacon.rev (Beacon.rev p) = p by funext x;simp [Beacon.rev],
      show reverse (a.rev.charge (cap t)) = a.charge (cap t) by
        rw [a.rev_charge];funext k r;simp [reverse]]
    exact e
  let v : Grid M 0 := ⟨p,0,hM,a.charge (cap t),e.grant w,w.grant hh⟩
  exact v.crash (a.charge_live 0 28 0 (C := cap t) (by rw [a.zero];unfold cap;omega))
    (g.limit a v 9 rfl rfl) (g.limit a.rev v.flip 9 rfl rfl)

end Boost

end Erdos195.Jetty
