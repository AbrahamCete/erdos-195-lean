import Erdos195.ShoalFund

/-! # From occupied residue classes in the original lattice to local tags -/

namespace Erdos195.Shoal
open Finset Tide

def posted (p : Ranking) (J h L : ℕ) (F : ℕ → ℕ) (B : Tags) :=
  ∀ (x z : ℤ) (j : ℕ), 0 < z → z ≤ 2^h →
    (L:ℤ)*F (j/(J+1))*(z*2^j) ≤ x →
    Desc p x (z*2^j) → ∃ b ∈ B j, 2^j ∣ x-b

def cell (S : Finset ℤ) (k : ℕ) (r : ℤ) := S.filter fun b => 2^k ∣ b-r

def shade (B : Tags) (k : ℕ) (r : ℤ) : Tags := fun i =>
  (cell (B (k+i)) k r).image fun b => (b-r)/2^k

def pad (h L : ℕ) := 100+2^h+L*2^h*2^h

variable {J Q R b h n L i k : ℕ} {u F Γ : ℕ → ℕ} {p : Ranking} {B : Tags}
  {a x z r : ℤ}

private theorem lower (w : Road J Q R u F Γ)
    (hn : k+h ≤ n) (hx : outlay Q (pad h L) F k n ≤ 2^k*x+r)
    (ha : x-100-2^(J*n+h) ≤ a) (hz : 0 < z) (hu : z ≤ 2^h) (hi : i ≤ J*n+h) :
    (L:ℤ)*F ((k+i)/(J+1))*(z*2^(k+i)) ≤ 2^k*a+r := by
  have he : (2:ℤ)^(J*n+h) = (Q:ℤ)^n*2^h := by
    rw [pow_add,pow_mul,show (2:ℤ)^J=Q by exact_mod_cast w.width.symm]
  have hv : z*2^i ≤ 2^h*((Q:ℤ)^n*2^h) := mul_le_mul hu
    ((pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hi).trans_eq he) (by positivity) (by positivity)
  have ht := Nat.div_le_of_le_mul (show k+i ≤ (J+1)*n by rw [add_mul,one_mul];omega)
  have hg : (F ((k+i)/(J+1)):ℤ) ≤ F n := by exact_mod_cast w.bigger ht
  have hp : (1:ℤ) ≤ F n := by exact_mod_cast w.pos n
  have hq : (1:ℤ) ≤ (Q:ℤ)^n := one_le_pow₀ (by have := w.big;omega)
  have hc : (L:ℤ)*F ((k+i)/(J+1))*(z*2^i) ≤ L*(F n:ℤ)*(2^h*((Q:ℤ)^n*2^h)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hg (by positivity)) hv (by positivity) (by positivity)
  rw [he] at ha
  have hl : 100+(Q:ℤ)^n*2^h ≤ (100+2^h)*(F n:ℤ)*Q^n := by
    linarith [one_le_mul_of_one_le_of_one_le hp hq,
      mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (Q:ℤ)^n*2^h)]
  have hs : (L:ℤ)*F ((k+i)/(J+1))*(z*2^i) + x-a ≤
      pad h L*(F n:ℤ)*Q^n := by
    unfold pad;push_cast;linarith
  unfold outlay at hx
  rw [pow_add]
  linarith [mul_le_mul_of_nonneg_left hs (by positivity : (0:ℤ) ≤ 2^k)]

theorem in_shade {b : ℤ} (hb : b ∈ B (k+i)) (he : 2^(k+i) ∣ 2^k*a+r-b) :
    ∃ c ∈ shade B k r i, (2:ℤ)^i ∣ a-c := by
  obtain ⟨y,hy⟩ := he
  rw [pow_add] at hy
  have hh : b-r = 2^k*(a-2^i*y) := by linarith
  refine ⟨(b-r)/2^k,mem_image.mpr
    ⟨b,mem_filter.mpr ⟨hb,⟨_,hh⟩⟩,rfl⟩,y,?_⟩
  rw [hh,Int.mul_ediv_cancel_left _ (by positivity)]
  ring

theorem posted.basin (hB : posted p J h L F B) (w : Road J Q R u F Γ)
    (v : Kit J Q R b h) (hp : Function.Injective p) (h4 : FourFree p)
    (hn : k+h ≤ n) (hx : outlay Q (pad h L) F k n ≤ 2^k*x+r) :
    Basin (zoom p k r) (shade B k r) (x-100) v.Z (J*n) h := by
  refine ⟨zoom_inj hp _ _,Surge.affine_free h4 _ _,v.large,v.main,?_⟩
  intro a z i ha hz hu hi hd
  have hx' := lower w hn hx ha hz hu hi
  have he : Desc p (2^k*a+r) (z*2^(k+i)) := by
    unfold Desc zoom at hd
    unfold Desc;rw [pow_add]
    ring_nf at hd ⊢
    exact hd
  obtain ⟨e,he,he'⟩ := hB _ _ _ hz hu hx' he
  exact in_shade he he'

end Erdos195.Shoal
