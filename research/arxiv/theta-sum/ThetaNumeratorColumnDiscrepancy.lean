import ThetaReciprocalPrefixes
import ThetaShortReciprocalBlocks

/-! Reciprocal parity discrepancy on every interval of a fixed dyadic denominator block. -/
namespace Arxiv.«2501.03234».ThetaNumeratorColumnDiscrepancy
open Finset Real ThetaReciprocalPrefixes ThetaReciprocalParity ThetaShortReciprocalBlocks
variable {p : ℕ} [Fact p.Prime]

theorem finite {K : ℝ} (hK : 1≤K) (hb : PrefixBound p K) (hp : p%2=1)
    {t i k a n : ℕ} (ht : 2≤t) (ht₂ : t≤p/2) (hk : k<p/2)
    (ha : 2^i≤a) (htop : a+n≤2^(i+1)) (hm : a+n≤p/2) :
    |∑ r∈range n,sgn p (a+r) k|≤(2:ℝ)^i*(4/t+512*((harmonic t:ℝ)+2)*K/(((i:ℝ)+1)*sqrt ((i:ℝ)+1))) := by
  let L := p/t
  have hL : 0<L := Nat.div_pos (by omega) (by omega)
  have hLp : p/2+L≤p := by
    have h := Nat.div_mul_le_self p t
    have hh : L*2≤L*t := Nat.mul_le_mul_left _ ht
    change L*t≤p at h
    omega
  have ht₀ : (0:ℝ)<t := by exact_mod_cast (show 0<t by omega)
  have hp₀ : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hL₀ : (0:ℝ)<L := by exact_mod_cast hL
  have hprod : (L:ℝ)*t ≤ p := by exact_mod_cast Nat.div_mul_le_self p t
  have hquo : (p:ℝ)/((t:ℝ)*L)≤2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    exact_mod_cast (show p≤2*(t*L) by
      have hr := Nat.mod_lt p (show 0<t by omega)
      have h := Nat.div_add_mod p t
      change t*L+p%t=p at h
      have hmul := Nat.mul_le_mul_left t (show 1≤L by omega)
      omega)
  let A := 4/(t:ℝ)
  let B := 512*((harmonic t:ℝ)+2)*K
  let V := (i:ℝ)+1
  let D := V*sqrt V
  let P := (2:ℝ)^i
  have hP : 0<P := by dsimp [P]; positivity
  have hD : 0<D := by dsimp [D,V]; positivity
  have hn' : (n:ℝ)≤2*P := by
    dsimp [P]
    exact_mod_cast (show n≤2*2^i by rw [pow_succ] at htop; omega)
  have bound := block_signs hp hk hm hL hLp
    (show 0<t by omega) ht₂ (show 0≤128*K*P/D by positivity)
    (fun c hc => odd_interval hK hb hp ha htop hm hc)
  apply bound.trans
  have firstPart : 2*(n:ℝ)*L/p ≤ P*A := by
    dsimp [A]
    apply (div_le_iff₀ hp₀).mpr
    calc
      _ ≤ 4*P*L := by nlinarith [mul_le_mul_of_nonneg_right hn' hL₀.le]
      _ ≤ P*(4/t)*p := by
        field_simp
        nlinarith [mul_le_mul_of_nonneg_left hprod hP.le]
  change _ ≤ P*(A+B/D)
  have secondPart : 4*((harmonic t:ℝ)+(p:ℝ)/(t*L))*(128*K*P/D) ≤ P*(B/D) := by
    calc
      _ ≤ 4*((harmonic t:ℝ)+2)*(128*K*P/D) := by gcongr
      _ = _ := by dsimp [B]; ring
  linarith only [firstPart,secondPart, mul_add P A (B/D)]

#print axioms finite
end Arxiv.«2501.03234».ThetaNumeratorColumnDiscrepancy
