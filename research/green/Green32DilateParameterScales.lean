import Mathlib

/-! # Polynomial costs at square-root sample size -/

namespace Green32DilateParameterScales

def height (L k J : ℕ) := (L/(k/2+1)+1)^2*((k/2)/(J^4+1)+1)

theorem catalogue {J : ℕ} (jp : 0<J) : (2*J^4+1)^2+1 ≤ 10*J^8 := by
  have h : 1≤J^4 := Nat.one_le_pow 4 _ jp
  have b : 2*J^4+1 ≤ 3*J^4 := by omega
  have sq := Nat.pow_le_pow_left b 2
  have e : 1≤J^8 := Nat.one_le_pow 8 _ jp
  nlinarith only [sq,e]

theorem overlaps {L k J : ℕ} (jp : 0<J) (scale : J^4≤k) (width : L≤4*k*J) :
    height L k J * J^2 ≤ 162*k := by
  have kh : k ≤ 2*(k/2+1) := by omega
  have r : L/(k/2+1) ≤ 8*J := Nat.div_le_of_le_mul (by
    have h := Nat.mul_le_mul_right (4*J) kh
    nlinarith only [h,width])
  have r' : L/(k/2+1)+1 ≤ 9*J := by omega
  let b := (k/2)/(J^4+1)
  have v : b*(J^4+1) ≤ k/2 := Nat.div_mul_le_self ..
  have b' : (b+1)*J^4 ≤ 2*k := by nlinarith only [v,scale,Nat.div_le_self k 2]
  calc
    height L k J*J^2 ≤ (9*J)^2*(b+1)*J^2 := by
      unfold height;gcongr
    _ = 81*((b+1)*J^4) := by ring
    _ ≤ 162*k := by omega

theorem room {p L k J : ℕ} (jp : 0<J) (big : 20*J^4≤k) (sq : k^2≤p) (width : L≤4*k*J) :
    2*(L+k)<p := by
  have jk : J≤J^4 := Nat.le_self_pow (by decide) _
  have hm := Nat.mul_le_mul_left k (show 20*J≤k by omega)
  have kl := Nat.mul_le_mul_left k jp
  have kp : 0<k*J := Nat.mul_pos (by omega) jp
  nlinarith only [width,sq,hm,kl,kp]

theorem tiles {p L k J : ℕ} (jp : 0<J) (big : 20*J^4≤k) (sq : k^2≤p)
    (lp : 0<L) (width : L≤4*k*J) : k ≤ (p/L)*(8*J) := by
  have jk : J≤J^4 := Nat.le_self_pow (by decide) _
  have kp : 0<k := by have := Nat.one_le_pow 4 _ jp;omega
  have endpt := Nat.lt_mul_div_succ p lp
  have cover := Nat.mul_le_mul_right (p/L+1) width
  by_contra! bad
  have cost : 4*J*(p/L+1) < k := by nlinarith only [bad,show 8*J≤k by omega]
  have low := Nat.mul_lt_mul_of_pos_left cost kp
  nlinarith only [sq,endpt,cover,low]

theorem cell_size {p k : ℕ} (kp : 1<k) (sq : k^2≤p) : 2*(k/2)^2<p := by
  have a : (k/2)*2≤k := Nat.div_mul_le_self ..
  have b := Nat.pow_le_pow_left a 2
  have positive : 0<k/2 := by omega
  nlinarith only [b,sq,Nat.one_le_pow 2 _ positive]

end Green32DilateParameterScales

#print axioms Green32DilateParameterScales.overlaps
#print axioms Green32DilateParameterScales.tiles
