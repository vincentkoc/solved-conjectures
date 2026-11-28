import Mathlib.Tactic

/-! # Integer power comparisons for the two classes of local fixed counts -/
namespace Erdos722.TranslationEstimates

private theorem split_mono {x y n i j : ℕ} (xy : x≤y) (ij : i≤j) (jn : j≤n) :
    y^i*x^(n-i)≤y^j*x^(n-j) := by
  have a : n-i=(j-i)+(n-j) := by omega
  have b : j=i+(j-i) := by omega
  calc
    _=y^i*(x^(j-i)*x^(n-j)) := by rw [a,pow_add]
    _≤y^i*(y^(j-i)*x^(n-j)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left xy _))
    _=(y^i*y^(j-i))*x^(n-j) := by ring
    _=_ := by rw [←pow_add,←b]

/-- If at most three eighths of the blocks use the two larger counts, the
sixteenth power is bounded by a constant to the total block number. -/
theorem sparse_power_bound {a b c e N : ℕ} (total : a+b+c+e=N) (sparse : 8*(c+e)≤3*N) :
    (55296^e*5760^c*768^b*1536^a)^16 ≤ (55296^6*1536^10)^N := by
  have top : 55296^e*5760^c*768^b*1536^a ≤ 55296^(c+e)*1536^(a+b) := calc
    _≤55296^e*55296^c*1536^b*1536^a := by gcongr <;> norm_num
    _=_ := by rw [pow_add,pow_add];ring
  apply (Nat.pow_le_pow_left top 16).trans
  conv_lhs => rw [mul_pow,←pow_mul,←pow_mul]
  have bound := split_mono (x:=1536) (y:=55296) (n:=16*N) (i:=(c+e)*16)
    (j:=6*N) (by decide) (by omega) (by omega)
  rw [show 16*N-(c+e)*16=(a+b)*16 by omega,show 16*N-6*N=10*N by omega] at bound
  simpa only [mul_pow,←pow_mul] using bound

/-- Hyperplane counts with at least a sixteenth of the blocks wholly inside
give a reciprocal lower bound in the same integer power. -/
theorem dense_power_bound {h k N : ℕ} (total : k+2*h=N) (many : N≤16*h) :
    (55296*1536*5760^14)^N ≤ (55296^h*5760^k*1536^h)^16 := by
  let D := 55296*1536
  have hD : 5760^2≤D := by decide
  have compare := Nat.pow_le_pow_left hD (16*h-N)
  have room : (16*h-N)+N=h*16 := by omega
  have leftover : 2*(16*h-N)+k*16=14*N := by omega
  calc
    _=D^N*5760^(14*N) := by rw [mul_pow,←pow_mul]
    _=D^N*((5760^2)^(16*h-N)*5760^(k*16)) := by rw [←pow_mul,←pow_add,leftover]
    _≤D^N*(D^(16*h-N)*5760^(k*16)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ compare)
    _=D^(h*16)*5760^(k*16) := by rw [←mul_assoc,←pow_add,add_comm N,room]
    _= _ := by
      change (55296*1536)^(h*16)*5760^(k*16)=(55296^h*5760^k*1536^h)^16
      simp only [mul_pow,←pow_mul]
      ring

/-- The loss from a smaller flat exceeds a factor of two per 32 blocks. -/
theorem power_separation {N F H : ℕ} (low : F^16≤(55296^6*1536^10)^N)
    (high : (55296*1536*5760^14)^N≤H^16) : 2^(N/32)*F≤H := by
  have gap : 2*(55296^6*1536^10)^2≤(55296*1536*5760^14)^2 := by decide
  have bound := Nat.pow_le_pow_left gap N
  rw [mul_pow,pow_right_comm (55296^6*1536^10),pow_right_comm (55296*1536*5760^14)] at bound
  have exp : N/32*32≤N := Nat.div_mul_le_self ..
  apply (Nat.pow_le_pow_iff_left (by decide : 32≠0)).mp
  calc
    (2^(N/32)*F)^32=2^(N/32*32)*(F^16)^2 := by rw [mul_pow,←pow_mul,←pow_mul]
    _≤2^N*((55296^6*1536^10)^N)^2 := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) exp)
      (Nat.pow_le_pow_left low 2)
    _≤_ := bound
    _≤(H^16)^2 := Nat.pow_le_pow_left high 2
    _=H^32 := by rw [←pow_mul]

#print axioms sparse_power_bound
#print axioms dense_power_bound
#print axioms power_separation
end Erdos722.TranslationEstimates
