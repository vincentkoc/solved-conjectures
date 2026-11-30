import Erdos722SelfTranslationCostLimits
import Erdos722IntersectionCostLimits

/-! At k=2r+1 only disjoint pairs contribute at leading order. At k=2r+2 only fixed blocks can contribute. -/
namespace Erdos722.HigherRegularPacking
open Filter Topology RegularPacking
noncomputable section

def oddBoundary (r : ℕ) : ℝ := (r+1:ℕ)/((2*r+1).choose r:ℝ)
def evenBoundary (r : ℕ) : ℝ := (r+2:ℕ)/(2:ℝ)^(r+1)

theorem odd_boundary_limit (r : ℕ) :
    Tendsto (fun v : ℕ => (v:ℝ)*pairEnvelope v r (2*r+1) 0) atTop (𝓝 (oddBoundary r)) := by
  let k := 2*r+1
  have rk : r≤k := by dsimp [k];omega
  have kr : 0<(k.choose r:ℝ) := by exact_mod_cast Nat.choose_pos rk
  have hf : (k.factorial:ℝ)=(k.choose r:ℝ)*r.factorial*(r+1).factorial := by
    exact_mod_cast (by rw [←Nat.choose_mul_factorial_mul_factorial rk,show k-r=r+1 by dsimp [k];omega] :
      k.factorial=k.choose r*r.factorial*(r+1).factorial)
  have lim := disjoint_rank_power_limit rk
  rw [show ((2*r+1:ℕ)-(k:ℤ))=0 by simp [k]] at lim
  convert lim.degree_zero using 2
  change (r+1:ℕ)/(k.choose r:ℝ)=(k.factorial:ℝ)/((k.choose r:ℝ)*r.factorial)^2
  rw [hf,Nat.factorial_succ,Nat.cast_mul]
  field_simp

theorem even_boundary_limit (r : ℕ) :
    Tendsto (fun v : ℕ => (v:ℝ)*selfEnvelope v r (2*r+2)) atTop (𝓝 (evenBoundary r)) := by
  let k := 2*r+2
  have rk : r≤k := by dsimp [k];omega
  have even : 2∣k := ⟨r+1,by dsimp [k];ring⟩
  have half : k/2=r+1 := by dsimp [k];omega
  have kr : 0<(k.choose r:ℝ) := by exact_mod_cast Nat.choose_pos rk
  have hf : (k.factorial:ℝ)=(k.choose r:ℝ)*r.factorial*(r+2).factorial := by
    exact_mod_cast (by rw [←Nat.choose_mul_factorial_mul_factorial rk,show k-r=r+2 by dsimp [k];omega] :
      k.factorial=k.choose r*r.factorial*(r+2).factorial)
  have lim := even_self_power_limit rk even
  rw [show ((1+r+k/2:ℕ)-(k:ℤ))=0 by dsimp [k];omega] at lim
  convert lim.degree_zero using 2
  change (r+2:ℕ)/(2:ℝ)^(r+1)=(k.factorial:ℝ)/((k.choose r:ℝ)*r.factorial*(k/2).factorial*2^(k/2))
  rw [hf,half,Nat.factorial_succ (r+1),Nat.cast_mul]
  field_simp

theorem odd_boundary_lt_one {r : ℕ} (rank : 2≤r) : oddBoundary r<1 := by
  have b := choose_rank_mono (n:=2*r+1) (show 1≤r by omega) (show r≤(2*r+1)/2 by omega)
  rw [Nat.choose_one_right] at b
  have pos : 0<((2*r+1).choose r:ℝ) := by exact_mod_cast (show 0<(2*r+1).choose r by omega)
  apply (div_lt_one pos).mpr
  exact_mod_cast (show r+1<(2*r+1).choose r by omega)

theorem even_boundary_lt_one {r : ℕ} (rank : 2≤r) : evenBoundary r<1 := by
  have h := r.lt_two_pow_self
  have fit : r+2<2^(r+1) := by rw [pow_succ];omega
  exact (div_lt_one (by positivity : 0<(2:ℝ)^(r+1))).mpr (by exact_mod_cast fit)

#print axioms odd_boundary_limit
#print axioms even_boundary_limit
#print axioms odd_boundary_lt_one
#print axioms even_boundary_lt_one
end
end Erdos722.HigherRegularPacking
