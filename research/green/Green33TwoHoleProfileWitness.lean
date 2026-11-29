import Green33QuantitativeBasisCost

/-! The constant profile off two missing classes gives an upper comparison
for the real program. Its excess has the same order in the modulus as
the lower bound, uniformly over the choice of the two holes. -/
namespace Green33SupportStability
open Finset Green33SupportProfile
open scoped Classical
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem bit_row_floor (S:Finset G) (z:G) : 2*(S.card:ℝ)-Fintype.card G ≤ row (bit S) z := by
  have mass:(∑ x,bit S x)=(S.card:ℝ):=by simp [bit]
  have each (x:G) : bit S x+bit S (z-x)-1 ≤ bit S x*bit S (z-x) := by
    by_cases u:x∈S <;> by_cases v:z-x∈S <;> simp [bit,u,v]
  have h:=sum_le_sum (s:=univ) (fun x _=>each x)
  simp only [sum_sub_distrib,sum_add_distrib,reflect_sum,mass,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  change _ ≤ ∑ x,bit S x*bit S (z-x)
  linarith

/-- With two omitted labels the explicit stability term improves the
coefficient of the inverse-square correction itself. -/
theorem two_hole_lower (M:ℕ+) (order:5 ≤ M.val) (S:Finset (ZMod M)) (size:S.card+2=M.val)
    (w:ZMod M→ℝ) (outside:∀ x∉S,w x=0) (floor:∀ z,2 ≤ row w z) :
    2+4/((M:ℝ)*(M-3))+1/(25*((M:ℝ)-2)*(M-3)) ≤ (∑ x,w x)^2/M := by
  let m:ℝ:=M
  let s:ℝ:=S.card
  let V:ℝ:=(∑ x,w x)^2
  let D:ℝ:=(s-1)*V-2*s*(m-1)
  have count:s+2=m := by dsimp only [s,m];exact_mod_cast size
  have five:(5:ℝ) ≤ m := by dsimp only [m];exact_mod_cast order
  have mp:0 < m:=by linarith
  have sp:0 < s:=by linarith
  have sm:0 < s-1:=by linarith
  have dp:0 < 25*s:=by positivity
  have gap:=quantitative_gap M S w 2 (by omega) (by omega) outside floor
  have comp:Sᶜ.card=2 := by rw [card_compl,ZMod.card];omega
  have width:min S.card Sᶜ.card=2 := by rw [comp,min_eq_right (by omega)]
  rw [width] at gap
  change V ≤ 25*s*(2:ℕ)*((s-1)*V-s*(m-1)*2) at gap
  norm_num only [Nat.cast_ofNat] at gap
  have countSum:=sum_le_sum (s:=univ) (fun z _=>floor z)
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,row_mass] at countSum
  change m*2 ≤ V at countSum
  have delta:m/(25*s) ≤ D := by
    apply (div_le_iff₀ dp).mpr
    dsimp only [D]
    linarith only [gap,countSum]
  change 2+4/(m*(m-3))+1/(25*(m-2)*(m-3)) ≤ V/m
  have den1:m-2=s:=by linarith
  have den2:m-3=s-1:=by linarith
  rw [den1,den2]
  calc
    _ = (2*s*(m-1)+m/(25*s))/(m*(s-1)) := by
      field_simp [mp.ne',sm.ne',sp.ne']
      rw [←count]
      ring
    _ ≤ V/m := by
      apply (div_le_div_iff₀ (mul_pos mp sm) mp).mpr
      have h : 2*s*(m-1)+m/(25*s) ≤ V*(s-1) := by dsimp only [D] at delta;linarith only [delta]
      simpa only [mul_assoc,mul_comm m (s-1)] using mul_le_mul_of_nonneg_right h mp.le

theorem two_hole_trial (M:ℕ+) (order:5 ≤ M.val) (S:Finset (ZMod M)) (size:S.card+2=M.val) :
    ∃ w:ZMod M→ℝ, (∀ x,0 ≤ w x) ∧ (∀ x∉S,w x=0) ∧ (∀ z,2 ≤ row w z) ∧
      (∑ x,w x)^2/M=(2:ℝ)+8/(((M:ℝ)-4)*M) := by
  let m:ℝ:=M
  let b:=Real.sqrt (2/(m-4))
  have mr:(5:ℝ) ≤ m:=by dsimp only [m];exact_mod_cast order
  have denom:0 < m-4:=by linarith
  have mp:0 < m:=by linarith
  have count:(S.card:ℝ)+2=m:=by dsimp only [m];exact_mod_cast size
  have square:b^2=2/(m-4):=Real.sq_sqrt (by positivity)
  refine ⟨fun x=>b*bit S x,fun x=>mul_nonneg (Real.sqrt_nonneg _) (by simp [bit];split <;> norm_num),
    fun x no=>by simp [bit,no],fun z=>?_,?_⟩
  · have lower:=bit_row_floor S z
    rw [ZMod.card] at lower
    have above:m-4 ≤ row (bit S) z:=by linarith
    rw [scale_row]
    calc
      _ = b^2*(m-4) := by rw [square,div_mul_cancel₀ _ denom.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left above (sq_nonneg b)
  · have mass:(∑ x,bit S x)=(S.card:ℝ):=by simp [bit]
    rw [←mul_sum,mass,mul_pow,square,show (S.card:ℝ)=m-2 by linarith]
    change 2/(m-4)*(m-2)^2/m=2+8/((m-4)*m)
    field_simp [denom.ne',mp.ne']
    ring

#print axioms bit_row_floor
#print axioms two_hole_lower
#print axioms two_hole_trial
end Green33SupportStability
