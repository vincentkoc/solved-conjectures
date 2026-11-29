import Mathlib.NumberTheory.PellMatiyasevic
import Mathlib.Tactic

/-! Dyadic divisibility of the imaginary coordinate of powers of 2 + √3. -/
namespace CunninghamChain.JonesPellGap

abbrev xx (n : ℕ) := Pell.xn (a:=2) (by decide) n
abbrev yy (n : ℕ) := Pell.yn (a:=2) (by decide) n

private theorem four_of_eight {n : ℕ} (dv : 8∣yy n) : 4∣n := by
  have per : Function.Periodic (fun i : ℕ => yy i%8) 4 := by
    intro i
    change (Pell.yn _ (i+4))%8=yy i%8
    rw [Pell.yn_add]
    change (xx i*56+yy i*97)%8=yy i%8
    omega
  have eq := per.map_mod_nat n
  change yy (n%4)%8=yy n%8 at eq
  rw [Nat.mod_eq_zero_of_dvd dv] at eq
  have tab : ∀ i : Fin 4,yy i.val%8=0 → i.val=0 := by decide
  exact Nat.dvd_of_mod_eq_zero (tab ⟨n%4,Nat.mod_lt _ (by decide)⟩ eq)

theorem pell_dyadic_rank (s n : ℕ) (dv : 2^(s+3)∣yy n) : 2^(s+2)∣n := by
  induction s generalizing n with
  | zero => exact four_of_eight dv
  | succ s ih =>
    have eight : 8∣2^(s+1+3) := by
      change 2^3∣2^(s+1+3);exact pow_dvd_pow _ (by omega)
    obtain ⟨m,rfl⟩ := four_of_eight (eight.trans dv)
    let k := 2*m
    have yEven : 2∣yy k := (Pell.yn_modEq_two _ _).dvd_iff dvd_rfl |>.mpr (dvd_mul_right ..)
    have odd : (xx k).Coprime 2 := (Pell.xy_coprime _ k).of_dvd_right yEven
    have eq : yy (4*m)=2*(xx k*yy k) := by
      rw [show 4*m=k+k by dsimp [k];omega]
      rw [yy,Pell.yn_add];change xx k*yy k+yy k*xx k=_;ring
    rw [eq,show s+1+3=s+3+1 by omega,pow_succ,mul_comm (2^(s+3)) 2] at dv
    have half := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) dv
    have div := ih k ((odd.symm.pow_left (s+3)).dvd_of_dvd_mul_left half)
    rcases div with ⟨u,hu⟩
    refine ⟨u,?_⟩
    rw [show s+1+2=s+2+1 by omega,pow_succ]
    calc
      4*m=2*k := by dsimp [k];ring
      _ = _ := by rw [hu];ring

#print axioms pell_dyadic_rank
end CunninghamChain.JonesPellGap
