import HosoyaPolynomialOverlapMass

/-! A sieve bound for the number of indices with fewer than the required missing divisors. -/
namespace Arxiv.«2211.10788».PolynomialEscape
open Finset Polynomial
noncomputable section

private theorem indicator_bound {v j m k : ℝ} (mp : 0 < m) (jp : 0≤j) (size : 4*k ≤ m)
    (few : v-j≤k) : m^2 ≤ 4*(v-m)^2+4*m*j := by
  by_cases low : 2*v ≤ m
  · have sq := pow_le_pow_left₀ mp.le (by linarith : m≤2*(m-v)) 2
    nlinarith [mul_nonneg mp.le jp]
  · nlinarith [mul_nonneg mp.le (by linarith : 0 ≤ 4*j-m),sq_nonneg (v-m)]

theorem finite_sieve {f : ℤ[X]} {r d k B X : ℕ} (S : Finset ℕ) (a : ℕ→ℕ)
    (dp : 0<d) (bp : 0<B) (xp : 0<X)
    (valid : ∀ p∈S, p.Prime ∧ p∣X ∧ p≠5 ∧ Nat.fib (d*B)<p ∧ (p:ℤ)∣f.eval (a p:ℤ))
    (mass : 0<∑ p∈S,weight p) (size : (4:ℝ)*k≤∑ p∈S,weight p) :
    ((exceptional f r d k X).card:ℝ)/X ≤ 4/(∑ p∈S,weight p)+4/B+
      4*S.card/((∑ p∈S,weight p)*X) := by
  classical
  let M := ∑ p∈S,weight p
  let V := visits S a
  let J := shared S a r d
  let E := exceptional f r d k X
  have vn := residue_variance S a xp (fun p hp => ⟨(valid p hp).1,(valid p hp).2.1⟩)
  have rewriteV (n:ℕ) : (∑ p∈S,centered p (a p) n)=V n-M := by simp [V,visits,M,centered,sum_sub_distrib]
  simp_rw [rewriteV] at vn
  have jn := mean_shared_le S a r d B X dp bp xp (fun p hp => ⟨(valid p hp).1,
    (valid p hp).2.2.1,(valid p hp).2.2.2.1⟩)
  have mp : 0<M := mass
  have xr : (0:ℝ)<X := by exact_mod_cast xp
  have br : (0:ℝ)<B := by exact_mod_cast bp
  have posJ (n:ℕ) : 0≤J n := by dsimp [J,shared];apply sum_nonneg;intros;split <;> norm_num
  have bound : M^2*(E.card:ℝ) ≤ 4*(∑ n∈range X,(V n-M)^2)+4*M*(∑ n∈range X,J n) := by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    calc
      _ = ∑ n∈E,M^2 := by simp [mul_comm]
      _ ≤ ∑ n∈E,(4*(V n-M)^2+4*M*J n) := by
        apply sum_le_sum;intro n hn
        have few : ¬manyMissing f r d k n := (mem_filter.mp hn).2
        exact indicator_bound mp (posJ n) size (count_difference S a
          (fun p hp => ⟨(valid p hp).1,(valid p hp).2.2.2.2⟩) few)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun n _ _ => by positivity [posJ n])
  change (∑ n∈range X,(V n-M)^2)/(X:ℝ)≤M at vn
  change (∑ n∈range X,J n)/(X:ℝ)≤M/B+S.card/X at jn
  have vbound := (div_le_iff₀ xr).mp vn
  have jbound := (div_le_iff₀ xr).mp jn
  change (E.card:ℝ)/X ≤ 4/M+4/B+4*S.card/(M*X)
  apply (div_le_iff₀ xr).mpr
  apply le_of_mul_le_mul_left (a:=M^2) _ (sq_pos_of_pos mp)
  calc
    _ ≤ _ := bound
    _ ≤ 4*(M*X)+4*M*((M/B+S.card/X)*X) := by gcongr
    _ = _ := by field_simp;ring

#print axioms finite_sieve
end
end Arxiv.«2211.10788».PolynomialEscape
