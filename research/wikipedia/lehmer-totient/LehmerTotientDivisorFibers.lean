import LehmerTotientDenseDivisors

/-! # Counting possible witnesses for each dense divisor -/

open Finset
namespace LehmerTotient.WitnessCounts

noncomputable def witnesses (X K : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter fun n ↦ IsWitness n ∧ n.primeFactors.card ≤ K

theorem divisor_fiber (d X K : ℕ) :
    ((witnesses X K).filter (d ∣ ·)).card ≤ X/(d*d.totient)+1 := by
  classical
  let h := d*d.totient
  rw [←card_range (X/(d*d.totient)+1)]
  apply card_le_card_of_injOn (fun n : ℕ ↦ n/h)
  · intro n hn
    have inW := (mem_filter.mp hn).1
    obtain ⟨interval,_⟩ := mem_filter.mp inW
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp interval).2))
  · intro m hm n hn eq
    obtain ⟨mW,dm⟩ := mem_filter.mp hm
    obtain ⟨nW,dn⟩ := mem_filter.mp hn
    have wm := (mem_filter.mp mW).2.1
    have wn := (mem_filter.mp nW).2.1
    have cop : d.Coprime d.totient :=
      ((witness_coprime wm).of_dvd_left dm).of_dvd_right (Nat.totient_dvd_of_dvd dm)
    have eq1 : m ≡ n [MOD d] := by
      change m%d=n%d
      rw [Nat.mod_eq_zero_of_dvd dm,Nat.mod_eq_zero_of_dvd dn]
    have eq2 := (divisor_residue wm dm).trans (divisor_residue wn dn).symm
    have eq3 := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨eq1,eq2⟩
    change m%h=n%h at eq3
    change m/h=n/h at eq
    calc
      m = m%h+h*(m/h) := (Nat.mod_add_div m h).symm
      _ = n%h+h*(n/h) := by rw [eq3,eq]
      _ = n := Nat.mod_add_div n h

theorem finite_count {X K Y : ℕ} (yp : 0 < Y) :
    (witnesses X K).card ≤ Y + ∑ d ∈ Icc Y (2*K*Y), (X/(d*d.totient)+1) := by
  classical
  let T := witnesses X K
  let fibers := (Icc Y (2*K*Y)).biUnion (fun d ↦ T.filter (d ∣ ·))
  have cover : T ⊆ range Y ∪ fibers := by
    intro n hn
    by_cases low : n < Y
    · exact mem_union_left _ (mem_range.mpr low)
    obtain ⟨_,wn,count⟩ := mem_filter.mp hn
    let A := 2*n.primeFactors.card
    have dense := dense_divisors wn
    -- Use a divisor just below 2 K Y if this scale lies inside [1,n].
    by_cases small : n ≤ 2*K*Y
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨n,mem_Icc.mpr ⟨le_of_not_gt low,small⟩,mem_filter.mpr ⟨hn,dvd_rfl⟩⟩)
    have cp : 0 < n.primeFactors.card := Finset.card_pos.mpr
      ⟨n.minFac,Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by have := wn.1;omega),
        Nat.minFac_dvd _,by have := wn.1;omega⟩⟩
    have ap : 0 < A := by dsimp only [A];omega
    have smaller : A ≤ 2*K := Nat.mul_le_mul_left _ count
    have dy := dense (A*(Y:ℝ)) (by
      exact_mod_cast (show 1 ≤ A*Y from Nat.mul_pos ap yp))
      (by exact_mod_cast (show A*Y ≤ n from
        (Nat.mul_le_mul_right _ smaller).trans (by omega)))
    obtain ⟨d,dv,du,dl⟩ := dy
    have lo : Y ≤ d := by
      have inequality : A*Y ≤ A*d := by exact_mod_cast dl
      exact Nat.le_of_mul_le_mul_left inequality ap
    have hi : d ≤ 2*K*Y := (show d ≤ A*Y by exact_mod_cast du).trans (Nat.mul_le_mul_right _ smaller)
    exact mem_union_right _ (mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨lo,hi⟩,mem_filter.mpr ⟨hn,dv⟩⟩)
  calc
    _ ≤ _ := (card_le_card cover).trans (card_union_le ..)
    _ ≤ _ := Nat.add_le_add_left (card_biUnion_le ..) _
    _ ≤ _ := by
      rw [card_range]
      exact Nat.add_le_add_left (sum_le_sum fun d _ ↦ divisor_fiber d X K) _

end LehmerTotient.WitnessCounts

#print axioms LehmerTotient.WitnessCounts.divisor_fiber
#print axioms LehmerTotient.WitnessCounts.finite_count
