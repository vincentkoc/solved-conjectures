import RunnerCompatibleSpeeds
import RunnerFastestCertificate

/-! Count tuples whose maximum loneliness is close to one half without equalling it. -/

set_option pp.fullNames true

namespace LonelyRunnerConjecture.HalfScale

open Finset

def box (k N : ℕ) : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => Icc 1 N

noncomputable def nearMisses (k N H : ℕ) : Finset (Fin k → ℕ) := by
  classical
  exact (box k N).filter (fun v => 1/2-1/(H:ℝ) < deltaTuple (fun i => (v i:ℤ)) ∧
    deltaTuple (fun i => (v i:ℤ)) < 1/2)

noncomputable def cell {k : ℕ} (j : Fin (k+1)) (H P a : ℕ) : Finset (Fin (k+1) → ℕ) := by
  classical
  exact if H*P.gcd a ≤ 4*P then
    Fintype.piFinset (fun i => if i=j then {P} else allowed H P a) else ∅

theorem cell_bound {k : ℕ} (j : Fin (k+1)) {H P a N : ℕ}
    (hH : 0<H) (hP : 0<P) (hN : P≤N) :
    H^k*(cell j H P a).card ≤ (24*N)^k := by
  classical
  by_cases h : H*P.gcd a ≤ 4*P
  · have hc : (cell j H P a).card=(allowed H P a).card^k := by
      simp only [cell,if_pos h,Fintype.card_piFinset]
      rw [← Finset.mul_prod_erase univ _ (mem_univ j)]
      simp only [ite_true,card_singleton,one_mul,eq_self]
      calc
        _ = ∏ _i ∈ (univ.erase j), (allowed H P a).card := by
          apply prod_congr rfl
          intro i hi
          rw [if_neg (mem_erase.mp hi).1]
        _ = _ := by simp
    rw [hc,← mul_pow]
    exact Nat.pow_le_pow_left ((allowed_count hH hP h).trans (by omega)) _
  · simp [cell,h]

theorem scaled_union {I A : Type*} [DecidableEq A] (T : Finset I) (F : I → Finset A)
    (h b : ℕ) (hc : ∀ i∈T,h*(F i).card ≤ b) : h*(T.biUnion F).card ≤ T.card*b := by
  calc
    _ ≤ h*(∑ i∈T,(F i).card) := Nat.mul_le_mul_left _ (Finset.card_biUnion_le)
    _ = ∑ i∈T,h*(F i).card := Finset.mul_sum ..
    _ ≤ ∑ _i∈T,b := Finset.sum_le_sum hc
    _ = _ := by simp

theorem cell_cover {k N H : ℕ} (hH : 3 ≤ H) :
    nearMisses (k+1) N H ⊆ univ.biUnion (fun j => (Icc 1 N).biUnion
      (fun P => (range (2*N+1)).biUnion (fun a => cell j H P a))) := by
  classical
  intro v hv
  obtain ⟨hbox,hc,hm⟩ := Finset.mem_filter.mp (show v ∈ (box (k+1) N).filter _ from hv)
  have hvb (i) : 1≤v i ∧ v i≤N := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hbox i)
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image univ v (by simp)
  obtain ⟨a,ha0,ha1,_,b,_,hres,i,hi⟩ := rational_certificate (by omega) v j
    (fun t => hj t (mem_univ _)) (hvb j).1 hH hc hm
  let u := a.toNat
  have hu : (u:ℤ)=a := Int.toNat_of_nonneg ha0
  have hub : u≤2*N := by
    have : (u:ℤ) ≤ 2*(N:ℤ) := by rw [hu]; exact ha1.trans (by exact_mod_cast Nat.mul_le_mul_left 2 (hvb j).2)
    exact_mod_cast this
  have hbud : H*(v j).gcd u ≤ 4*v j := gcd_budget (b:=b i)
    (by simpa only [hu] using hres i) (by simpa only [hu] using hi)
  refine mem_biUnion.mpr ⟨j,mem_univ _,mem_biUnion.mpr ⟨v j,mem_Icc.mpr (hvb j),
    mem_biUnion.mpr ⟨u,mem_range.mpr (by omega),?_⟩⟩⟩
  rw [cell,if_pos hbud,Fintype.mem_piFinset]
  intro t
  split_ifs with eq
  · simp [eq]
  · exact mem_allowed.mpr ⟨⟨(hvb t).1,hj t (mem_univ _)⟩,
      b t,by simpa only [hu] using hres t⟩

theorem near_miss_count {k N H : ℕ} (hH : 3 ≤ H) :
    H^k*(nearMisses (k+1) N H).card ≤ (k+1)*N*(2*N+1)*(24*N)^k := by
  classical
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card (cell_cover hH))
    _ ≤ _ := scaled_union _ _ _ _ (fun j _ => scaled_union _ _ _ _ (fun P hP =>
      scaled_union _ _ _ _ (fun a _ => cell_bound j (by omega) (mem_Icc.mp hP).1 (mem_Icc.mp hP).2)))
    _ = _ := by simp [Nat.mul_assoc]

#print axioms LonelyRunnerConjecture.HalfScale.cell_bound
#print axioms LonelyRunnerConjecture.HalfScale.cell_cover
#print axioms LonelyRunnerConjecture.HalfScale.near_miss_count

end LonelyRunnerConjecture.HalfScale
