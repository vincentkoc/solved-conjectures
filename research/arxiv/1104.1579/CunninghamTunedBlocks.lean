import CunninghamPrimeSieveProductMass
import CunninghamFixedProgressionIntersections
import CunninghamUpperBlockWeights

/-! Fixed progression and band definitions with an adjustable truncation depth. -/

namespace CunninghamChain.PrimeModulusSieve

open Finset Filter Real ElliottHalberstamConjecture BrunBlocks PrimeSeedSieve

def truncationLevel (k : ℕ) := 4*(8*(36*k)+29)

lemma tuned_level_bound (H J R : ℕ) (hH : 1 < H) (o : Fin J → Bool)
    (g : Fin J → Finset ℕ)
    (hg : g ∈ Fintype.piFinset (fun i : Fin J => selected (band H i) (R+i.rev.val+2) (o i))) :
    (∏ q ∈ univ.biUnion g, q) ≤ (level H J)^(8*R+28) := by
  classical
  let z (i : Fin J) := level H (i.val+1)
  let r (i : Fin J) := R+i.rev.val+2
  have hs (i : Fin J) := selected_spec (Fintype.mem_piFinset.mp hg i)
  have hd : (↑(univ : Finset (Fin J)) : Set (Fin J)).PairwiseDisjoint g :=
    fun i _ j _ hij => (band_disjoint (H := H) hH.le hij).mono (hs i).1 (hs j).1
  rw [prod_biUnion hd]
  have hcost : (∏ i : Fin J, (z i^(2*r i+1))^2) ≤ (level H J)^(8*R+28) := by
    exact_mod_cast band_cost H J R (by omega)
  refine le_trans (prod_le_prod' (fun i _ => ?_)) hcost
  have hz : 0 < z i := by dsimp [z,level]; positivity
  calc
    _ ≤ ∏ _q ∈ g i, z i := prod_le_prod' (fun q hq => (mem_band.mp ((hs i).1 hq)).2.2)
    _ = z i^(g i).card := prod_const _
    _ ≤ z i^(2*r i+1) := Nat.pow_le_pow_right hz (hs i).2
    _ ≤ _ := Nat.le_self_pow (by decide) _

noncomputable def survivors (x H J W : ℕ) (a : ZMod W)
    (B : (q : ℕ) → Finset (ZMod q)) : Finset ℕ := by
  classical exact (sample x W a).filter fun n =>
    ∀ i : Fin J, (hits (band H i) B n).card = 0

def bandPrimes (H J : ℕ) := (level H J).primesLE \ H.primesLE

theorem mem_bandPrimes {H J q : ℕ} : q∈bandPrimes H J ↔ q.Prime ∧ H<q ∧ q≤level H J := by
  constructor
  · intro h
    have pair := mem_sdiff.mp h
    have z := Nat.mem_primesLE.mp pair.1
    exact ⟨z.2,lt_of_not_ge (fun small => pair.2 (Nat.mem_primesLE.mpr ⟨small,z.2⟩)),z.1⟩
  · rintro ⟨p,lo,hi⟩
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hi,p⟩,fun h => lo.not_ge (Nat.mem_primesLE.mp h).1⟩

theorem union_bands {H : ℕ} (h : 0 < H) (J : ℕ) :
    (univ.biUnion fun i : Fin J => band H i)=bandPrimes H J := by
  ext q
  rw [mem_bandPrimes]
  constructor
  · intro hit
    obtain ⟨i,_,mem⟩ := mem_biUnion.mp hit
    obtain ⟨pr,lo,hi⟩ := mem_band.mp mem
    have mono := level_mono (H:=H) h
    refine ⟨pr,lt_of_le_of_lt ?_ lo,hi.trans (mono i.isLt)⟩
    simpa [level] using mono (Nat.zero_le i.val)
  · rintro ⟨pr,lo,hi⟩
    obtain ⟨i,mem⟩ := band_cover pr lo hi
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem⟩

def tunedLevel (k t : ℕ) := 4*(8*(36*k+t)+29)

noncomputable def bandError (t : ℕ) : ℝ := 1/(2:ℝ)^(t+1)

theorem tuning_cost (J t : ℕ) :
    (∑ i : Fin J,1/(2:ℝ)^(t+i.rev.val+2)) ≤ bandError t := by
  simp only [Nat.add_assoc,pow_add,one_div,mul_inv_rev]
  rw [←sum_mul]
  calc
    _ ≤ (1/2:ℝ)*(2^t)⁻¹ := mul_le_mul_of_nonneg_right (by
      simpa only [pow_add,one_div,mul_inv_rev] using geometric_errors J) (by positivity)
    _ = _ := by simp [bandError,pow_succ]

theorem bandError_bounds (t : ℕ) : 0<bandError t ∧ bandError t ≤ 1/2 := by
  refine ⟨by unfold bandError;positivity,?_⟩
  apply one_div_le_one_div_of_le (by norm_num)
  simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 1≤t+1 by omega)

theorem mass_comparison {ι : Type*} [Fintype ι] (U A ε : ι → ℝ) (δ : ℝ)
    (nn : ∀ i,0 ≤ U i) (ep : ∀ i,0 ≤ ε i ∧ ε i ≤ 1)
    (total : ∑ i, ε i ≤ δ) (bound : ∀ i, (1-ε i)*U i ≤ A i) :
    (1-δ)*(∏ i,U i) ≤ ∏ i,A i := by
  have h := prod_le_prod (s:=univ) (fun i _ => mul_nonneg (sub_nonneg.mpr (ep i).2) (nn i))
    (fun i _ => bound i)
  rw [prod_mul_distrib] at h
  have loose := product_complement (univ : Finset ι) ε (fun i _ => ep i)
  exact (mul_le_mul_of_nonneg_right (by linarith only [loose,total]) (prod_nonneg fun i _ => nn i)).trans h

#print axioms tuning_cost
#print axioms mass_comparison
end CunninghamChain.PrimeModulusSieve
