import CunninghamTunedBlocks

/-! A truncation parameter makes the relative sieve error arbitrarily small
while the distribution range pays a fixed extra exponent for each increment. -/
namespace CunninghamChain.PrimeModulusSieve
open Finset Filter Real ElliottHalberstamConjecture BrunBlocks PrimeSeedSieve

theorem tuned_progression_bounds (x H J k W t : ℕ) (hH : 1 < H) (hkH : 2*k ≤ H)
    (wp : 0 < W) (a : ZMod W) (ha : IsUnit a)
    (away : ∀ q, q.Prime → H < q → W.Coprime q)
    (B : (q : ℕ) → Finset (ZMod q))
    (hB : ∀ q, q.Prime → H < q → (B q).card ≤ k)
    (hu : ∀ q, q.Prime → H < q → ∀ b ∈ B q, IsUnit b)
    (hW : W ≤ level H J) (hx : (level H J)^(tunedLevel k t) ≤ x)
    (D : ℝ) (herr : ∀ W : ℕ, 0 < W → ∀ S : Finset (Finset ℕ), S ⊆ x.primesLE.powerset →
      (∀ T ∈ S, (W*(∏ q ∈ T, q))^4 ≤ x) →
      (∑ T ∈ S, (k:ℝ)^T.card * E x (W*(∏ q ∈ T, q))) ≤ D) :
    let m := (x.primeCounting : ℝ) / W.totient
    let density := ∏ q∈bandPrimes H J,(1-((B q).card:ℝ)/q.totient)
    m*((1-bandError t)*density) ≤ ((survivors x H J W a B).card : ℝ)+(J+1)*D ∧
      (1-bandError t)*(((survivors x H J W a B).card : ℝ)-D) ≤ m*density := by
  classical
  let R := 36*k
  let Z := level H J
  let Q (i : Fin J) := band H i
  let r (i : Fin J) := R+(t+i.rev.val)+2
  let u (q : ℕ) := ((B q).card:ℝ)/q.totient
  let U (i : Fin J) (o : Bool) := loc (Q i) (r i) o (fun T => ∏ q ∈ T, u q)
  let ε (i : Fin J) := (1:ℝ)/2^(t+i.rev.val+2)
  let M := (x.primeCounting:ℝ) / W.totient
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hPro (i : Fin J) := prime_band_truncation H i (t+i.rev.val) k hH hkH B hB
  have hl (i : Fin J) : 1/(2:ℝ)^(R+1) ≤ U i false := (hPro i).1
  have hU (i : Fin J) : 0 ≤ U i false := (by positivity : (0:ℝ) ≤ 1/2^(R+1)).trans (hl i)
  have hZ : 0 < Z := by dsimp [Z,level]; positivity
  have hZx : Z ≤ x := (Nat.le_self_pow (by dsimp [tunedLevel]; omega) Z).trans hx
  have hprime {q : ℕ} (hq : q ∈ univ.biUnion Q) : q.Prime ∧ H < q ∧ q ≤ x := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hq
    obtain ⟨hp,hl',hh'⟩ := mem_band.mp hi
    have hmono := level_mono (H := H) hH.le
    exact ⟨hp,lt_of_le_of_lt (by simpa [level] using hmono (Nat.zero_le i.val)) hl',
      hh'.trans ((hmono i.isLt).trans hZx)⟩
  have hd := band_disjoint (J := J) (H := H) hH.le
  have hmodel (o : Fin J → Bool) :
      |(∑ n ∈ sample x W a, ∏ i, loc (Q i) (r i) (o i) (fun T => intersection T B n)) -
        M*(∏ i, U i (o i))| ≤ D := by
    let G := Fintype.piFinset (fun i => selected (Q i) (r i) (o i))
    let err (T : Finset ℕ) := (k:ℝ)^T.card * E x (W*(∏ q ∈ T,q))
    have hc (T : Finset ℕ) (hT : T ⊆ univ.biUnion Q) :
        |(∑ n ∈ sample x W a, intersection T B n) - M*(∏ q ∈ T,u q)| ≤ err T := by
      exact sample_intersections x W k wp a ha T (fun _ h => (hprime (hT h)).1)
        (fun q h => away q (hprime (hT h)).1 (hprime (hT h)).2.1) B
        (fun q h => hu q (hprime (hT h)).1 (hprime (hT h)).2.1)
        (fun q h => hB q (hprime (hT h)).1 (hprime (hT h)).2.1)
    apply (block_discrepancy (sample x W a) M Q r o B u err hd hc).trans
    apply herr W wp
    · intro T hT
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hT
      apply mem_powerset.mpr
      intro q hq
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hq
      have h := (selected_spec (Fintype.mem_piFinset.mp hg i)).1 hi
      have hp := hprime (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
      exact Nat.mem_primesLE.mpr ⟨hp.2.2,hp.1⟩
    · intro T hT
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hT
      have weight := tuned_level_bound H J (R+t) hH o g (by
        simpa only [r,Nat.add_assoc] using hg)
      have hb := Nat.mul_le_mul hW weight
      have he : (Z*Z^(8*(R+t)+28))^4 = Z^(tunedLevel k t) := by
        rw [← pow_succ', ← pow_mul]; congr 1; dsimp [tunedLevel,R]; ring
      exact (Nat.pow_le_pow_left hb 4).trans (he ▸ hx)
  have hs := finite_block_lower (sample x W a) M D hM Q r B U ε hU (fun i => (hPro i).2) hmodel
  let T := univ.biUnion Q
  have sub : T ⊆ x.primesLE := fun _ h => Nat.mem_primesLE.mpr ⟨(hprime h).2.2,(hprime h).1⟩
  have prob {q : ℕ} (h : q∈T) : 0 ≤ u q ∧ u q ≤ 1 := by
    have hp := (hprime h).1
    have width := hB q hp (hprime h).2.1
    have lt := (hprime h).2.1
    dsimp [u]
    refine ⟨by positivity, (div_le_one (by exact_mod_cast Nat.totient_pos.mpr hp.pos)).mpr ?_⟩
    exact_mod_cast (show (B q).card ≤ q.totient by rw [Nat.totient_prime hp]; omega)
  have product : (∏ q∈T,(1-u q)) ≤ ∏ i,U i false := by
    dsimp only [T]
    rw [prod_biUnion (fun i _ j _ ne => hd ne)]
    exact prod_le_prod (fun i _ => prod_nonneg (fun q h =>
      sub_nonneg.mpr (prob (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)).2))
      (fun i _ => survival_le_block _ u _ (fun q h => prob (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)))
  let density := ∏ q∈T,(1-u q)
  have total := tuning_cost J t
  have keep : 1-bandError t ≤ 1-∑ i, ε i := by
    change 1-bandError t ≤ 1-∑ i : Fin J, 1/(2:ℝ)^(t+i.rev.val+2)
    linarith only [total]
  have posKeep : 0 ≤ 1-bandError t := by linarith only [(bandError_bounds t).2]
  have lower := mul_le_mul keep product
    (prod_nonneg (fun q h => sub_nonneg.mpr (prob h).2)) (posKeep.trans keep)
  have low := (mul_le_mul_of_nonneg_left lower hM).trans hs
  rw [Fintype.card_fin] at low
  have posε (i : Fin J) : 0 ≤ ε i ∧ ε i ≤ 1 := by
    dsimp [ε]
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))⟩
  let b (i : Fin J) := ∏ q∈Q i,(1-u q)
  have gap (i : Fin J) : (1-ε i)*U i false ≤ b i := by
    have g := block_gap (Q i) u (r i) (fun q h => prob (mem_biUnion.mpr ⟨i,mem_univ _,h⟩))
    change U i false - U i true ≤ b i at g
    have cap : U i true ≤ ε i * U i false := (hPro i).2
    linarith only [g,cap]
  have top := mass_comparison (fun i => U i false) b ε _ hU posε total gap
  have regroup : (∏ i,b i)=density := by
    dsimp [density,T,b]
    rw [prod_biUnion (fun i _ j _ ne => hd ne)]
  rw [regroup] at top
  have upper := upper_sample (sample x W a) Q r B
  have central := (abs_le.mp (hmodel (fun _ => false))).2
  have htop := mul_le_mul_of_nonneg_left top hM
  have lower_result : M*((1-bandError t)*density) ≤ ((survivors x H J W a B).card:ℝ)+(J+1)*D := by
    convert! low using 3
    apply congrArg Finset.card
    ext p
    simp only [survivors,mem_filter,Q]
  have upper_result : ((survivors x H J W a B).card:ℝ) ≤
      ∑ n∈sample x W a,∏ i,loc (Q i) (r i) false (fun T => intersection T B n) := by
    convert! upper using 2
    apply congrArg Finset.card
    ext p
    simp only [survivors,mem_filter,Q]
  have changeSet : T=bandPrimes H J := union_bands hH.le J
  change M*((1-bandError t)*(∏ q∈bandPrimes H J,(1-u q))) ≤ _ ∧
    (1-bandError t)*(((survivors x H J W a B).card:ℝ)-D) ≤ M*(∏ q∈bandPrimes H J,(1-u q))
  rw [←changeSet]
  refine ⟨lower_result,?_⟩
  have major : ((survivors x H J W a B).card:ℝ)-D ≤ M*∏ i,U i false := by
    linarith only [upper_result,central]
  calc
    _ ≤ (1-bandError t)*(M*∏ i,U i false) := mul_le_mul_of_nonneg_left major posKeep
    _ = M*((1-bandError t)*∏ i,U i false) := by ring
    _ ≤ _ := htop

#print axioms tuned_progression_bounds
end CunninghamChain.PrimeModulusSieve
