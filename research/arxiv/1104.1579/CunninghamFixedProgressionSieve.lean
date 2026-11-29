import CunninghamPrimeSieveProductMass
import CunninghamFixedProgressionIntersections
import CunninghamUpperBlockWeights

/-! A lower sieve on prime seeds in an arbitrary fixed unit class. The mass
retains one Mertens product per forbidden residue. -/

namespace CunninghamChain.PrimeModulusSieve

open Finset Filter Real ElliottHalberstamConjecture BrunBlocks PrimeSeedSieve

def truncationLevel (k : ℕ) := 4*(8*(36*k)+29)

private lemma block_level_bound (H J k : ℕ) (hH : 1 < H) (o : Fin J → Bool)
    (g : Fin J → Finset ℕ)
    (hg : g ∈ Fintype.piFinset (fun i : Fin J => selected (band H i) (36*k+i.rev.val+2) (o i))) :
    (∏ q ∈ univ.biUnion g, q) ≤ (level H J)^(8*(36*k)+28) := by
  classical
  let R := 36*k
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

theorem progression_sieve_bounds (x H J k W : ℕ) (hH : 1 < H) (hkH : 2*k ≤ H)
    (wp : 0 < W) (a : ZMod W) (ha : IsUnit a)
    (away : ∀ q, q.Prime → H < q → W.Coprime q)
    (B : (q : ℕ) → Finset (ZMod q))
    (hB : ∀ q, q.Prime → H < q → (B q).card ≤ k)
    (hu : ∀ q, q.Prime → H < q → ∀ b ∈ B q, IsUnit b)
    (hW : W ≤ level H J) (hx : (level H J)^(truncationLevel k) ≤ x)
    (D : ℝ) (herr : ∀ W : ℕ, 0 < W → ∀ S : Finset (Finset ℕ), S ⊆ x.primesLE.powerset →
      (∀ T ∈ S, (W*(∏ q ∈ T, q))^4 ≤ x) →
      (∑ T ∈ S, (k:ℝ)^T.card * E x (W*(∏ q ∈ T, q))) ≤ D) :
    let m := (x.primeCounting : ℝ) / W.totient
    let density := ∏ q∈bandPrimes H J,(1-((B q).card:ℝ)/q.totient)
    m*(density/2) ≤ ((survivors x H J W a B).card : ℝ)+(J+1)*D ∧
      ((survivors x H J W a B).card : ℝ) ≤ 2*m*density+D := by
  classical
  let R := 36*k
  let Z := level H J
  let Q (i : Fin J) := band H i
  let r (i : Fin J) := R+i.rev.val+2
  let u (q : ℕ) := ((B q).card:ℝ)/q.totient
  let U (i : Fin J) (o : Bool) := loc (Q i) (r i) o (fun T => ∏ q ∈ T, u q)
  let ε (i : Fin J) := (1:ℝ)/2^(i.rev.val+2)
  let M := (x.primeCounting:ℝ) / W.totient
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hPro (i : Fin J) := prime_band_truncation H i i.rev.val k hH hkH B hB
  have hl (i : Fin J) : 1/(2:ℝ)^(R+1) ≤ U i false := (hPro i).1
  have hU (i : Fin J) : 0 ≤ U i false := (by positivity : (0:ℝ) ≤ 1/2^(R+1)).trans (hl i)
  have hZ : 0 < Z := by dsimp [Z,level]; positivity
  have hZx : Z ≤ x := (Nat.le_self_pow (by dsimp [truncationLevel]; omega) Z).trans hx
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
      have hb := Nat.mul_le_mul hW (block_level_bound H J k hH o g hg)
      have he : (Z*Z^(8*R+28))^4 = Z^(truncationLevel k) := by
        rw [← pow_succ', ← pow_mul]; congr 1; dsimp [truncationLevel,R]; ring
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
  have half : (1/2:ℝ) ≤ 1-∑ i,ε i := by
    change (1/2:ℝ) ≤ 1 - ∑ i : Fin J, 1/(2:ℝ)^(i.rev.val+2)
    linarith only [geometric_errors J]
  have lower := mul_le_mul half product
    (prod_nonneg (fun q h => sub_nonneg.mpr (prob h).2)) (by linarith only [half])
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
  have top := block_mass_upper (fun i => U i false) b ε hU posε (geometric_errors J) gap
  have regroup : (∏ i,b i)=density := by
    dsimp [density,T,b]
    rw [prod_biUnion (fun i _ j _ ne => hd ne)]
  rw [regroup] at top
  have upper := upper_sample (sample x W a) Q r B
  have central := (abs_le.mp (hmodel (fun _ => false))).2
  have htop := mul_le_mul_of_nonneg_left top hM
  have lower_result : M*(1/2*density) ≤ ((survivors x H J W a B).card:ℝ)+(J+1)*D := by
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
  change M*((∏ q∈bandPrimes H J,(1-u q))/2) ≤ _ ∧ _ ≤ 2*M*(∏ q∈bandPrimes H J,(1-u q))+D
  rw [←changeSet]
  constructor
  · change M*(density/2) ≤ ((survivors x H J W a B).card : ℝ)+(J+1)*D
    simpa only [div_eq_mul_inv,one_mul,mul_comm (2:ℝ)⁻¹] using lower_result
  · change ((survivors x H J W a B).card : ℝ) ≤ 2*M*density+D
    linarith only [upper_result,central,htop]

theorem progression_sieve_count (x H J k W : ℕ) (hH : 1 < H) (hkH : 2*k ≤ H)
    (wide : 8*k^2 ≤ H) (wp : 0 < W) (a : ZMod W) (ha : IsUnit a)
    (away : ∀ q, q.Prime → H < q → W.Coprime q)
    (B : (q : ℕ) → Finset (ZMod q))
    (hB : ∀ q, q.Prime → H < q → (B q).card ≤ k)
    (hu : ∀ q, q.Prime → H < q → ∀ b ∈ B q, IsUnit b)
    (hW : W ≤ level H J) (hx : (level H J)^(truncationLevel k) ≤ x)
    (D : ℝ) (herr : ∀ W : ℕ, 0 < W → ∀ S : Finset (Finset ℕ), S ⊆ x.primesLE.powerset →
      (∀ T ∈ S, (W*(∏ q ∈ T, q))^4 ≤ x) →
      (∑ T ∈ S, (k:ℝ)^T.card * E x (W*(∏ q ∈ T, q))) ≤ D) :
    ((x.primeCounting : ℝ) / W.totient) *
      (1/4 / (∏ q ∈ x.primesLE,(1-1/(q:ℝ))⁻¹)^k) ≤
        ((survivors x H J W a B).card : ℝ) + (J+1)*D := by
  classical
  have both := (progression_sieve_bounds x H J k W hH hkH wp a ha away B hB hu hW hx D herr).1
  let T := bandPrimes H J
  have zx := (Nat.le_self_pow (show truncationLevel k ≠ 0 by dsimp [truncationLevel];omega)
    (level H J)).trans hx
  have sub : T ⊆ x.primesLE := fun q h => Nat.mem_primesLE.mpr
    ⟨(mem_bandPrimes.mp h).2.2.trans zx,(mem_bandPrimes.mp h).1⟩
  have mass := normalized_product H k x (by omega) wide T sub (fun _ h => (mem_bandPrimes.mp h).2.1)
    (fun q => (B q).card) (fun q h => hB q (mem_bandPrimes.mp h).1 (mem_bandPrimes.mp h).2.1)
  let e := (∏ q ∈ x.primesLE,(1-1/(q:ℝ))⁻¹)^k
  have ep : 0 < e := by
    apply pow_pos
    apply prod_pos
    intro q h
    have p : (1:ℝ) < q := by exact_mod_cast (Nat.prime_of_mem_primesLE h).one_lt
    exact inv_pos.mpr (sub_pos.mpr ((div_lt_one (by linarith)).mpr p))
  have normalized := (div_le_iff₀ ep).mpr mass
  apply le_trans _ both
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change 1/4/e ≤ _
  calc
    _ = (1/2/e)/2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right normalized (by norm_num)

#print axioms progression_sieve_bounds
#print axioms progression_sieve_count
end CunninghamChain.PrimeModulusSieve
