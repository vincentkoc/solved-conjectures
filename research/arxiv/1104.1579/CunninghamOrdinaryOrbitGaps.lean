import CunninghamJointLogarithmicGaps
import ThetaNaturalPrimeMeans

/-! Ordinary prime counts for simultaneous gaps of logarithmic length in both Cunningham orbits. -/
namespace CunninghamChain.OrbitIsolation
open Finset Filter Real Topology PrimeMass
open Arxiv.«2501.03234».ThetaPrimeDensity Arxiv.«2501.03234».ThetaNaturalPrimeMeans

private lemma selected_weight (E : Set ℕ) (N : ℕ) :
    selectedPsi (fun p => p.Prime ∧ p∈E) N = ∑ p ∈ range N, weight E p := by
  classical
  unfold selectedPsi
  apply sum_congr rfl
  intro p _
  by_cases hp : p.Prime <;> simp [weight,hp,ArithmeticFunction.vonMangoldt_apply_prime]

private lemma selected_primes (E : Set ℕ) (N : ℕ) :
    primeSet (fun p => p.Prime ∧ p∈E) N = primeSet (fun p => p∈E) N := by
  classical
  ext p
  simp only [primeSet,mem_filter]
  constructor
  · rintro ⟨hp,_,h⟩; exact ⟨hp,h⟩
  · rintro ⟨hp,h⟩; exact ⟨hp,Nat.prime_of_mem_primesLE hp,h⟩

private lemma count_scale (hAP : ProgressionMangoldt) :
    Tendsto (fun N : ℕ => (N.primeCounting:ℝ)*log N/N) atTop (𝓝 1) := by
  have h := prime_count_of_mangoldt (hAP (q:=1) (a:=0) (by decide) (by decide) (by decide))
  simpa [primeSet,Nat.mod_one,Nat.primesLE_card_eq_primeCounting] using h

private theorem count_bound_of_weight {E : Set ℕ} {D : ℝ} (hd : 0<D)
    (hAP : ProgressionMangoldt)
    (bound : ∀ᶠ N : ℕ in atTop, ∑ p ∈ range N, weight E p ≤ D*N) :
    ∀ᶠ N : ℕ in atTop, ((primeSet (fun p => p∈E) N).card:ℝ)/N.primeCounting ≤ 6*D := by
  have err := (selected_count_error (fun _ p => p.Prime ∧ p∈E)).eventually_lt_const hd
  have lower := (count_scale hAP).eventually_const_lt (by norm_num : (1/2:ℝ)<1)
  filter_upwards [err,lower,(tendsto_add_atTop_nat 1).eventually bound,eventually_gt_atTop 1]
    with N he hl hw hn
  rw [selected_primes,selected_weight] at he
  have n : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have lg : 0<log (N:ℝ) := log_pos (by exact_mod_cast hn)
  have pi : 0<(N.primeCounting:ℝ) := by
    by_contra! h
    have z := mul_nonpos_of_nonpos_of_nonneg h lg.le
    have := div_nonpos_of_nonpos_of_nonneg z n.le
    linarith
  apply (div_le_iff₀ pi).mpr
  apply (le_of_mul_le_mul_right · lg)
  rw [div_lt_iff₀ n] at he
  rw [lt_div_iff₀ n] at hl
  push_cast at hw
  have nn : 1≤(N:ℝ) := by exact_mod_cast hn.le
  nlinarith only [he,hl,hw,mul_le_mul_of_nonneg_left nn hd.le,
    mul_le_mul_of_nonneg_left hl.le hd.le]

private lemma ancestor_fraction :
    Tendsto (fun N : ℕ => ((primesWithAncestor N).card:ℝ)/N.primeCounting) atTop (𝓝 0) := by
  classical
  have clean := density_one_clean_orbits (H:=fun _ => 0) (by simp)
  have diff := (tendsto_const_nhds (x:=(1:ℝ))).sub clean
  rw [sub_self] at diff
  apply diff.congr'
  filter_upwards [Nat.tendsto_primeCounting.eventually_gt_atTop 0] with N hp
  have card : (cleanPrimes N (fun _ => 0)).card + (primesWithAncestor N).card = N.primeCounting := by
    rw [←Nat.primesLE_card_eq_primeCounting]
    have eq : cleanPrimes N (fun _ => 0) = N.primesLE.filter (fun p => ¬HasPrimeAncestor p) := by
      ext p
      simp [cleanPrimes,CleanOrbit]
      grind
    rw [eq]
    simpa [primesWithAncestor,add_comm] using
      (card_filter_add_card_filter_not (s:=N.primesLE) (p:=HasPrimeAncestor))
  change 1 - _ / _ = _
  have h : (N.primeCounting:ℝ)≠0 := by exact_mod_cast hp.ne'
  field_simp
  have sum : ((cleanPrimes N (fun _ => 0)).card:ℝ)+(primesWithAncestor N).card=N.primeCounting := by exact_mod_cast card
  linarith only [sum]

private lemma mem_selected {P : ℕ → Prop} {N p : ℕ} :
    p∈primeSet P N ↔ p∈N.primesLE ∧ P p := by classical simp [primeSet]

private lemma count_class_cover (c : ℝ) {W A : ℕ} (ap : A<W) (N : ℕ) :
    (primeSet (fun n => n%W=A) N).card ≤
    (primeSet (fun p => p∈isolatedClass c W A ∧ ¬HasPrimeAncestor p) N).card +
    (primeSet (fun p => p∈returningClass c W A) N).card + (primesWithAncestor N).card + (W+1) := by
  classical
  let G := primeSet (fun p => p∈isolatedClass c W A ∧ ¬HasPrimeAncestor p) N
  let R := primeSet (fun p => p∈returningClass c W A) N
  let B := primesWithAncestor N
  have inc : primeSet (fun n => n%W=A) N ⊆ ((G∪R)∪B)∪range (W+1) := by
    intro p hp
    obtain ⟨hp,ha⟩ : p∈N.primesLE ∧ p%W=A := mem_selected.mp hp
    by_cases large : W<p
    · apply mem_union_left
      by_cases anc : HasPrimeAncestor p
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,anc⟩)
      apply mem_union_left
      have cl : p ≡ A [MOD W] := by
        change p%W = A%W
        rw [Nat.mod_eq_of_lt ap,ha]
      by_cases early : EarlyReturn c p
      · exact mem_union_right _ (mem_selected.mpr ⟨hp,large,cl,early⟩)
      · exact mem_union_left _ (mem_selected.mpr ⟨hp,⟨Nat.prime_of_mem_primesLE hp,cl,early⟩,anc⟩)
    · exact mem_union_right _ (mem_range.mpr (by omega))
  have a := card_union_le (G∪R∪B) (range (W+1))
  have b := card_union_le (G∪R) B
  have d := card_union_le G R
  have i := card_le_card inc
  rw [card_range] at a
  change _ ≤ G.card + R.card + B.card + (W+1)
  omega

/-- For every logarithmic radius, a reduced progression has arbitrarily small
relative loss in its ordinary count from requiring both forward gaps and
excluding every prime ancestor. -/
theorem ordinary_clean_progression_of_pnt (hAP : ProgressionMangoldt)
    {c ε : ℝ} (hc : 0≤c) (he : 0<ε) :
    ∃ W A : ℕ, 0<W ∧ A<W ∧ A.Coprime W ∧ ∀ᶠ N : ℕ in atTop,
      (1-ε)/(W.totient:ℝ) ≤
      ((primeSet (fun p => p∈isolatedClass c W A ∧ ¬HasPrimeAncestor p) N).card:ℝ)/N.primeCounting := by
  classical
  let δ := ε/96
  have hd : 0<δ := by dsimp [δ]; positivity
  obtain ⟨W,A,wp,ap,unit,params⟩ := sparse_returning_parameters hc hd
  have w : 0<(W:ℝ) := by exact_mod_cast wp
  have t : 0<(W.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr wp
  let η := ε / (4 * W.totient)
  have hη : 0<η := by dsimp [η]; positivity
  have base := (class_prime_density hAP wp unit ap).eventually_const_lt
    (sub_lt_self (1/(W.totient:ℝ)) hη)
  have ret := count_bound_of_weight (E:=returningClass c W A) (D:=4*δ/W) (by positivity) hAP
    (weight_bound_of_parameter_bound hd.le wp ap params)
  have small := (tendsto_const_nhds (x:=((W+1:ℕ):ℝ))).div_atTop
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp Nat.tendsto_primeCounting)
  have rel : 6*(4*δ/(W:ℝ)) ≤ η := by
    have tw : (W.totient:ℝ)≤W := by exact_mod_cast Nat.totient_le W
    calc 6*(4*δ/(W:ℝ)) = (ε/4)/W := by dsimp [δ]; ring
         _ ≤ (ε/4)/W.totient := div_le_div_of_nonneg_left (by positivity) t tw
         _ = η := by dsimp [η]; ring
  refine ⟨W,A,wp,ap,unit,?_⟩
  filter_upwards [base,ret,ancestor_fraction.eventually_lt_const hη,small.eventually_lt_const hη]
    with N classCount returns ancestry smallCount
  have cover := count_class_cover c ap N
  have sum : ((primeSet (fun n => n%W=A) N).card:ℝ)/N.primeCounting ≤
      ((primeSet (fun p => p∈isolatedClass c W A ∧ ¬HasPrimeAncestor p) N).card:ℝ)/N.primeCounting +
      ((primeSet (fun p => p∈returningClass c W A) N).card:ℝ)/N.primeCounting +
      ((primesWithAncestor N).card:ℝ)/N.primeCounting + ((W+1:ℕ):ℝ)/N.primeCounting := by
    rw [←add_div,←add_div,←add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast cover) (Nat.cast_nonneg _)
  have target : (1-ε)/(W.totient:ℝ) = 1/(W.totient:ℝ)-4*η := by dsimp [η]; ring
  change ((W+1:ℕ):ℝ)/N.primeCounting < η at smallCount
  rw [target]
  linarith only [classCount,returns,ancestry,smallCount,sum,rel]

#print axioms ordinary_clean_progression_of_pnt


/-- The same lower bound holds in every sufficiently late interval that contains
at least a fixed fraction of all primes through its upper endpoint. -/
theorem ordinary_clean_intervals_of_pnt (hAP : ProgressionMangoldt)
    {c ε θ : ℝ} (hc : 0≤c) (he : 0<ε) (hw : 0<θ) :
    ∃ W A : ℕ, 0<W ∧ A<W ∧ A.Coprime W ∧ ∀ᶠ M : ℕ in atTop, ∀ N ≥ M,
      θ*N.primeCounting ≤ (N.primeCounting:ℝ)-M.primeCounting →
      (1-ε)/(W.totient:ℝ) ≤
        (((primeSet (fun p => M<p ∧ p∈isolatedClass c W A ∧ ¬HasPrimeAncestor p) N).card:ℝ) /
          ((N.primeCounting:ℝ)-M.primeCounting)) := by
  classical
  let κ := ε*θ/2
  have hk : 0<κ := by dsimp [κ]; positivity
  obtain ⟨W,A,wp,ap,unit,good⟩ := ordinary_clean_progression_of_pnt hAP hc hk
  have t : 0<(W.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr wp
  let G := fun p => p∈isolatedClass c W A ∧ ¬HasPrimeAncestor p
  have high := (class_prime_density hAP wp unit ap).eventually_lt_const
    (show 1/(W.totient:ℝ)<(1+κ)/W.totient by apply (div_lt_div_iff_of_pos_right t).mpr; linarith)
  obtain ⟨B,hB⟩ := eventually_atTop.mp good
  refine ⟨W,A,wp,ap,unit,?_⟩
  filter_upwards [high,eventually_ge_atTop B,Nat.tendsto_primeCounting.eventually_gt_atTop 0]
    with M hM big mp
  intro N mn wide
  have mono : M.primeCounting≤N.primeCounting := Nat.monotone_primeCounting mn
  have m : 0<(M.primeCounting:ℝ) := by exact_mod_cast mp
  have n : 0<(N.primeCounting:ℝ) := by exact_mod_cast mp.trans_le mono
  have den : 0<(N.primeCounting:ℝ)-M.primeCounting := (mul_pos hw n).trans_le wide
  have low := (le_div_iff₀ n).mp (hB N (big.trans mn))
  have cl := (div_lt_iff₀ m).mp hM
  have upper : ((primeSet G M).card:ℝ) ≤ (1+κ)/W.totient*M.primeCounting := by
    apply le_trans _ cl.le
    exact_mod_cast Finset.card_le_card (show primeSet G M ⊆ primeSet (fun p => p%W=A) M by
      intro p hp
      obtain ⟨pp,⟨_,eq,_⟩,_⟩ := mem_selected.mp hp
      change p%W=A%W at eq
      exact mem_selected.mpr ⟨pp,eq.trans (Nat.mod_eq_of_lt ap)⟩)
  have incl : primeSet G M ⊆ primeSet G N := by
    intro p hp
    obtain ⟨pp,pg⟩ := mem_selected.mp hp
    exact mem_selected.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE pp).trans mn,Nat.prime_of_mem_primesLE pp⟩,pg⟩
  have diff : primeSet (fun p => M<p ∧ G p) N = primeSet G N \ primeSet G M := by
    ext p
    simp only [mem_selected,Finset.mem_sdiff,Nat.mem_primesLE]
    grind
  have band_card : ((primeSet (fun p => M<p ∧ G p) N).card:ℝ) =
      ((primeSet G N).card:ℝ) - (primeSet G M).card := by
    rw [diff,card_sdiff_of_subset incl,Nat.cast_sub (card_le_card incl)]
  apply (le_div_iff₀ den).mpr
  change _ ≤ ((primeSet (fun p => M<p ∧ G p) N).card:ℝ)
  rw [band_card]
  change (1-κ)/(W.totient:ℝ)*N.primeCounting ≤ ((primeSet G N).card:ℝ) at low
  have loss : κ*((N.primeCounting:ℝ)+M.primeCounting) ≤ ε*((N.primeCounting:ℝ)-M.primeCounting) := by
    have sm : (M.primeCounting:ℝ)≤N.primeCounting := by exact_mod_cast mono
    have half := mul_le_mul_of_nonneg_left sm hk.le
    have width := mul_le_mul_of_nonneg_left wide he.le
    dsimp [κ] at half ⊢
    nlinarith only [half,width]
  have ar : (1-ε)/(W.totient:ℝ)*((N.primeCounting:ℝ)-M.primeCounting) ≤
      (1-κ)/(W.totient:ℝ)*N.primeCounting - (1+κ)/(W.totient:ℝ)*M.primeCounting := by
    field_simp
    nlinarith only [loss]
  linarith only [ar,low,upper]

#print axioms ordinary_clean_intervals_of_pnt

/-- A positive lower fraction of all prime seeds avoids both forward orbits
through c log p and has no prime ancestor at any positive depth. -/
theorem positive_lower_logarithmic_gaps_of_pnt (hAP : ProgressionMangoldt)
    {c : ℝ} (hc : 0≤c) :
    PositiveLowerPrimeDensity (fun p => ¬HasPrimeAncestor p ∧
      ∀ j : ℕ, 0<j → (j:ℝ)≤c*log p →
        ¬(firstKindTerm p j).Prime ∧ ¬(secondKindTerm p j).Prime) := by
  classical
  obtain ⟨W,A,wp,_,_,good⟩ := ordinary_clean_progression_of_pnt hAP hc (by norm_num : (0:ℝ)<1/2)
  have t : 0<(W.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr wp
  refine ⟨(1-1/2)/(W.totient:ℝ),div_pos (by norm_num) t,?_⟩
  filter_upwards [good,Nat.tendsto_primeCounting.eventually_gt_atTop 0] with N enough hp
  apply ((le_div_iff₀ (by exact_mod_cast hp : 0<(N.primeCounting:ℝ))).mp enough).trans
  exact_mod_cast card_le_card (show primeSet (fun p => p∈isolatedClass c W A ∧ ¬HasPrimeAncestor p) N ⊆ _ by
    intro p hp
    obtain ⟨hpr,⟨_,_,gap⟩,anc⟩ := mem_selected.mp hp
    apply mem_selected.mpr
    refine ⟨hpr,anc,?_⟩
    rintro (_|i) hj size
    · omega
    · exact ⟨fun fst => gap ⟨true,i,size,fst⟩,fun snd => gap ⟨false,i,size,snd⟩⟩)

#print axioms positive_lower_logarithmic_gaps_of_pnt

end CunninghamChain.OrbitIsolation
