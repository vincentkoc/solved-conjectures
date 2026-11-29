import Green33RepairCoreRows
import Green33RepairRecordCutoff

/-! A sharp residual cost inequality and the uncovered fraction required
to match the existing 18-label cyclic construction modulo 130. -/
open Finset
namespace Green33WeightedFrontier
open Green33ApproximateCovers
variable {M : ℕ+}

theorem frontier_bounds (A L : Finset (ZMod M)) (b d : ZMod M → ℕ)
    (base : ∀ a∈A,1≤b a) (pos : ∀ u∈L,0<d u)
    (cover : ∀ z∉strictSums A, ∃ a∈A, ∃ u∈L, a+u=z ∧ d u≤b a) :
    let K : ℝ := (A.card:ℝ)+(unitSites L d).card
    let e : ℝ := (coreRows A L d)ᶜ.card
    let T := certificateCost A L b d
    K≤T ∧ 2*e≤(T-K)^2 ∧ 4*e≤T^2 := by
  let U := highSites L d
  let X := expansion A b
  let Y := charge U d
  let S := ∑ a∈A,(b a:ℝ)
  let e : ℝ := (coreRows A L d)ᶜ.card
  let K : ℝ := (A.card:ℝ)+(unitSites L d).card
  let T := certificateCost A L b d
  change K≤T ∧ 2*e≤(T-K)^2 ∧ 4*e≤T^2
  have xp : 0≤X := sum_nonneg (fun a ha => sub_nonneg.mpr (by exact_mod_cast base a ha))
  have yp : 0≤Y := sum_nonneg (fun u _ => by positivity)
  have sp : 0≤S := sum_nonneg (fun u _ => Nat.cast_nonneg _)
  have total : T=K+(X+Y) := split_cost A L b d
  have first : S=(A.card:ℝ)+X := by simp [S,X,expansion,sum_sub_distrib]
  have count : e≤((widePairs A U b d).card:ℝ) := by dsimp [e,U]; exact_mod_cast residual_pair_count A L b d cover
  have high (u) (hu : u∈U) : 2≤d u := by
    obtain ⟨member,ne⟩ := mem_filter.mp hu
    have positive := pos u member
    omega
  obtain ⟨expanded,whole⟩ := mixed_pair_charges A U b d base high
  change _≤2*X*Y at expanded
  change _≤S*Y at whole
  have ep := count.trans expanded
  have ew := count.trans whole
  have magnitude : S+Y≤T := by dsimp only [K] at total; linarith [Nat.cast_nonneg (α:=ℝ) (unitSites L d).card]
  have comp := sq_le_sq' (by linarith : -T≤S+Y) magnitude
  refine ⟨by linarith,?_,?_⟩
  · rw [total]
    nlinarith only [ep,sq_nonneg (X-Y)]
  · nlinarith only [ew,sq_nonneg (S-Y),comp]

theorem near_record_core (A L : Finset (ZMod M)) (nonempty : A.Nonempty) (b d : ZMod M → ℕ)
    (base : ∀ a∈A,1≤b a) (pos : ∀ u∈L,0<d u)
    (cover : ∀ z∉strictSums A, ∃ a∈A, ∃ u∈L, a+u=z ∧ d u≤b a)
    (record : 65*(certificateCost A L b d)^2≤162*(M:ℝ)) :
    65*(coreRows A L d)ᶜ.card < M.val := by
  let K : ℝ := (A.card:ℝ)+(unitSites L d).card
  let e : ℝ := (coreRows A L d)ᶜ.card
  let T := certificateCost A L b d
  obtain ⟨low,extra,all⟩ := frontier_bounds A L b d base pos cover
  change K≤T at low
  change 2*e≤(T-K)^2 at extra
  change 4*e≤T^2 at all
  have partition : ((coreRows A L d).card:ℝ)+e=M := by
    dsimp [e]
    exact_mod_cast (by simpa only [ZMod.card] using card_add_card_compl (coreRows A L d) :
      (coreRows A L d).card+(coreRows A L d)ᶜ.card=M.val)
  have bound : 2*((coreRows A L d).card:ℝ)<K^2 := by dsimp [K]; exact_mod_cast core_capacity A L d nonempty
  have cert := record_cutoff (M:=(M:ℝ)) (e:=e) (K:=K) (P:=T-K) (by positivity)
    (by dsimp [K]; positivity) (sub_nonneg.mpr low) (by linarith) extra (by simpa using all)
    (by simpa [T] using record)
  dsimp only [e] at cert
  exact_mod_cast cert

/-- At the benchmark or better, the density of residual rows is quadratic in
the squared-coefficient excess over the unordered-pair lower bound. -/
theorem quadratic_defect (A L : Finset (ZMod M)) (nonempty : A.Nonempty) (b d : ZMod M → ℕ)
    (base : ∀ a∈A,1≤b a) (pos : ∀ u∈L,0<d u)
    (cover : ∀ z∉strictSums A, ∃ a∈A, ∃ u∈L, a+u=z ∧ d u≤b a)
    (record : 65*(certificateCost A L b d)^2≤162*(M:ℝ)) :
    let e : ℝ := (coreRows A L d)ᶜ.card
    1024*e*(M:ℝ) < 65*((certificateCost A L b d)^2-2*(M:ℝ))^2 := by
  let K : ℝ := (A.card:ℝ)+(unitSites L d).card
  let T := certificateCost A L b d
  let e : ℝ := (coreRows A L d)ᶜ.card
  let P := T-K
  change 1024*e*(M:ℝ)<65*(T^2-2*(M:ℝ))^2
  have split : ((coreRows A L d).card:ℝ)+e=M := by
    dsimp [e]
    exact_mod_cast (by simpa only [ZMod.card] using card_add_card_compl (coreRows A L d) :
      (coreRows A L d).card+(coreRows A L d)ᶜ.card=M.val)
  have capacity : 2*((coreRows A L d).card:ℝ)<K^2 := by dsimp [K]; exact_mod_cast core_capacity A L d nonempty
  obtain ⟨low,gap,_⟩ := frontier_bounds A L b d base pos cover
  change K≤T at low
  change 2*e≤P^2 at gap
  have ep : 0≤e := by dsimp [e]; positivity
  have pp : 0≤P := sub_nonneg.mpr low
  have kp : 0≤K := by dsimp [K]; positivity
  have total : T=K+P := by dsimp [P]; ring
  have product := mul_le_mul (show 2*((M:ℝ)-e)≤K^2 by linarith) gap
    (show 0≤2*e by linarith) (sq_nonneg K)
  have outer : 2*K*P<T^2-2*(M:ℝ) := by rw [total]; nlinarith only [capacity,split,gap]
  have q := mul_self_lt_mul_self (show 0≤2*K*P from mul_nonneg (mul_nonneg (by norm_num) kp) pp) outer
  have cutoff : 65*e<(M:ℝ) := by
    have cutoffNat := near_record_core A L nonempty b d base pos cover record
    change 65*((coreRows A L d)ᶜ.card:ℝ)<(M.val:ℝ)
    exact_mod_cast cutoffNat
  nlinarith only [q,product,mul_nonneg ep (sub_nonneg.mpr cutoff.le)]

#print axioms quadratic_defect
#print axioms frontier_bounds
#print axioms near_record_core
end Green33WeightedFrontier
