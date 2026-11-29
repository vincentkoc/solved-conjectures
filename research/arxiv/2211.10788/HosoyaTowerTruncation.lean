import HosoyaFiniteTowerDensity
import ThetaNaturalPrimeMeans

/-! Two reduced residue classes for each auxiliary prime control all deeper tests. -/
namespace Arxiv.«2211.10788».PrimaryObstructions
open Filter Topology Finset
open Arxiv.«2501.03234».ThetaNaturalPrimeMeans
open scoped Classical
noncomputable section

private abbrev modulus (l : Nat.Primes) (r : ℕ) := l.val^(r+1)
private theorem modulus_gt (l : Nat.Primes) (r : ℕ) : 1 < modulus l r :=
  Nat.one_lt_pow (Nat.succ_ne_zero _) l.property.one_lt

private theorem residues {d p : ℕ} (hd : 1<d) (hp : 0<p) (h : d∣p-1 ∨ d∣p+1) :
    p%d=1 ∨ p%d=d-1 := by
  rcases h with h|h
  · left
    have e := ((Nat.modEq_iff_dvd' hp).mpr h).symm
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt hd] using e
  · right
    have z := Nat.mod_eq_zero_of_dvd h
    rw [Nat.add_mod,Nat.mod_eq_of_lt hd] at z
    have lb := Nat.le_of_dvd (by omega : 0 < p%d+1) (Nat.dvd_of_mod_eq_zero z)
    have ub := Nat.mod_lt p (by omega : 0<d)
    omega

private def residueShare (d a X : ℕ) := share (fun p => p%d=a) X
private def tailShare (s : Finset Nat.Primes) (r X : ℕ) : ℝ :=
  ∑ l∈s, (residueShare (modulus l r) 1 X + residueShare (modulus l r) (modulus l r-1) X)

/-- Upper bound for the density missed after depth `r ≥ 1`. -/
def tailBound (s : Finset Nat.Primes) (r : ℕ) : ℝ := ∑ l∈s, 2/((modulus l r).totient:ℝ)

theorem share_mono {P Q : ℕ → Prop} (h : ∀ p, p.Prime → P p → Q p) (X : ℕ) :
    share P X ≤ share Q X := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (monotone_filter_right _ (fun p hp => h p (Nat.prime_of_mem_primesLE hp)))

private theorem tower_le (s : Finset Nat.Primes) {r : ℕ} (hr : 0<r) (X : ℕ) :
    share (towerFailure s) X ≤ share (boundedFailure s r) X + tailShare s r X := by
  let good := X.primesLE.filter (boundedFailure s r)
  let primesWith (P : ℕ → Prop) := X.primesLE.filter P
  let cell := fun d a : ℕ => primesWith (fun p => p%d=a)
  have in_cell {p d a : ℕ} (mem : p∈X.primesLE) (h : p%d=a) : p∈cell d a := by
    simpa only [cell,primesWith,mem_filter] using And.intro mem h
  let pair := fun l : Nat.Primes => cell (modulus l r) 1 ∪ cell (modulus l r) (modulus l r-1)
  have cover : X.primesLE.filter (towerFailure s) ⊆ good ∪ s.biUnion pair := by
    intro p hp
    obtain ⟨mem,hit⟩ := mem_filter.mp hp
    by_cases short : boundedFailure s r p
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,short⟩)
    · have prime := Nat.prime_of_mem_primesLE mem
      obtain ⟨l,hl,div⟩ := escape_classes hr prime hit short
      refine mem_union_right _ (mem_biUnion.mpr ⟨l,hl,?_⟩)
      rcases residues (modulus_gt l r) prime.pos div with h|h
      · exact mem_union_left _ (in_cell mem h)
      · exact mem_union_right _ (in_cell mem h)
  have size := (card_le_card cover).trans (card_union_le good (s.biUnion pair))
  have upper := size.trans (Nat.add_le_add_left
    (card_biUnion_le.trans (sum_le_sum (fun l (_ : l∈s) => card_union_le (cell (modulus l r) 1)
      (cell (modulus l r) (modulus l r-1))))) good.card)
  unfold share tailShare residueShare
  simp only [share,←add_div,←sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast upper

private theorem tailShare_limit (ap : ProgressionMangoldt) (s : Finset Nat.Primes) (r : ℕ) :
    Tendsto (tailShare s r) atTop (𝓝 (tailBound s r)) := by
  unfold tailShare tailBound
  apply tendsto_finsetSum
  intro l _
  let d := modulus l r
  have hd : 1<d := modulus_gt l r
  have H₁ := class_prime_density ap hd.le (Nat.coprime_one_left d) hd
  have H₂ := class_prime_density ap hd.le ((Nat.coprime_self_sub_left hd.le).mpr (Nat.coprime_one_left d))
    (show d-1<d by omega)
  convert H₁.add H₂ using 1
  · rfl
  · congr 1; ring

theorem tailBound_zero (s : Finset Nat.Primes) : Tendsto (tailBound s) atTop (𝓝 0) := by
  have each (l : Nat.Primes) : Tendsto (fun r => 2/((modulus l r).totient:ℝ)) atTop (𝓝 0) := by
    have large := tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast l.property.one_lt : 1<(l.val:ℝ))
    have pos : 0 < ((l.val-1:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt l.property.one_lt
    have h := (tendsto_const_nhds (x:=(2:ℝ)/((l.val-1:ℕ):ℝ))).div_atTop large
    apply h.congr
    intro r
    rw [Nat.totient_prime_pow_succ l.property r]
    push_cast
    ring
  unfold tailBound
  simpa only [sum_const_zero] using tendsto_finsetSum s (fun l _ => each l)

theorem finite_le_tower_share (s : Finset Nat.Primes) (r X : ℕ) :
    share (boundedFailure s r) X ≤ share (towerFailure s) X :=
  share_mono (fun _ _ => bounded_le_tower) X

/-- The upper comparison has an ordinary prime limit for every fixed truncation. -/
theorem upper_approximation (ap : ProgressionMangoldt) (s : Finset Nat.Primes) {r : ℕ} (hr : 0<r) :
    ∃ T : ℕ → ℝ, Tendsto T atTop (𝓝 (tailBound s r)) ∧
      ∀ X, share (towerFailure s) X ≤ share (boundedFailure s r) X + T X :=
  ⟨tailShare s r,tailShare_limit ap s r,tower_le s hr⟩

#print axioms upper_approximation
#print axioms tailBound_zero
end
end Arxiv.«2211.10788».PrimaryObstructions
