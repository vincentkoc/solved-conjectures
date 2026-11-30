import Green51DyadicPopularProfile

/-! # Uniform additive error over all representation thresholds -/

open scoped Pointwise

open Finset Green53BasisHoles Green51SparseFlatMatchings Green51TypicalGraphDoubles Green51RectangularGraphFlats Green51PopularGraphDimensions
namespace Green51PolynomialPopularFlats
open scoped Classical Pointwise
local notation "F" => ZMod 2

def profile_value (n h : ℕ) := Nat.log 2 n-Nat.log 2 h
def profile_error (n : ℕ) := 5*Nat.log 2 (Nat.log 2 n+1)+64

noncomputable def all_failures {n x m : ℕ} (E : Cube n ≃ₗ[F] Cube x×Cube m) :
    Finset (Cube x→Cube m) := univ.filter fun f => ∃ h, 0<h ∧
      (profile_error n+popular_rank E.toAddEquiv f h<profile_value n h ∨
       profile_value n h+profile_error n<popular_rank E.toAddEquiv f h)

theorem threshold_cover {n x m : ℕ} (E : Cube n ≃ₗ[F] Cube x×Cube m) :
    all_failures E⊆(range (Nat.log 2 n+1)).biUnion (level_failure E) := by
  classical
  intro f hf
  obtain ⟨h,hp,bad⟩ := (mem_filter.mp hf).2
  let L := Nat.log 2 n
  let j := min (Nat.log 2 h) L
  have jl : j≤L := min_le_right ..
  have jh : j≤Nat.log 2 h := min_le_left ..
  have pv : profile_value n h=L-j := by dsimp [profile_value,j,L];omega
  have bot : 2^j≤h := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) jh).trans (Nat.pow_log_le_self 2 (by omega))
  have anti {a b : ℕ} (le : a≤b) : popular_rank E.toAddEquiv f b≤popular_rank E.toAddEquiv f a := by
    unfold popular_rank
    apply maxCosetDim_mono
    exact popular_antitone _ le
  refine mem_biUnion.mpr ⟨j,mem_range.mpr (by change j<L+1;omega),?_⟩
  rcases bad with low|high
  · apply mem_union_right
    have strict : j<L := by rw [pv] at low;omega
    have eq : j=Nat.log 2 h := by dsimp [j] at strict ⊢;omega
    have up : h≤2*2^j := by
      rw [eq];simpa only [pow_succ,Nat.mul_comm] using (Nat.lt_pow_succ_log_self (by decide : 1<(2:ℕ)) h).le
    have move := anti up
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    change popular_rank E.toAddEquiv f (2*2^j)<lower_level n j
    rw [pv] at low;unfold profile_error at low;unfold lower_level
    change 5*Nat.log 2 (L+1)+64+_ < L-j at low
    change _<L-j-(2*Nat.log 2 (L+1)+10)
    omega
  · apply mem_union_left
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    change upper_level n j<popular_rank E.toAddEquiv f (2^j)
    exact ((show profile_value n h+profile_error n=upper_level n j by rw [pv];unfold profile_error upper_level;dsimp [L];omega) ▸ high).trans_le (anti bot)

theorem uniform_tail {n x m : ℕ} (E : Cube n ≃ₗ[F] Cube x×Cube m) (dim : n=x+m)
    (large : 2^40≤n) (left : m≤x) (right : x≤ m+1) :
    fraction (all_failures E)≤10*((Nat.log 2 n:ℝ)+1)/(2:ℝ)^(m/2) := by
  classical
  let R := range (Nat.log 2 n+1)
  have raw := (card_le_card (threshold_cover E)).trans card_biUnion_le
  have hp : 0<(Fintype.card (Cube m):ℝ)^Fintype.card (Cube x) := by positivity
  have count : fraction (all_failures E)≤∑ j∈R, fraction (level_failure E j) := by
    unfold fraction;rw [←sum_div];apply div_le_div_of_nonneg_right _ hp.le;exact_mod_cast raw
  calc
    _ ≤ ∑ j∈R, fraction (level_failure E j) := count
    _ ≤ ∑ _j∈R, (10:ℝ)/2^(m/2) := sum_le_sum fun j hj => level_tail E dim large left right (by have v := mem_range.mp hj;omega)
    _ = _ := by simp [R];ring

end Green51PolynomialPopularFlats

#print axioms Green51PolynomialPopularFlats.profile_value
#print axioms Green51PolynomialPopularFlats.profile_error
#print axioms Green51PolynomialPopularFlats.all_failures
#print axioms Green51PolynomialPopularFlats.threshold_cover
#print axioms Green51PolynomialPopularFlats.uniform_tail
