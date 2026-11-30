import MaxwellOriginalCollinear

/-! # Quantitative brackets for the equilibrium in a charge gap -/

open Set Finset
namespace Arxiv.«2607.27197».CollinearMaxwell

/-- Compare the field on one side of a gap with that of the closest charge and that of
the total charge placed at the closest source. -/
private lemma side_bounds {n : ℕ} (q d : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n)
    (hi : i ∈ S) (hq : ∀ j, 0 ≤ q j) (hpos : 0 < d i) (hmin : ∀ j ∈ S, d i ≤ d j) :
    q i / (d i)^2 ≤ ∑ j ∈ S, q j / (d j)^2 ∧
    (∑ j ∈ S, q j / (d j)^2) ≤ (∑ j ∈ S, q j) / (d i)^2 := by
  constructor
  · exact single_le_sum (fun j _ => div_nonneg (hq j) (sq_nonneg _)) hi
  · rw [sum_div]
    apply sum_le_sum
    intro j hj
    apply div_le_div_of_nonneg_left (hq j) (sq_pos_of_pos hpos)
    exact pow_le_pow_left₀ hpos.le (hmin j hj) 2

/-- For a zero t between adjacent positive charges at a and b, the squared ratio of its
two endpoint distances is bounded by the local charges and the total charge on either side. -/
theorem root_bracket {n : ℕ} (q s : Fin n → ℝ) (hq : ∀ k, 0 < q k) (i j : Fin n)
    {t : ℝ} (ht : t ∈ Ioo (s i) (s j)) (hgap : ∀ k, s k ≤ s i ∨ s j ≤ s k)
    (hz : lineField q s t = 0) :
    q i * (s j - t)^2 ≤ (∑ k ∈ univ.filter (fun k => s j ≤ s k), q k) * (t - s i)^2 ∧
    q j * (t - s i)^2 ≤ (∑ k ∈ univ.filter (fun k => s k ≤ s i), q k) * (s j - t)^2 := by
  let L := univ.filter fun k => s k ≤ s i
  let R := univ.filter fun k => s j ≤ s k
  have hl (k) : k ∈ L ↔ s k ≤ s i := by simp [L]
  have hr (k) : k ∈ R ↔ s j ≤ s k := by simp [R]
  have hij := ht.1.trans ht.2
  have hu : L ∪ R = Finset.univ := by ext k; simp [L,R,hgap k]
  have hd : Disjoint L R := disjoint_left.mpr fun k hkL hkR =>
    (not_le_of_gt hij) ((hr k).mp hkR |>.trans ((hl k).mp hkL))
  have he : (∑ k ∈ L, q k / (t - s k)^2) = ∑ k ∈ R, q k / (s k - t)^2 := by
    unfold lineField at hz
    rw [← hu, sum_union hd] at hz
    have hL : (∑ k ∈ L, q k * (t - s k) / |t - s k|^3) = ∑ k ∈ L, q k / (t - s k)^2 :=
      sum_congr rfl fun k hk => field_term_right (((hl k).mp hk).trans_lt ht.1)
    have hR : (∑ k ∈ R, q k * (t - s k) / |t - s k|^3) = -(∑ k ∈ R, q k / (s k - t)^2) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun k hk => field_term_left (ht.2.trans_le ((hr k).mp hk))
    rw [hL,hR] at hz
    linarith
  have left := side_bounds q (fun k => t-s k) L i ((hl i).mpr le_rfl) (fun k => (hq k).le)
    (sub_pos.mpr ht.1) (fun k hk => sub_le_sub_left ((hl k).mp hk) t)
  have right := side_bounds q (fun k => s k-t) R j ((hr j).mpr le_rfl) (fun k => (hq k).le)
    (sub_pos.mpr ht.2) (fun k hk => sub_le_sub_right ((hr k).mp hk) t)
  exact ⟨(div_le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr ht.1)) (sq_pos_of_pos (sub_pos.mpr ht.2))).mp
      (left.1.trans (he.trans_le right.2)),
    (div_le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr ht.2)) (sq_pos_of_pos (sub_pos.mpr ht.1))).mp
      (right.1.trans (he.symm.trans_le left.2))⟩

/-- Literal type comparison against the unrestricted problem on the frozen host. -/
theorem original_type : (type_of% Arxiv.«2607.27197».maxwell_conjecture.variants.polynomial_bound) ↔
    ∃ C d : ℕ, ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → Space),
      Function.Injective a → (∀ j, q j ≠ 0) →
      (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
      (equilibria q a).encard ≤ (C * n^d : ℕ) := Iff.rfl

#print axioms Arxiv.«2607.27197».CollinearMaxwell.root_bracket
#print axioms Arxiv.«2607.27197».CollinearMaxwell.original_type
end Arxiv.«2607.27197».CollinearMaxwell
