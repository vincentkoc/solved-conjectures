import Green51ProjectionKernelStep

/-! # Full linear images of a finite binary family

The greedy kernel and logarithmic size condition follow the proof of Theorem 6
of Alon–Dietzfelbinger–Miltersen–Petrank–Tardos, *Linear Hash Functions*.
-/

open Finset Module
open scoped Classical Pointwise
namespace Green51QuotientCover
local notation "F" => ZMod 2
variable {n : ℕ}

noncomputable def missing (D : Finset (Cube n)) (W : Submodule F (Cube n)) : ℝ :=
  ((holes D W).card:ℝ) / 2^n

theorem greedy (D : Finset (Cube n)) (r : ℕ) (fits : r ≤ n) :
    ∃ W : Submodule F (Cube n), finrank F W = r ∧
      missing D W ≤ (1-(D.card:ℝ)/2^n)^(2^r) := by
  induction r with
  | zero =>
    have eq : holes D ⊥ = Dᶜ := by
      ext y; simp [mem_holes, sub_eq_zero]
    have size : Fintype.card (Cube n) = 2^n := by simp [Cube, Fintype.card_pi]
    refine ⟨⊥,finrank_bot F _,?_⟩
    rw [missing,eq,card_compl,Nat.cast_sub D.card_le_univ,size]
    push_cast
    simp [sub_div]
  | succ r ih =>
    obtain ⟨W,rank,bound⟩ := ih (by omega)
    obtain ⟨V,_,next,upper⟩ := extend_holes D W (by omega)
    refine ⟨V,by omega,?_⟩
    have square : missing D V ≤ (missing D W)^2 := by
      have h : (2:ℝ)^n*(holes D V).card ≤ (holes D W).card^2 := by exact_mod_cast upper
      unfold missing
      rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (2:ℝ)^n by positivity)]
    apply square.trans
    rw [pow_succ (2:ℕ),pow_mul]
    exact pow_le_pow_left₀ (by unfold missing; positivity) bound 2

theorem hole_coset {D : Finset (Cube n)} {W : Submodule F (Cube n)} {y : Cube n}
    (hole : y ∈ holes D W) : 2^(finrank F W) ≤ (holes D W).card := by
  classical
  let shift : W ↪ Cube n := ⟨fun w => y + w.val, fun _ _ eq => Subtype.ext (add_left_cancel eq)⟩
  have sub : univ.map shift ⊆ holes D W := by
    intro v hv
    obtain ⟨w,_,rfl⟩ := mem_map.mp hv
    apply mem_holes.mpr
    intro z hz bad
    apply mem_holes.mp hole z hz
    have inside := W.sub_mem bad w.property
    change y+w.val-z-w.val ∈ W at inside
    rwa [show y+w.val-z-w.val=y-z by abel] at inside
  have count := card_le_card sub
  rwa [card_map,card_univ,Module.card_eq_pow_finrank (K:=F),ZMod.card] at count

/-- A linear map onto the prescribed number of bits hits every output on the given set. -/
theorem full_quotient {d : ℕ} (D : Finset (Cube n)) (fits : d ≤ n)
    (enough : (2:ℝ)^d*(1-(D.card:ℝ)/2^n)^(2^(n-d)) < 1) :
    ∃ P : Cube n →ₗ[F] Cube d, D.image P = univ := by
  obtain ⟨W,rank,upper⟩ := greedy D (n-d) (by omega)
  have full (y : Cube n) : ∃ z ∈ D, y-z ∈ W := by
    by_contra! fail
    have cnt := hole_coset (mem_holes.mpr fail)
    rw [rank] at cnt
    have cnt' : (2:ℝ)^(n-d) ≤ (holes D W).card := by exact_mod_cast cnt
    have mul := mul_le_mul_of_nonneg_left upper (show 0 ≤ (2:ℝ)^d by positivity)
    have less : (2:ℝ)^d*((holes D W).card/2^n) < 1 := mul.trans_lt enough
    rw [←mul_div_assoc,div_lt_iff₀ (by positivity),one_mul,
      show (2:ℝ)^n = 2^d*2^(n-d) by rw [←pow_add]; congr 1;omega] at less
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left cnt' (by positivity))) less
  let E : (Cube n ⧸ W) ≃ₗ[F] Cube d := LinearEquiv.ofFinrankEq _ _ (by
    have h : finrank F (Cube n ⧸ W) + finrank F W = n := by
      simpa [Cube] using W.finrank_quotient_add_finrank
    have d' : finrank F (Cube d) = d := by simp [Cube]
    omega)
  let P := E.toLinearMap.comp W.mkQ
  refine ⟨P,eq_univ_of_forall fun t => ?_⟩
  obtain ⟨y,hy⟩ := W.mkQ_surjective (E.symm t)
  obtain ⟨z,hz,hit⟩ := full y
  have eq : W.mkQ y = W.mkQ z := sub_eq_zero.mp (by
    rw [←map_sub]
    exact (Submodule.Quotient.mk_eq_zero W).mpr hit)
  refine mem_image.mpr ⟨z,hz,?_⟩
  change E (W.mkQ z) = t
  rw [←eq,hy,E.apply_symm_apply]

/-- The logarithmic size condition suffices for a surjective image on the family. -/
theorem quotient_of_size {d : ℕ} (D : Finset (Cube n)) (fits : d ≤ n)
    (enough : (d:ℝ)*Real.log 2*2^d < D.card) :
    ∃ P : Cube n →ₗ[F] Cube d, D.image P = univ := by
  apply full_quotient D fits
  have card : (D.card:ℝ) ≤ 2^n := by
    exact_mod_cast (show D.card ≤ 2^n by simpa [Cube,Fintype.card_pi] using D.card_le_univ)
  have nn : 0 ≤ 1-(D.card:ℝ)/2^n := sub_nonneg.mpr ((div_le_one (by positivity)).mpr card)
  have expbound : 1-(D.card:ℝ)/2^n ≤ Real.exp (-(D.card:ℝ)/2^n) := by
    have h := Real.add_one_le_exp (-(D.card:ℝ)/2^n)
    simpa only [sub_eq_add_neg,neg_div,add_comm] using h
  have split : (2:ℝ)^n = 2^d*2^(n-d) := by rw [←pow_add]; congr 1;omega
  have product : (↑(2^(n-d):ℕ):ℝ)*(-(D.card:ℝ)/2^n) = -(D.card:ℝ)/2^d := by
    push_cast
    rw [split]
    field_simp
  have base : Real.exp ((d:ℝ)*Real.log 2) = 2^d := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ (2:ℝ)^d*(Real.exp (-(D.card:ℝ)/2^n))^(2^(n-d)) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn expbound _) (by positivity)
    _ = Real.exp ((d:ℝ)*Real.log 2-(D.card:ℝ)/2^d) := by
      rw [←Real.exp_nat_mul,product,←base,←Real.exp_add]
      congr 1
      ring
    _ < 1 := by
      rw [Real.exp_lt_one_iff]
      exact sub_neg.mpr ((lt_div_iff₀ (by positivity)).mpr enough)


theorem quotient_of_count {d : ℕ} (D : Finset (Cube n)) (fits : d ≤ n) (non : D.Nonempty)
    (enough : d*2^d ≤ D.card) : ∃ P : Cube n →ₗ[F] Cube d, D.image P = univ := by
  apply quotient_of_size D fits
  rcases Nat.eq_zero_or_pos d with rfl|pos
  · simpa using (show (0:ℝ) < D.card by exact_mod_cast card_pos.mpr non)
  · have lt : (d:ℝ)*Real.log 2 < d*1 := by
      apply mul_lt_mul_of_pos_left _ (by exact_mod_cast pos)
      linarith [Real.log_two_lt_d9]
    have h := mul_lt_mul_of_pos_right lt (show (0:ℝ)<2^d by positivity)
    simp only [mul_one] at h
    exact h.trans_le (by exact_mod_cast enough)

end Green51QuotientCover

#print axioms Green51QuotientCover.missing
#print axioms Green51QuotientCover.greedy
#print axioms Green51QuotientCover.hole_coset
#print axioms Green51QuotientCover.full_quotient
#print axioms Green51QuotientCover.quotient_of_size
#print axioms Green51QuotientCover.quotient_of_count
