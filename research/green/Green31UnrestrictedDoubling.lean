import Green31XorBiasProfile

/-! # Exponential XOR doubling is necessary above the square-root rate -/

open scoped Pointwise
open Green31XorOrientations Green31XorBiasProfile Green31FibreJensen

namespace Green31UnrestrictedDoubling

variable {n : ℕ}

theorem xor_zero_iff (a b : 𝔽₂ n) : a+b=0 ↔ a=b := by
  have bits : ∀ x y : ZMod 2, x+y=0 ↔ x=y := by decide
  constructor
  · intro h
    exact funext (fun i => (bits _ _).1 (congrFun h i))
  · rintro rfl
    exact funext (fun i => (bits _ _).2 rfl)

theorem zero_notMem_xors (S : Finset (𝔽₂ n)) : 0 ∉ xors S := by
  rintro h
  obtain ⟨⟨a,b⟩,hab,he⟩ := Finset.mem_image.1 h
  exact (Finset.mem_offDiag.1 hab).2.2 ((xor_zero_iff a b).1 he)

theorem sumset_eq {S : Finset (𝔽₂ n)} (h : S.Nonempty) : S+S = insert 0 (xors S) := by
  ext u
  constructor
  · rintro hu
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.1 hu
    by_cases he : a=b
    · exact Finset.mem_insert.2 (Or.inl ((xor_zero_iff _ _).2 he))
    · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(a,b),Finset.mem_offDiag.2 ⟨ha,hb,he⟩,rfl⟩)
  · intro hu
    rcases Finset.mem_insert.1 hu with rfl | hu
    · obtain ⟨a,ha⟩ := h
      exact Finset.mem_add.2 ⟨a,ha,a,ha,(xor_zero_iff _ _).2 rfl⟩
    · obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨ha,hb,_⟩ := Finset.mem_offDiag.1 hab
      exact Finset.mem_add.2 ⟨a,ha,b,hb,rfl⟩

theorem distance_le (S : Finset (𝔽₂ n)) : 2*totalDistance S ≤ n*S.card^2 := by
  unfold totalDistance
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _i : Fin n, S.card^2 := by
      apply Finset.sum_le_sum
      intro i _
      have hi : ones S i ≤ S.card := Finset.card_filter_le ..
      have hh : (S.card:ℤ) - ones S i = (↑(S.card - ones S i) : ℤ) := (Int.ofNat_sub hi).symm
      exact_mod_cast (show 2*(2*(ones S i:ℤ)*(S.card - ones S i : ℕ)) ≤ (S.card:ℤ)^2 by
        rw [← hh]
        nlinarith [sq_nonneg ((S.card:ℤ)-2*ones S i)])
    _ = _ := by simp

theorem doubling_bound {S : Finset (𝔽₂ n)} (hS : Green31.IsBinarySidon (S : Set (𝔽₂ n))) :
    (S.card:ℝ)^2 ≤ 2*Real.exp ((n:ℝ)/2*Real.log 2) * (S+S).card := by
  by_cases he : S.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.1 he]
  have hs : 0 < S.card := Finset.card_pos.2 he
  let c (u : 𝔽₂ n) := if u=0 then S.card else (fibre S u).card
  let w (u : 𝔽₂ n) := if u=0 then S.card else (support u).card
  have hz := zero_notMem_xors S
  have mpos : 0 < S.card^2 := pow_pos hs _
  have hcu (u : 𝔽₂ n) (hu : u ∈ xors S) : c u = (fibre S u).card := by
    have hn : u ≠ 0 := fun h => hz (h ▸ hu)
    simp [c,hn]
  have mc : ∑ u ∈ insert 0 (xors S), c u = S.card^2 := by
    rw [Finset.sum_insert hz,Finset.sum_congr rfl hcu,
      fibre_mass]
    simp only [c,if_pos rfl]
    rw [Nat.add_comm,← Nat.mul_succ,sq]
    congr 1
    omega
  have dc : ∑ u ∈ insert 0 (xors S), c u*w u = S.card^2+totalDistance S := by
    rw [Finset.sum_insert hz,Finset.sum_congr rfl (fun u hu => show c u*w u = (fibre S u).card*(support u).card by
      simp [c,w,show u≠0 from fun h => hz (h ▸ hu)]),fibre_distance]
    simp [c,w,sq]
  have cap (u : 𝔽₂ n) (_ : u ∈ insert 0 (xors S)) : c u ≤ 2^(w u) := by
    by_cases hu : u=0
    · simpa [c,w,hu] using (le_of_lt (Nat.lt_two_pow_self (n:=S.card)))
    · simpa [c,w,hu] using capacity hS u
  have hj := capacity_average _ c w mpos mc dc cap
  rw [← sumset_eq he] at hj
  push_cast at hj
  have hs' : 0 < (S.card:ℝ)^2 := by exact_mod_cast mpos
  have hD : 2*(totalDistance S:ℝ) ≤ n*(S.card:ℝ)^2 := by exact_mod_cast distance_le S
  have hratio : (S.card^2+(totalDistance S:ℝ))/(S.card:ℝ)^2 ≤ 1+(n:ℝ)/2 := by
    apply (div_le_iff₀ hs').2
    nlinarith only [hD]
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl := mul_le_mul_of_nonpos_left hratio (neg_nonpos.mpr hlog)
  rw [← mul_div_assoc] at hl
  have hh := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hl) hs'.le).trans hj
  have harg : -Real.log 2*(1+(n:ℝ)/2) = -(Real.log 2+(n:ℝ)/2*Real.log 2) := by ring
  rw [harg,Real.exp_neg,Real.exp_add,Real.exp_log (by norm_num)] at hh
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hh
  simpa [mul_comm, mul_left_comm, mul_assoc] using hh

#print axioms doubling_bound
end Green31UnrestrictedDoubling
