import ThetaParityPrefixEnergy

/-! A weighted count of negative-prefix endpoints with large numerators has a deterministic upper bound. -/
namespace Arxiv.«2501.03234».ThetaNegativePrefixTail
open Finset Real ThetaPrefixSquareBudget ThetaNegativePrefixCount ThetaShortReciprocalBlocks ThetaCotangentTriangle
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem column_cost {J N k : ℕ} {T : ℝ} (hT : 0<T) :
    T^3/64*(column p J N k T:ℝ) ≤ (N-J:ℕ)*energy (fun i => sgn p (J+i) k) (N-J) := by
  let a := max J (k+1)
  let g := fun i => sgn p (J+i) k
  let D := column p J N k T
  have he : 0≤energy g (N-J) := sum_nonneg (fun _ _ => sq_nonneg _)
  change T^3/64*(D:ℝ)≤((N-J:ℕ):ℝ)*energy g (N-J)
  by_cases hz : D=0
  · rw [hz,Nat.cast_zero,mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) he
  have h₀ : 0<D := Nat.pos_of_ne_zero hz
  change 0 < ((range (N-a)).filter (fun l => (∑ z∈range (l+1),sgn p (a+z) k)< -T)).card at h₀
  obtain ⟨l,hl⟩ := card_pos.mp h₀
  obtain ⟨hl,hbad⟩ := mem_filter.mp hl
  have hl' := mem_range.mp hl
  have hJa : J≤a := le_max_left ..
  have hid : partialSum g ((a-J)+(l+1))-partialSum g (a-J) =
      ∑ z∈range (l+1),sgn p (a+z) k := by
    rw [partialSum,sum_range_add,partialSum,add_sub_cancel_left]
    apply sum_congr rfl
    intro z _
    change sgn p (J+(a-J+z)) k=_
    rw [show J+(a-J+z)=a+z by omega]
  have hg (z : ℕ) : |g z|≤1 := by dsimp [g,sgn,quotientSign];split <;> norm_num
  have hcost := difference g (a:=a-J) (b:=(a-J)+(l+1)) (n:=N-J) (by omega) (by omega) hg hT (hid.trans_lt hbad)
  have hsize : D≤N-J := by
    change ((range (N-a)).filter _).card≤_
    have hb := card_le_card (filter_subset (fun l => (∑ z∈range (l+1),sgn p (a+z) k)< -T) (range (N-a)))
    rw [card_range] at hb
    exact hb.trans (Nat.sub_le_sub_left hJa N)
  rw [mul_comm ((N-J:ℕ):ℝ)]
  exact mul_le_mul hcost.le (Nat.cast_le.mpr hsize) (Nat.cast_nonneg _) he

def tail (p J N K : ℕ) [Fact p.Prime] (T : ℝ) :=
  ∑ k∈Ico K N,(column p J N k T:ℝ)/((k:ℝ)+1)

theorem bound (hp : p%2=1) {J N K : ℕ} (hN : N≤p/2) (hJ : J≤N) {T : ℝ} (hT : 0<T) :
    (K+1:ℝ)*T^3*tail p J N K T ≤ 256*(p:ℝ)*((N-J:ℕ):ℝ)*(N:ℝ)^2*(harmonic (p/2):ℝ)^2 := by
  let E := fun k => energy (fun j => sgn p (J+j) k) (N-J)
  let D := fun k => (column p J N k T:ℝ)
  have hk (k : ℕ) (hk : k∈Ico K N) :
      ((K:ℝ)+1)*T^3*(D k/((k:ℝ)+1))≤64*((N-J:ℕ):ℝ)*E k := by
    have ha : (K:ℝ)+1≤(k:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ (mem_Ico.mp hk).1
    have hm := mul_le_mul_of_nonneg_right ha (show 0≤D k by exact Nat.cast_nonneg _)
    have h : ((K:ℝ)+1)*(D k/((k:ℝ)+1))≤D k := by
      rw [←mul_div_assoc,div_le_iff₀ (by positivity)];linarith only [hm]
    have hh := column_cost (p:=p) (J:=J) (N:=N) (k:=k) hT
    change T^3/64*D k≤((N-J:ℕ):ℝ)*E k at hh
    nlinarith only [hh,mul_le_mul_of_nonneg_left h (pow_nonneg hT.le 3)]
  have hs := sum_le_sum hk
  rw [←mul_sum,←mul_sum] at hs
  have hsub : Ico K N⊆range N := fun k hk => mem_range.mpr (mem_Ico.mp hk).2
  have hE := (sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => show 0≤E k from sum_nonneg (fun _ _ => sq_nonneg _))).trans
    (ThetaParityPrefixEnergy.all_prefixes hp hN hJ)
  change ((K:ℝ)+1)*T^3*tail p J N K T ≤ 64*((N-J:ℕ):ℝ)*∑ k∈Ico K N,E k at hs
  nlinarith only [hs,mul_le_mul_of_nonneg_left hE (by positivity : 0≤64*((N-J:ℕ):ℝ))]

#print axioms column_cost
#print axioms bound
end
end Arxiv.«2501.03234».ThetaNegativePrefixTail
