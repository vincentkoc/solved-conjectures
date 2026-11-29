import HosoyaRoughPairedDyadicGaps

/-! Uniform gaps for arbitrary cutoffs on the neighboring Hosoya diagonals. -/
namespace Arxiv.«2211.10788».NeighborRoughGaps
open Finset Real

def jointlyRough (y : ℝ) (n : ℕ) : Prop :=
  24∣n ∧ y<((lucasFibonacciSum n).minFac:ℝ) ∧
    y<((lowerNeighborAtAddTwo (n-2)).minFac:ℝ) ∧ y<((11*(Nat.fib n)^2-1).minFac:ℝ)

noncomputable def gapConstant : ℝ := 50000*(1000000000*(2:ℝ)^8192)^2

private theorem bracket {y : ℕ} (hy : valueLimit 2≤y) :
    ∃ h, 2≤h ∧ valueLimit h≤y ∧ y<valueLimit (h+1) := by
  have unbounded : ∃ i : ℕ,y<valueLimit (i+2) := by
    refine ⟨y,?_⟩
    have hpow : 0<(radius (y+2))^2 := by rw [radius_power];positivity
    exact lt_of_lt_of_le (by omega : y<y+2) (Nat.le_mul_of_pos_right _ hpow)
  let i := Nat.find unbounded
  have upper : y<valueLimit (i+2) := Nat.find_spec unbounded
  have nz : i≠0 := by
    intro e
    exact (not_lt_of_ge hy) (by simpa only [e,Nat.zero_add] using upper)
  obtain ⟨k,ek⟩ := Nat.exists_eq_succ_of_ne_zero nz
  have smaller : k<Nat.find unbounded := by change k < i;omega
  have prev := Nat.find_min unbounded smaller
  refine ⟨k+2,by omega,by omega,?_⟩
  simpa only [ek,Nat.succ_eq_add_one,show k+1+2=k+2+1 by omega] using upper

private theorem interpolate_cost {y h : ℕ} (hh : 2≤h)
    (lo : valueLimit h≤y) (hi : y<valueLimit (h+1)) :
    (log (gapLength (h+1):ℝ))^2*log (y:ℝ) ≤ gapConstant*y := by
  let R := radius h
  let S := radius (h+1)
  let B := (2:ℝ)^8192
  have rp : 0<R := by dsimp [R];rw [radius_power];positivity
  have hp : 0<h := by omega
  have ypos : 0<y := lt_of_lt_of_le (Nat.mul_pos hp (pow_pos rp 2)) lo
  have hS : h+1≤S := by
    dsimp [S];rw [radius_power]
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have lcap : y≤S^3 := hi.le.trans (by
    change (h+1)*S^2≤S^3
    calc
      _ ≤ S*S^2 := Nat.mul_le_mul_right _ hS
      _ = _ := by ring)
  have logCap := log_le_log (by exact_mod_cast ypos : 0<(y:ℝ)) (Nat.cast_le.mpr lcap)
  rw [Nat.cast_pow,log_pow] at logCap
  have logS : log (S:ℝ) = (8192*((h:ℝ)+1))*log 2 := by
    simp only [S,radius_power,Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [logS] at logCap
  have hreal : (2:ℝ)≤h := by exact_mod_cast hh
  have logy : log (y:ℝ)≤50000*(h:ℝ) := by
    have b := mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith only [log_two_lt_d9])
      (show 0≤(h:ℝ)+1 by positivity)
    norm_num only [Nat.cast_ofNat] at logCap
    nlinarith only [logCap,b,hreal]
  have srel : (S:ℝ)=B*R := by
    dsimp [S,R,B];rw [radius_power,radius_power,Nat.mul_add,Nat.mul_one,pow_add]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_comm _ _
  have gp := gap_length_pos (h+1)
  have gn : 0≤log (gapLength (h+1):ℝ) := log_nonneg (by exact_mod_cast gp)
  have gcap := gap_length_log (by omega : 2≤h+1)
  change _ ≤ 1000000000*(S:ℝ) at gcap
  rw [srel] at gcap
  have yn := log_nonneg (by exact_mod_cast ypos : (1:ℝ)≤y)
  have sq := pow_le_pow_left₀ gn gcap 2
  have estimate := mul_le_mul sq logy yn (sq_nonneg _)
  have yl : (h:ℝ)*(R:ℝ)^2≤y := by exact_mod_cast lo
  have const : 0≤50000*(1000000000*B)^2 := by positivity
  change _ ≤ (50000*(1000000000*B)^2)*(y:ℝ)
  have rearrange (b r u : ℝ) : (1000000000*(b*r))^2*(50000*u) =
      (50000*(1000000000*b)^2)*(u*r^2) := by ring
  exact estimate.trans ((rearrange B R h).le.trans (mul_le_mul_of_nonneg_left yl const))

/-- The cutoff and gap length satisfy a single bound independent of the translate. -/
theorem paired_rough_gap {y : ℕ} (hy : valueLimit 2≤y) :
    ∃ G : ℕ, 0<G ∧ (log (G:ℝ))^2*log (y:ℝ)≤gapConstant*y ∧
      ∀ a : ℕ, ∃ n∈Ioc a (a+G),jointlyRough y n := by
  obtain ⟨h,hh,lo,hi⟩ := bracket hy
  refine ⟨gapLength (h+1),gap_length_pos _,interpolate_cost hh lo hi,?_⟩
  intro a
  obtain ⟨m,lower,upper,div,ur,lr,pr⟩ := paired_dyadic_gap (by omega : 2≤h+1) a
  refine ⟨m+2,mem_Ioc.mpr ⟨lower,upper⟩,div,?_,?_,?_⟩
  · exact_mod_cast hi.trans_le ur
  · rw [Nat.add_sub_cancel]
    exact_mod_cast hi.trans_le lr
  · exact_mod_cast hi.trans_le pr

#print axioms paired_rough_gap
end Arxiv.«2211.10788».NeighborRoughGaps
