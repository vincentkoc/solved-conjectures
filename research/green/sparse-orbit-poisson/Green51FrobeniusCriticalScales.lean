import Green51FrobeniusOrbitPairBudget
import Green51SparsePuncturedTraceLaw

/-! # Automatic parameter bounds for the sparse Frobenius window -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51PowerOrbitOptima Green51RandomCubicWindow
open scoped Classical Topology

namespace Green51SparseOrbitCounts

theorem sufficient_room (s : ℕ) {m : ℕ} (size : max (4*s) 144  ≤  m) :
    2*s+6*Nat.sqrt m  ≤  m := by
  have m₁ := (le_max_left (4*s) 144).trans size
  have m₂ := (le_max_right (4*s) 144).trans size
  have sq := Nat.sqrt_le m
  by_cases small : Nat.sqrt m < 12
  · omega
  · have le : 12*Nat.sqrt m  ≤  Nat.sqrt m*Nat.sqrt m :=
      Nat.mul_le_mul_right (Nat.sqrt m) (by omega)
    nlinarith only [le,sq,m₁]

theorem rate_limit : Tendsto rate atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => 1/(2:ℝ)^n) atTop (𝓝 0)
  simpa only [div_pow,one_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num))

theorem cutoff_bound {m n L : ℕ} {M : ℝ} (pool : M ≤ ((2:ℝ)^m)^2) (lower : rate L < M*rate n) :
    n ≤ 2*m+L := by
  by_contra! high
  have mono : (2:ℝ)^(2*m+L) ≤ (2:ℝ)^n := pow_le_pow_right₀ (by norm_num) high.le
  have cap : M*rate n ≤ ((2:ℝ)^m)^2*(1/(2:ℝ)^(2*m+L)) :=
    mul_le_mul pool (one_div_le_one_div_of_le (by positivity) mono) (by unfold rate;positivity) (by positivity)
  have eq : ((2:ℝ)^m)^2*(1/(2:ℝ)^(2*m+L))=rate L := by
    rw [pow_add,show (2:ℝ)^(2*m)=((2:ℝ)^m)^2 by rw [←pow_mul,Nat.mul_comm]]
    unfold rate
    field_simp
  linarith

variable {K : ℕ → Type*} [∀ i,Field (K i)] [∀ i,Fintype (K i)]
    [∀ i,CharP (K i) 2] [∀ i,Algebra F (K i)]

theorem sparse_index_limit (m e : ℕ → ℕ) (go : Tendsto m atTop atTop)
    (hm : ∀ i,2 ≤ m i) (dim : ∀ i,Fintype.card (K i)=2^m i) :
    Tendsto (fun i => Real.sqrt (Fintype.card (K i))/
      ((orbit (K i) (2^(e i+m i)-3)).card:ℝ)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun _ => lt_of_lt_of_le ha (by positivity))
  · intro a ha
    have vanish : Tendsto (fun s => 2*rate s) atTop (𝓝 0) := by
      simpa only [mul_zero] using rate_limit.const_mul 2
    obtain ⟨s,hs⟩ := (vanish.eventually_lt_const ha).exists
    filter_upwards [go.eventually_ge_atTop (max (4*s) 144)] with i hi
    apply lt_of_le_of_lt (square_root_fraction (K:=K i) (e:=e i) (hm i) (dim i) (sufficient_room s hi))
    simpa only [rate,mul_one_div] using hs

theorem automatic_scales (j m n : ℕ → ℕ) (go : Tendsto m atTop atTop)
    (dim : ∀ i,Fintype.card (K i)=2^m i) {lam : ℝ} (positive : 0 < lam)
    (scale : Tendsto (fun i => ((cells (K i) (j i)).card:ℝ)*rate (n i)) atTop (𝓝 lam)) :
    Tendsto (fun i => rate (n i)) atTop (𝓝 0) ∧
      Tendsto (fun i => (n i:ℝ)/Fintype.card (K i)) atTop (𝓝 0) := by
  let M := fun i => ((cells (K i) (j i)).card:ℝ)
  have q (i : ℕ) : (Fintype.card (K i):ℝ)=(2:ℝ)^m i := by exact_mod_cast dim i
  have card (i : ℕ) : M i=((orbit (K i) (j i)).card:ℝ)*(Fintype.card (K i):ℝ) := by simp [M,cells]
  have lower (i : ℕ) : (2:ℝ)^m i ≤ M i := by
    have p : (1:ℝ) ≤ (orbit (K i) (j i)).card := by exact_mod_cast card_pos.mpr (orbit_nonempty (j i))
    rw [←q,card]
    exact le_mul_of_one_le_left (by positivity) p
  have upper (i : ℕ) : M i ≤ ((2:ℝ)^m i)^2 := by
    have p : ((orbit (K i) (j i)).card:ℝ) ≤ Fintype.card (K i) := by exact_mod_cast card_le_univ _
    rw [←q,card,sq]
    exact mul_le_mul_of_nonneg_right p (by positivity)
  have Mgrow : Tendsto M atTop atTop := tendsto_atTop_mono lower ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ)<2)).comp go)
  constructor
  · have lim := scale.div_atTop Mgrow
    convert lim using 1
    funext i
    change rate _=M i*rate _/M i
    have p : 0 < M i := lt_of_lt_of_le (by positivity) (lower i)
    field_simp
  · obtain ⟨L,hL⟩ := (rate_limit.eventually_lt_const positive).exists
    have cutoff : ∀ᶠ i in atTop,n i ≤ 2*m i+L := (scale.eventually_const_lt hL).mono
      (fun i hi => cutoff_bound (upper i) hi)
    have first : Tendsto (fun i => (m i:ℝ)*rate (m i)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,pow_one,rate,div_pow,one_pow] using
        (tendsto_pow_const_mul_const_pow_of_lt_one 1 (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).comp go
    have last := (rate_limit.comp go).const_mul (L:ℝ)
    have total : Tendsto (fun i => (2*(m i:ℝ)+L)/(Fintype.card (K i):ℝ)) atTop (𝓝 0) := by
      convert (first.const_mul 2).add last using 1
      · funext i
        dsimp only [Function.comp_def,rate]
        rw [q]
        ring
      · ring
    apply squeeze_zero' (Eventually.of_forall (fun i => by positivity)) _ total
    filter_upwards [cutoff] with i hi
    exact div_le_div_of_nonneg_right (by exact_mod_cast hi) (by positivity)

end Green51SparseOrbitCounts

#print axioms Green51SparseOrbitCounts.sufficient_room
#print axioms Green51SparseOrbitCounts.rate_limit
#print axioms Green51SparseOrbitCounts.cutoff_bound
#print axioms Green51SparseOrbitCounts.sparse_index_limit
#print axioms Green51SparseOrbitCounts.automatic_scales
