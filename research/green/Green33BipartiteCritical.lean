import Green33BipartiteHalves

/-! A fixed internal representation cap suffices at Green's critical size.
The ordinary sumset may miss a vanishing fraction of the cyclic group. -/
namespace Green33BipartiteEnergy
open Filter Finset Green33Multiplicity
open scoped Pointwise Topology

variable {N : ℕ → ℕ+}

theorem critical_excess (A : ∀ i,Finset (ZMod (N i))) (grow : Tendsto (fun i => (N i:ℕ)) atTop atTop)
    (size : Tendsto (fun i => ((A i).card:ℝ)/Real.sqrt (N i)) atTop (𝓝 (Real.sqrt 2)))
    (holes : Tendsto (fun i => ((univ\(A i+A i)).card:ℝ)/(N i:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun i => (twiceExcess (A i):ℝ)/(N i:ℝ)) atTop (𝓝 0) := by
  obtain ⟨low,square⟩ := Green33TailEnergy.card_limits N (fun i => (A i).card) grow size
  have limit := (((square.add low).sub_const 2).add (holes.const_mul 2))
  norm_num at limit
  apply limit.congr
  intro i
  let q := (N i:ℝ)
  have qp : 0<q := by dsimp only [q];exact_mod_cast (N i).pos
  have waste : (twiceExcess (A i):ℝ)+2*((A i+A i).card:ℝ)=((A i).card:ℝ)^2+(A i).card := by
    exact_mod_cast excess_balance (A i)
  have group : ((univ\(A i+A i)).card:ℝ)+((A i+A i).card:ℝ)=q := by
    dsimp only [q]
    exact_mod_cast ((card_sdiff_add_card_eq_card (subset_univ (A i+A i))).trans (card_univ.trans (ZMod.card _)))
  change _/q+_/q-2+2*(_/q)=_/q
  field_simp [qp.ne']
  linarith only [waste,group]

/-- A varying cap is allowed whenever its product with the normalized excess vanishes. -/
theorem critical_capped (I J : ∀ i,Finset (ZMod (N i))) (dis : ∀ i,Disjoint (I i) (J i))
    (grow : Tendsto (fun i => (N i:ℕ)) atTop atTop)
    (size : Tendsto (fun i => ((I i∪J i).card:ℝ)/Real.sqrt (N i)) atTop (𝓝 (Real.sqrt 2)))
    (holes : Tendsto (fun i => ((univ\((I i∪J i)+(I i∪J i))).card:ℝ)/(N i:ℝ)) atTop (𝓝 0))
    (M : ℕ→ℕ) (ci : ∀ i t,reps (I i) t≤M i) (cj : ∀ i t,reps (J i) t≤M i)
    (cost : Tendsto (fun i => (M i:ℝ)*((twiceExcess (I i∪J i):ℝ)/(N i:ℝ))) atTop (𝓝 0)) :
    CriticalProfile I J := by
  apply critical_weighted I J dis grow size holes
  apply squeeze_zero (fun _ => by positivity) _ cost
  intro i
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have tc := tail_charge (I i∪J i)
  have eb := excess_balance (I i∪J i)
  exact_mod_cast (charge_le (I i) (J i) (M i) (ci i) (cj i)).trans
    (Nat.mul_le_mul_left (M i) (show tail (I i∪J i)≤twiceExcess (I i∪J i) by omega))

/-- Every near-full, critical-size sequence split into two uniformly bounded
pieces has the critical difference profile and two classes of density one half. -/
theorem fixed_cap_profile (I J : ∀ i,Finset (ZMod (N i))) (dis : ∀ i,Disjoint (I i) (J i))
    (grow : Tendsto (fun i => (N i:ℕ)) atTop atTop)
    (size : Tendsto (fun i => ((I i∪J i).card:ℝ)/Real.sqrt (N i)) atTop (𝓝 (Real.sqrt 2)))
    (holes : Tendsto (fun i => ((univ\((I i∪J i)+(I i∪J i))).card:ℝ)/(N i:ℝ)) atTop (𝓝 0))
    (M : ℕ) (ci : ∀ i t,reps (I i) t≤M) (cj : ∀ i t,reps (J i) t≤M) :
    CriticalProfile I J ∧
    Tendsto (fun i => (shared (I i) (J i):ℝ)/(N i:ℝ)) atTop (𝓝 (1/2)) ∧
    Tendsto (fun i => (crossing (I i) (J i):ℝ)/(N i:ℝ)) atTop (𝓝 (1/2)) := by
  have waste := critical_excess (fun i => I i∪J i) grow size holes
  have p := critical_capped I J dis grow size holes (fun _ => M) ci cj (by simpa using waste.const_mul (M:ℝ))
  exact ⟨p,half_densities I J dis grow p⟩

#print axioms critical_excess
#print axioms critical_capped
#print axioms fixed_cap_profile
end Green33BipartiteEnergy
