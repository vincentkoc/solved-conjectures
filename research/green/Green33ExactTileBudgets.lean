import Green33ExactTileDirections

/-! Simultaneous bounds for overlapping rectangles in many unit directions. -/
namespace Green33ExactInterval
open Finset Filter Green33TranslateOverlap Green33TailEnergy
open scoped Pointwise Topology
variable {N : ℕ} [NeZero N]

/-- All outputs explained by an exact progression using one of the supplied
unit steps. Both factors, length and origin may vary for every output. -/
noncomputable def progressionOutputs (S : Finset (ZMod N)) (D : Finset (ZMod N)ˣ) :=
  D.biUnion fun d => stepOutputs S (d:ZMod N)

/-- The direction-specific translate counts control the full union. -/
theorem progression_budget (S : Finset (ZMod N)) (D : Finset (ZMod N)ˣ)
    (sparse : 3*(S.card+1)^2≤8*N+4) :
    (progressionOutputs S D).card ≤ 2*S.card*∑ d∈D,(starts S (d:ZMod N)).card := by
  calc
    _ ≤ ∑ d∈D,(stepOutputs S (d:ZMod N)).card := card_biUnion_le
    _ ≤ ∑ d∈D,2*(starts S (d:ZMod N)).card*S.card := sum_le_sum fun d _ => step_output_bound S d sparse
    _ = _ := by rw [mul_sum];apply sum_congr rfl;intro d _;ring

/-- A single nonzero difference is bounded by the largest difference count. -/
theorem start_le_difference (S : Finset (ZMod N)) (d : ZMod N) (nonzero : d≠0) :
    (starts S d).card ≤ maxDifference S := by
  have sub : (starts S d).card≤diffReps S d := by
    apply card_le_card_of_injOn (fun x => (x+d,x))
    · intro x hx
      obtain ⟨xs,xp⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_product.mpr ⟨xp,xs⟩,by simp⟩
    · intro x _ y _ eq
      exact congrArg Prod.snd eq
  exact sub.trans (le_sup (f:=fun t => diffReps S t) (mem_erase.mpr ⟨nonzero,mem_univ _⟩))

theorem progression_max_bound (S : Finset (ZMod N)) (D : Finset (ZMod N)ˣ)
    (large : 1<N) (sparse : 3*(S.card+1)^2≤8*N+4) :
    (progressionOutputs S D).card ≤ 2*S.card*(D.card*maxDifference S) := by
  let : Fact (1<N) := ⟨large⟩
  apply (progression_budget S D sparse).trans
  apply Nat.mul_le_mul_left
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum (s:=D) (fun (d : (ZMod N)ˣ) _ => start_le_difference S d.val d.ne_zero)

/-- A finite certificate in terms of unordered sum excess, uniform over all
unit direction sets D. -/
theorem progression_excess_bound (S : Finset (ZMod N)) (D : Finset (ZMod N)ˣ)
    (large : 1<N) (sparse : 3*(S.card+1)^2≤8*N+4) :
    (progressionOutputs S D).card^2 ≤ 4*S.card^2*D.card^2*(4*sumExcess S+S.card) := by
  classical
  let : Fact (1<N) := ⟨large⟩
  let t := D.sup fun d => (starts S (d:ZMod N)).card
  have many : (progressionOutputs S D).card ≤ 2*S.card*(D.card*t) := by
    apply (progression_budget S D sparse).trans
    apply Nat.mul_le_mul_left
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum (s:=D) (fun d hd => le_sup (f:=fun d : (ZMod N)ˣ => (starts S (d:ZMod N)).card) hd)
  have sqt : t^2≤4*sumExcess S+S.card := by
    by_cases ne : D.Nonempty
    · obtain ⟨d,_,eq⟩ := exists_mem_eq_sup D ne (fun d => (starts S (d:ZMod N)).card)
      change t=(starts S (d:ZMod N)).card at eq
      have cost := translate_bound S d.ne_zero
      have bound : t≤S.card := eq ▸ card_filter_le ..
      rw [←eq,Nat.mul_sub_one] at cost
      rw [sq];omega
    · have dt : D=∅ := not_nonempty_iff_eq_empty.mp ne
      simp [t,dt]
  calc
    _ ≤ (2*S.card*(D.card*t))^2 := Nat.pow_le_pow_left many 2
    _ = 4*S.card^2*D.card^2*t^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ sqt

/-- In a linear-excess regime, explaining a fixed positive fraction forces
at least a constant times the square root of the number of labels in directions. -/
theorem directions_required (S : Finset (ZMod N)) (D : Finset (ZMod N)ˣ)
    (large : 1<N) (sparse : 3*(S.card+1)^2≤8*N+4)
    {a b c : ℕ} (size : S.card^2≤a*N) (density : N≤b*(progressionOutputs S D).card)
    (cost : sumExcess S≤c*S.card) : S.card≤4*a^2*b^2*(4*c+1)*D.card^2 := by
  let k := S.card
  let h := (progressionOutputs S D).card
  change k^2≤a*N at size
  change N≤b*h at density
  have initial : k^2≤a*b*h := size.trans (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left a density)
  have cap := progression_excess_bound S D large sparse
  change h^2≤4*k^2*D.card^2*(4*sumExcess S+k) at cap
  have e : 4*sumExcess S+k≤(4*c+1)*k := by change sumExcess S≤c*k at cost; nlinarith
  have bound := cap.trans (Nat.mul_le_mul_left _ e)
  by_cases zero : k=0
  · change k≤_;omega
  · have kp : 0<k^3 := pow_pos (Nat.pos_of_ne_zero zero) _
    apply Nat.le_of_mul_le_mul_right (c:=k^3) _ kp
    change k*k^3≤4*a^2*b^2*(4*c+1)*D.card^2*k^3
    calc
      _ = (k^2)^2 := by ring
      _ ≤ (a*b*h)^2 := Nat.pow_le_pow_left initial 2
      _ = (a*b)^2*h^2 := by ring
      _ ≤ (a*b)^2*(4*k^2*D.card^2*((4*c+1)*k)) := Nat.mul_le_mul_left _ bound
      _ = _ := by ring

/-- Exact output set for a whole menu of unit steps, even when each
certificate uses its own pair of summand subsets. -/
theorem progression_outputs_eq (S : Finset (ZMod N)) (D : Finset (ZMod N)ˣ)
    (large : 2≤N) (sparse : 3*(S.card+1)^2≤8*N+4) :
    progressionOutputs S D = (D.biUnion fun d => stepEndpoints S (d:ZMod N))+S := by
  ext t
  constructor
  · intro ht
    obtain ⟨d,hd,hit⟩ := mem_biUnion.mp ht
    rw [step_outputs_eq S d large sparse] at hit
    obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp hit
    exact mem_add.mpr ⟨a,mem_biUnion.mpr ⟨d,hd,ha⟩,b,hb,eq⟩
  · intro ht
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp ht
    obtain ⟨d,hd,ad⟩ := mem_biUnion.mp ha
    apply mem_biUnion.mpr
    exact ⟨d,hd,endpoint_witnesses S d large (add_mem_add ad hb)⟩

#print axioms progressionOutputs
#print axioms progression_budget
#print axioms start_le_difference
#print axioms progression_max_bound
#print axioms progression_excess_bound
#print axioms directions_required
#print axioms progression_outputs_eq
end Green33ExactInterval
