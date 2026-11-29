import Green33DilatedCubicDeficit

/-! The deficit estimate expressed with an upper budget on the number
of summands, or in terms of a cyclic graph's connection set. -/
namespace Green33DilatedProfile
open Finset Filter Green33ReflectionRigidity
open scoped Pointwise Topology Classical

/-- The budget may exceed the cardinality of the basis. This also
bounds the ordinary Graham–Sloane maximal order for such budgets. -/
theorem budget_cubic_deficit :
    ∃ K:ℕ, ∀ (k:ℕ), K≤k → k%3=1 → ∀ (q:ℕ+) (D:Finset (ZMod q)),
      D.card≤k → D+D=univ → k≤10000*(k^2-2*q.val+6)^3 := by
  obtain ⟨K,h⟩:=ordinary_cubic_deficit
  refine ⟨max K 3,?_⟩
  intro k large phase q D budget full
  by_cases equal:D.card=k
  · simpa [equal] using h q D (by omega) full (by simpa [equal] using phase)
  have small:D.card+1≤k:=by omega
  have ord:2*q.val≤D.card^2+2:=by simpa using order_bound D full
  have floor:k≤k^2-2*q.val+6:=by
    have slack:k+2*q.val≤k^2+6:=by
      have a:D.card≤k-1:=by omega
      have b:=Nat.pow_le_pow_left a 2
      have e:k-1+1=k:=by omega
      nlinarith only [b,ord,e,congrArg (fun x:ℕ=>x^2) e,Nat.zero_le (k-1)]
    omega
  let d:=k^2-2*q.val+6
  have one:1≤d:=by dsimp [d];omega
  have cube:d≤d^3:=by nlinarith only [Nat.mul_le_mul_left (d^2) one,Nat.mul_le_mul_left d one]
  change k≤10000*d^3
  change k≤d at floor
  omega

/-- At degrees divisible by three, this gives an unbounded gap from
the quadratic order bound for diameter-two circulants. The hypotheses
also allow directed connection sets satisfying the same coverage. -/
theorem connection_cubic_deficit :
    ∃ K:ℕ, ∀ (q:ℕ+) (S:Finset (ZMod q)), K≤S.card → S.card%3=0 → 0∉S →
      insert 0 S+insert 0 S=univ →
      S.card+1≤10000*((S.card+1)^2-2*q.val+6)^3 := by
  obtain ⟨K,h⟩:=ordinary_cubic_deficit
  refine ⟨K,?_⟩
  intro q S large phase nz full
  have card:(insert 0 S).card=S.card+1:=card_insert_of_notMem nz
  simpa only [card] using h q (insert 0 S) (by omega) full (by omega)

/-- If the cubic scale vanishes then the two regular classes exhaust the
sequence. Their upper atoms consequently satisfy the shifted density law
without any congruence hypothesis on the sizes. -/
theorem cubic_window {ι:Type} {l:Filter ι} (q:ι→ℕ+) (D:∀ i,Finset (ZMod (q i)))
    (H:ι→ℕ) (grow:Tendsto (fun i=>(q i).val) l atTop) (full:∀ i,D i+D i=univ)
    (bd:∀ i,(D i).card^2≤2*(q i).val+H i)
    (tiny:Tendsto (fun i=>((H i:ℝ)+6)^3/(D i).card) l (𝓝 0)) :
    (∀ᶠ i in l,(D i).card%3≠1) ∧
    ∀ ε:ℝ,0<ε → ∀ᶠ i in l, ∀ v:ZMod (q i),v≠0 →
      let r:=2*(D i).card%3
      |(upperPairs (dilated (D i)) r v:ℝ)/(q i:ℝ)-((2-(r:ℝ))/3)^2|<ε := by
  obtain ⟨K,h⟩:=ordinary_cubic_deficit
  have vol (i:ι):(q i).val≤(D i).card^2:=by
    have c:=card_add_le (s:=D i) (t:=D i)
    simpa only [full,card_univ,ZMod.card,pow_two] using c
  have kg: Tendsto (fun i=>(D i).card) l atTop:=by
    apply tendsto_atTop.mpr;intro b
    filter_upwards [tendsto_atTop.mp grow (b^2)] with i hi
    exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (hi.trans (vol i))
  have phase:∀ᶠ i in l,(D i).card%3≠1:=by
    filter_upwards [tendsto_atTop.mp kg (max K 1),tiny.eventually_lt_const (by norm_num : (0:ℝ)<1/10000)] with i big little
    intro size
    have pos:0<((D i).card:ℝ):=by exact_mod_cast (show 0<(D i).card by omega)
    have above: (D i).card≤10000*(H i+6)^3:=by
      apply (h _ _ (by omega) (full i) size).trans
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      have:=bd i
      omega
    have real:((D i).card:ℝ)≤10000*((H i:ℝ)+6)^3:=by exact_mod_cast above
    linarith only [real,(div_lt_iff₀ pos).mp little]
  refine ⟨phase,?_⟩
  have small:Tendsto (fun i=>(H i:ℝ)/(D i).card) l (𝓝 0):=by
    apply squeeze_zero (fun _=>by positivity) _ tiny
    intro i
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hh:0≤(H i:ℝ):=Nat.cast_nonneg _
    nlinarith only [hh,sq_nonneg (H i:ℝ),mul_nonneg hh (sq_nonneg (H i:ℝ))]
  exact uniform_upper_differences q D H grow full bd small phase

#print axioms cubic_window

#print axioms budget_cubic_deficit
#print axioms connection_cubic_deficit
end Green33DilatedProfile
