import RudinPrimitiveRootCounts

/-! A uniform lower bound for the specific progression 24n+1. -/
noncomputable section
namespace RudinsConjecture.ResidueBounds

def canonicalRoot (j : ℕ) : ℕ := 3*j+1+j%2

theorem canonical_residue (j : ℕ) : canonicalRoot j ^ 2 ≡ 1 [MOD 24] := by
  have e : canonicalRoot j ≡ canonicalRoot (j%8) [MOD 24] := by
    have half : j%8%2=j%2 := Nat.mod_mod_of_dvd _ (by decide : 2∣8)
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨-((j/8:ℕ):ℤ),?_⟩
    unfold canonicalRoot
    rw [half]
    push_cast
    have division := congrArg (fun t : ℕ => (t:ℤ)) (Nat.mod_add_div j 8)
    push_cast at division
    omega
  have finite : ∀ x : Fin 8, canonicalRoot x ^ 2 ≡ 1 [MOD 24] := by decide
  exact (e.pow 2).trans (finite ⟨j%8,Nat.mod_lt _ (by decide)⟩)

theorem canonical_four (N k : ℕ) (hN : 6*k^2 ≤ N) : 4*k ≤ Q N 24 1 := by
  let entry := fun j => (canonicalRoot j)^2 / 24
  let hits : Set ℕ := {i | i<N ∧ IsSquare (24*i+1)}
  have val (j : ℕ) : 24*entry j+1=(canonicalRoot j)^2 := by
    have rem : canonicalRoot j^2%24=1 := canonical_residue j
    have eqn := Nat.mod_add_div (canonicalRoot j^2) 24
    rw [rem] at eqn
    exact (Nat.add_comm _ _).trans eqn
  have img (j : ℕ) (hj : j ∈ (Finset.range (4*k) : Set ℕ)) : entry j ∈ hits := by
    have idx := Finset.mem_range.mp hj
    have rlt : canonicalRoot j < 12*k := by unfold canonicalRoot; omega
    have b := Nat.pow_lt_pow_left rlt (by decide : 2 ≠ 0)
    change entry j<N ∧ _
    exact ⟨by nlinarith only [val j,b,hN],canonicalRoot j,by simpa only [←sq] using val j⟩
  have inj : Set.InjOn entry (Finset.range (4*k) : Set ℕ) := by
    intro x _ y _ eqn
    have e := (val x).symm.trans ((congrArg (fun t : ℕ => 24*t+1) eqn).trans (val y))
    have same := (Nat.pow_left_inj (by decide : 2≠0)).mp e
    unfold canonicalRoot at same
    omega
  have finite : hits.Finite := (Set.finite_lt_nat N).subset fun _ h => h.1
  simpa only [Set.ncard_coe_finset,Finset.card_range] using Set.ncard_le_ncard_of_injOn entry img inj finite

#print axioms RudinsConjecture.ResidueBounds.canonical_residue
#print axioms RudinsConjecture.ResidueBounds.canonical_four
end RudinsConjecture.ResidueBounds
end

/-! Among primitive progressions with difference 24, the initial term 1 maximizes every window. -/
noncomputable section
namespace RudinsConjecture.ResidueBounds

theorem root_span (s j : ℕ) :
    (canonicalRoot j)^2+(canonicalRoot s)^2  ≤  (canonicalRoot (s+j))^2+1 := by
  by_cases zero : s=0
  · simp [zero,canonicalRoot]
  by_cases e : s%2=0 <;> by_cases f : j%2=0
  all_goals
    unfold canonicalRoot
    have es : s%2=0 ∨ s%2=1 := by omega
    have js : j%2=0 ∨ j%2=1 := by omega
    rcases es with eqs|eqs <;> rcases js with eqj|eqj <;> try contradiction
    all_goals
      have sum : (s+j)%2=(s%2+j%2)%2 := Nat.add_mod _ _ _
      rw [sum,eqs,eqj]
      norm_num
      first | nlinarith only [Nat.zero_le (s*j)] |
        nlinarith only [Nat.mul_le_mul (show 1 ≤ s by omega) (show 1 ≤ j by omega),
          Nat.mul_le_mul_left j (show 1 ≤ s by omega),Nat.mul_le_mul_left s (show 1 ≤ j by omega)]

theorem canonical_inverse {a r i : ℕ} (ha : a.Coprime 24) (eqn : 24*i+a=r^2) :
    canonicalRoot (r/3)=r := by
  have md : r^2 ≡ a [MOD 24] := by rw [←eqn];simp [Nat.ModEq]
  have unit : r.Coprime 24 := (Nat.coprime_pow_left_iff (by decide : 0<2) r 24).mp (md.gcd_eq.trans ha)
  have small : ∀ t : Fin 6, (t:ℕ).Coprime 6 → (t:ℕ)=1 ∨ (t:ℕ)=5 := by decide
  have six := Nat.Coprime.of_dvd_right (by decide : 6∣24) unit
  have res : r%6=1 ∨ r%6=5 := small ⟨r%6,Nat.mod_lt _ (by decide)⟩ ((Nat.mod_modEq r 6).gcd_eq.trans six)
  unfold canonicalRoot
  omega

theorem difference_twentyfour (N a : ℕ) (ha : a.Coprime 24) :
    Q N 24 a  ≤  Q N 24 1 := by
  classical
  let hits (b : ℕ) : Set ℕ := {i | i<N ∧ IsSquare (24*i+b)}
  let idx (i : ℕ) := (24*i+a).sqrt / 3
  have exact_root (i) (hi : i ∈ hits a) : (canonicalRoot (idx i))^2=24*i+a := by
    obtain ⟨_,r,eqn⟩ := hi
    have inv := canonical_inverse ha (show 24*i+a=r^2 by simpa only [sq] using eqn)
    simp only [idx,eqn,Nat.sqrt_eq,inv,sq]
  have ex : ∃ k, a ≤ (canonicalRoot k)^2 := by
    refine ⟨a,?_⟩
    unfold canonicalRoot
    nlinarith only [Nat.zero_le (a%2),Nat.le_mul_self a,Nat.zero_le (a*(a%2)),Nat.zero_le ((a%2)^2)]
  let k := Nat.find ex
  have lb (i) (hi : i ∈ hits a) : k ≤ idx i := Nat.find_min' ex (by rw [exact_root i hi];omega)
  let toIndex (i : ℕ) := (canonicalRoot (idx i-k))^2 / 24
  have val (i) : 24*toIndex i+1=(canonicalRoot (idx i-k))^2 := by
    have rem : (canonicalRoot (idx i-k))^2%24=1 := canonical_residue _
    have eqn := Nat.mod_add_div (canonicalRoot (idx i-k)^2) 24
    rw [rem] at eqn
    exact (Nat.add_comm _ _).trans eqn
  have into (i) (hi : i ∈ hits a) : toIndex i ∈ hits 1 := by
    have span := root_span k (idx i-k)
    rw [Nat.add_sub_of_le (lb i hi),exact_root i hi,←val] at span
    have low : a ≤ (canonicalRoot k)^2 := Nat.find_spec ex
    exact ⟨by have := hi.1;omega,canonicalRoot _,by simpa only [←sq] using val i⟩
  have inj : Set.InjOn toIndex (hits a) := by
    intro i hi j hj h
    have eql := (val i).symm.trans ((congrArg (fun t : ℕ => 24*t+1) h).trans (val j))
    have roots_eq := (Nat.pow_left_inj (by decide : 2≠0)).mp eql
    unfold canonicalRoot at roots_eq
    have ind : idx i=idx j := by have := lb i hi; have := lb j hj; omega
    have p := (exact_root i hi).symm.trans ((congrArg (fun t => (canonicalRoot t)^2) ind).trans (exact_root j hj))
    omega
  exact Set.ncard_le_ncard_of_injOn toIndex into inj ((Set.finite_lt_nat N).subset fun _ h => h.1)

#print axioms RudinsConjecture.ResidueBounds.root_span
#print axioms RudinsConjecture.ResidueBounds.canonical_inverse
#print axioms RudinsConjecture.ResidueBounds.difference_twentyfour
end RudinsConjecture.ResidueBounds
end
