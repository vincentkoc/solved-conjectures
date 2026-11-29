import Green33FifthPatternAverage
import Green33FifthMarginTolerance

/-! Quantitative bounds for the levels of the second dilation at squared
surplus two or three. Doubling is injective in the orders considered. -/
namespace Green33CrossDilation
open Finset Green33DilatedProfile Green33ReflectionRigidity
open scoped Pointwise Classical
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem singleton_double_fiber (inj:Function.Injective (fun x:G=>x+x)) (z:G):
    (univ.filter (fun x:G=>x+x=z)).card≤1:=
  card_le_one.mpr fun _ hx _ hy=>inj ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

theorem atom_estimates (D:Finset G) (st:reflectedPart D 0=D) (full:D+D=univ)
    (inj:Function.Injective (fun x:G=>x+x)) (r:ℕ) (low:r≤1) (phase:2*D.card%3=r)
    (big:10^30≤D.card) (lo:2*Fintype.card G+2≤D.card^2) (hi:D.card^2≤2*Fintype.card G+3):
    let k:ℝ:=D.card
    let Q:ℝ:=Fintype.card G
    let f:=dilated D
    (∀ z,10^10*(f z:ℝ)≤k) ∧
      (∑ z:G,((f z:ℝ)-r-3*indicator f r z)^2)≤280*k ∧
      ((univ.filter (fun z=>f z≠r ∧ f z≠r+3)).card:ℝ)≤70*k ∧
      |((univ.filter (fun z=>f z=r+3)).card:ℝ)-density r*Q|≤Q/1000000 ∧
      (∀ v:G,v≠0 → |(upperPairs f r v:ℝ)-(density r)^2*Q|≤Q/1000000) := by
  dsimp only
  let k:ℝ:=D.card
  let Q:ℝ:=Fintype.card G
  let f:=dilated D
  have hk:10^30≤k:=by dsimp only [k];exact_mod_cast big
  have kp:0≤k:=by linarith
  have large:=mul_nonneg kp (sub_nonneg.mpr hk)
  have roof:k^2≤2*Q+3:=by dsimp only [k,Q];exact_mod_cast hi
  have floor:2*Q+2≤k^2:=by dsimp only [k,Q];exact_mod_cast lo
  have cert:=regular_certificate D 0 st full 3 1 hi (singleton_double_fiber inj) r low phase
  simp only [Nat.cast_one,Nat.cast_ofNat] at cert
  have cost:1*k*(3*((3:ℝ)+4)+5)+4*k*(3+6)+4≤70*k:=by linarith
  have dev (z:G) (hz:r+3≤f z):((f z:ℝ)-r-3)^2≤70*k:=(cert.2.2.1 z hz).trans cost
  have off:=cert.1.trans cost
  have mean:=cert.2.1.trans cost
  change |k^2-r*Q-3*((univ.filter (fun z=>f z=r+3)).card:ℝ)|≤70*k at mean
  change (∀ z,10^10*(f z:ℝ)≤k) ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨?_,?_,off,?_,?_⟩
  · intro z
    by_cases huge:r+3≤f z
    · have h:=dev z huge
      have rr:(r:ℝ)≤1:=by exact_mod_cast low
      have sq:=sq_nonneg ((f z:ℝ)-r-3-10^14)
      linarith only [h,sq,rr,hk]
    · have h:f z≤3:=by omega
      have up:(f z:ℝ)≤3:=by exact_mod_cast h
      linarith
  · have point (z:G):3*indicator f r z=(if f z=r+3 then (3:ℝ) else 0):=by
      by_cases eq:f z=r+3 <;> simp [indicator,upperBit,eq]
    change (∑ z:G,((f z:ℝ)-r-3*indicator f r z)^2)≤280*k
    simp only [point]
    exact cert.2.2.2.trans (by linarith only [cost])
  · obtain ⟨m₁,m₂⟩:=abs_le.mp mean
    change |((univ.filter (fun z=>f z=r+3)).card:ℝ)-density r*Q|≤Q/1000000
    interval_cases r <;> norm_num [density] at * <;> apply abs_le.mpr <;> constructor <;>
      linarith only [m₁,m₂,floor,roof,large,hk]
  · intro v hv
    have h:=upper_difference_budget D 0 v st full 3 1 hi (singleton_double_fiber inj) r low phase
    simp only [if_neg hv,sub_zero,Nat.cast_one,Nat.cast_ofNat] at h
    obtain ⟨a,b⟩:=abs_le.mp h
    change |(upperPairs f r v:ℝ)-density r^2*Q|≤Q/1000000
    change -(39*(1*k*(3*((3:ℝ)+4)+5)+4*k*(3+6)+4)+2*(3+2))≤9*(upperPairs f r v:ℝ)-(2-(r:ℝ))^2*Q at a
    change 9*(upperPairs f r v:ℝ)-(2-(r:ℝ))^2*Q≤39*(1*k*(3*((3:ℝ)+4)+5)+4*k*(3+6)+4)+2*(3+2) at b
    interval_cases r <;> norm_num [density] at * <;> apply abs_le.mpr <;> constructor <;>
      linarith only [a,b,roof,large,hk]

#print axioms atom_estimates
end Green33CrossDilation
