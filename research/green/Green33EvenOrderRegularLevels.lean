import Green33BoundedDilationFibers
import Green33FifthAtomEstimates

/-! Quantitative regular-level estimates with a binary quotient of size
at most four and squared deficit one. -/
namespace Green33EvenOrderDefect
open Finset Green33DilatedProfile Green33ReflectionRigidity Green33CrossDilation Green33TorsionDeficit
open scoped Pointwise Classical
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem regular_levels (D:Finset G) (st:reflectedPart D 0=D) (full:D+D=univ)
    (tors:(twoTorsion G).card≤4) (r:ℕ) (low:r≤1) (phase:2*D.card%3=r)
    (big:10^36≤D.card) (size:D.card^2=2*Fintype.card G+1):
    let k:ℝ:=D.card
    let Q:ℝ:=Fintype.card G
    let f:=dilated D
    (∀ z,4*10^12*(f z:ℝ)≤k) ∧
      (∑ z:G,((f z:ℝ)-r-3*indicator f r z)^2)≤480*k ∧
      ((univ.filter (fun z=>f z≠r ∧ f z≠r+3)).card:ℝ)≤120*k ∧
      (∀ v:G,v≠0 → |(upperPairs f r v:ℝ)-(density r)^2*Q|≤Q/10^8) := by
  dsimp only
  let k:ℝ:=D.card
  let Q:ℝ:=Fintype.card G
  let f:=dilated D
  have hk:10^36≤k:=by dsimp only [k];exact_mod_cast big
  have kp:0≤k:=by linarith
  have large:=mul_nonneg kp (sub_nonneg.mpr hk)
  have roof:k^2=2*Q+1:=by dsimp only [k,Q];exact_mod_cast size
  have fiber (z:G):(univ.filter (fun x:G=>x+x=z)).card≤4:=by
    change (groupFiber (doubling G) z).card≤4
    rw [doubling_fiber_count];split_ifs <;> omega
  have cert:=regular_certificate D 0 st full 1 4 (by omega) fiber r low phase
  simp only [Nat.cast_one,Nat.cast_ofNat] at cert
  have cost:4*k*(3*((1:ℝ)+4)+5)+4*k*(1+6)+4≤120*k:=by linarith
  have dev (z:G) (hz:r+3≤f z):((f z:ℝ)-r-3)^2≤120*k:=(cert.2.2.1 z hz).trans cost
  have off:=cert.1.trans cost
  change (∀ z,4*10^12*(f z:ℝ)≤k) ∧ _ ∧ _ ∧ _
  refine ⟨?_,?_,off,?_⟩
  · intro z
    by_cases huge:r+3≤f z
    · have h:=dev z huge
      have rr:(r:ℝ)≤1:=by exact_mod_cast low
      have sq:=sq_nonneg ((f z:ℝ)-r-3-10^16)
      linarith only [h,sq,rr,hk]
    · have h:f z≤3:=by omega
      have up:(f z:ℝ)≤3:=by exact_mod_cast h
      linarith
  · have point (z:G):3*indicator f r z=(if f z=r+3 then (3:ℝ) else 0):=by
      by_cases eq:f z=r+3 <;> simp [indicator,upperBit,eq]
    change (∑ z:G,((f z:ℝ)-r-3*indicator f r z)^2)≤480*k
    simp only [point]
    exact cert.2.2.2.trans (by linarith only [cost])
  · intro v hv
    have h:=upper_difference_budget D 0 v st full 1 4 (by omega) fiber r low phase
    simp only [if_neg hv,sub_zero,Nat.cast_one,Nat.cast_ofNat] at h
    obtain ⟨a,b⟩:=abs_le.mp h
    change |(upperPairs f r v:ℝ)-density r^2*Q|≤Q/10^8
    change -(39*(4*k*(3*((1:ℝ)+4)+5)+4*k*(1+6)+4)+2*(1+2))≤9*(upperPairs f r v:ℝ)-(2-(r:ℝ))^2*Q at a
    change 9*(upperPairs f r v:ℝ)-(2-(r:ℝ))^2*Q≤39*(4*k*(3*((1:ℝ)+4)+5)+4*k*(1+6)+4)+2*(1+2) at b
    interval_cases r <;> norm_num [density] at * <;> apply abs_le.mpr <;> constructor <;>
      linarith only [a,b,roof,large,hk]

#print axioms regular_levels
end Green33EvenOrderDefect
