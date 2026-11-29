import Erdos478CompleteWeightedFareyLaw

/-! # Near-full factorial images on prescribed sets of order almost p^(2/5) -/
namespace Erdos478.WeightedOverlaps
open Finset Real Filter Topology AnchorQuotients RisingOverlaps
open scoped Classical
noncomputable section

theorem prescribed_size {a b : ℝ} {p : ℕ} (prime : p.Prime) (large : 8≤(p:ℝ)^a)
    (size : (fareyIntervals p (powerWindow a p) (powerWindow b p)).card=
      (∑ q∈Icc 2 (powerWindow a p),q.totient)*(powerWindow b p+1)) :
    (p:ℝ)^(2*a+b)≤2304*(fareyIntervals p (powerWindow a p) (powerWindow b p)).card := by
  let Q := powerWindow a p
  let h := powerWindow b p
  let n := Q/4
  have frac := farey_quadratic Q
  have num : (n:ℝ)^2≤36*((farey Q).card:ℝ) := by exact_mod_cast frac
  have fq : (p:ℝ)^a<(Q:ℝ)+1 := Nat.lt_floor_add_one _
  have rem : Q≤4*n+3 := by dsimp only [n];omega
  have rem' : (Q:ℝ)≤4*n+3 := by exact_mod_cast rem
  have q : (p:ℝ)^a≤8*n := by linarith
  have pos : 0<(p:ℝ) := Nat.cast_pos.mpr prime.pos
  have s := pow_le_pow_left₀ (rpow_nonneg pos.le _) q 2
  have count : ((p:ℝ)^a)^2≤2304*(farey Q).card := by linarith only [s,num]
  have H : (p:ℝ)^b≤(h:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have bound := mul_le_mul count H (rpow_nonneg pos.le _) (by positivity)
  rw [size,←farey_card,Nat.cast_mul,Nat.cast_add,Nat.cast_one,rpow_add pos,show 2*a=a*2 by ring,rpow_mul pos.le,rpow_two]
  change ((p:ℝ)^a)^2*(p:ℝ)^b≤2304*((farey Q).card*((h:ℝ)+1))
  linarith only [bound]

/-- One explicit set of good primes for each fixed epsilon. The exceptional-prime count
is polynomially sublinear. The prescribed intervals and their image both use host indices. -/
theorem two_fifths_farey {ε : ℝ} (pos : 0<ε) (small : ε<1/5) :
    let a := 1/10-ε/2
    let b : ℝ := 1/5
    let g := ε/2
    (∀ X : ℕ,2≤X → (((Nat.primesLE X).filter (fun p => ¬Regular a b g p)).card:ℝ)≤
      (1+72/(1-ε))*(X:ℝ)^(1-ε)+1) ∧
    Tendsto (fun X : ℕ => (((Nat.primesLE X).filter (fun p => ¬Regular a b g p)).card:ℝ)/X.primeCounting)
      atTop (𝓝 0) ∧ Tendsto (fun p : ℕ => 3*(p:ℝ)^(-ε)+(p:ℝ)^(-g)) atTop (𝓝 0) ∧
    ∀ᶠ p : ℕ in atTop,p.Prime → Regular a b g p →
      let I := fareyIntervals p (powerWindow a p) (powerWindow b p)
      I⊆Ico 1 p ∧ I.card=(∑ q∈Icc 2 (powerWindow a p),q.totient)*(powerWindow b p+1) ∧
      (p:ℝ)^(2/5-ε)≤2304*I.card ∧
      (I.card:ℝ)-((I.image (fun i => i.factorial%p)).card:ℝ)≤I.card*(3*(p:ℝ)^(-ε)+(p:ℝ)^(-g)) := by
  let a : ℝ := 1/10-ε/2
  let b : ℝ := 1/5
  let g := ε/2
  have ha : 0<a := by dsimp [a];linarith
  have hb : 0≤b := by norm_num [b]
  have hg : 0<g := by dsimp [g];linarith
  have e : 4*a+3*b+2*g=1-ε := by dsimp [a,b,g];ring
  have expo : 4*a+3*b+2*g<1 := by linarith
  have gap : 2*a-b= -ε := by dsimp [a,b];ring
  have total : 2*a+b=2/5-ε := by dsimp [a,b];ring
  obtain ⟨density,decay,law⟩ := complete_weighted_farey ha.le hb hg (by linarith) expo
  rw [gap] at decay
  refine ⟨?_,density,decay,?_⟩
  · intro X hx
    simpa only [exceptional_eq,e] using sparse_count ha.le hb hg.le (by linarith) expo hx
  · have grow := ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 8
    filter_upwards [grow,eventually_ge_atTop (4:ℕ)] with p large big
    intro prime good
    obtain ⟨inside,size,share⟩ := law p prime big good
    refine ⟨inside,size,?_,?_⟩
    · rw [←total]
      exact prescribed_size prime large size
    · simpa only [gap] using share

#print axioms prescribed_size
#print axioms two_fifths_farey
end
end Erdos478.WeightedOverlaps
