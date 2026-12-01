import MinModulusActualMultiplicityCounts

/-! Every point probability for the actual number of alternative multisets on a uniform residue set. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08366».CriticalProfiles

open Finset Function RandomValidity Filter
open scoped Topology

noncomputable def exactSets (t n p : ℕ) [NeZero p] : Finset (Finset (ZMod p)) := by
  classical exact (univ.powersetCard n).filter fun A => setProfileCount n A=t

noncomputable def setPointFraction (t n : ℕ) (p : Nat.Primes) : ℝ :=
  let _ : NeZero p.val := ⟨p.prop.ne_zero⟩
  ((exactSets t n p.val).card:ℝ)/(p.val.choose n:ℝ)

theorem all_labels {n p : ℕ} [NeZero p] :
    labelled n ((univ : Finset (ZMod p)).powersetCard n) =
      (univ.filter (fun x : Fin n → ZMod p => Injective x)) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨A,_,lab⟩ := mem_biUnion.mp hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp lab).2.1⟩
  · intro hx
    have inj := (mem_filter.mp hx).2
    have size : (supportSet x).card=n := by simp [supportSet,card_image_of_injective _ inj]
    exact mem_biUnion.mpr ⟨supportSet x,mem_powersetCard.mpr ⟨subset_univ _,size⟩,
      mem_filter.mpr ⟨mem_univ _,inj,rfl⟩⟩

theorem finite_event_bounds (t n p : ℕ) [Fact p.Prime] (hp : n<p) :
    pointFraction t n p - (1-(p.descFactorial n:ℝ)/(p:ℝ)^n) ≤
        ((exactSets t n p).card:ℝ)*n.factorial/(p:ℝ)^n ∧
    ((exactSets t n p).card:ℝ)*n.factorial/(p:ℝ)^n ≤ pointFraction t n p := by
  classical
  let E := (univ : Finset (Fin n → ZMod p)).filter fun x => (collisions x).card=t
  let J := (univ : Finset (Fin n → ZMod p)).filter Injective
  have cut : E ∩ J = labelled n (exactSets t n p) := by
    ext x
    constructor
    · intro hx
      obtain ⟨he,hj⟩ := mem_inter.mp hx
      have lab : x ∈ labelled n ((univ : Finset (ZMod p)).powersetCard n) := by rwa [all_labels]
      obtain ⟨A,ha,hxA⟩ := mem_biUnion.mp lab
      exact mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨ha, (label_profiles hp hxA).symm.trans (mem_filter.mp he).2⟩,hxA⟩
    · intro hx
      obtain ⟨A,ha,hxA⟩ := mem_biUnion.mp hx
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(label_profiles hp hxA).trans (mem_filter.mp ha).2⟩,
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hxA).2.1⟩⟩
  have count : (E ∩ J).card = (exactSets t n p).card*n.factorial := by
    rw [cut]
    exact labelled_count (exactSets t n p) (fun A hA => (mem_powersetCard.mp (mem_filter.mp hA).1).2)
  have total : J.card = p.descFactorial n := by
    dsimp [J]
    rw [←all_labels,labelled_count _ (fun A hA => (mem_powersetCard.mp hA).2)]
    simp [ZMod.card,Nat.descFactorial_eq_factorial_mul_choose,Nat.mul_comm]
  have loss : (E \ J).card ≤ ((univ : Finset (Fin n → ZMod p)) \ J).card :=
    card_le_card (sdiff_subset_sdiff (subset_univ _) (Subset.rfl))
  have union := card_sdiff_add_card_inter E J
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card,total] at loss
  have h1 : E.card + p.descFactorial n ≤ (exactSets t n p).card*n.factorial + p^n := by
    have bound := Nat.descFactorial_le_pow p n
    omega
  have h2 : (exactSets t n p).card*n.factorial ≤ E.card := by rw [←count]; exact card_le_card inter_subset_left
  have r1 : (E.card:ℝ) + (p.descFactorial n:ℝ) ≤ (exactSets t n p).card*(n.factorial:ℝ)+(p:ℝ)^n := by exact_mod_cast h1
  have r2 : ((exactSets t n p).card:ℝ)*n.factorial ≤ E.card := by exact_mod_cast h2
  have pp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  change (E.card:ℝ)/(p:ℝ)^n - (1-_) ≤ _ ∧ _ ≤ (E.card:ℝ)/(p:ℝ)^n
  constructor
  · rw [sub_le_iff_le_add]
    field_simp
    linarith
  · exact div_le_div_of_nonneg_right r2 (by positivity)

theorem unordered_point_limit (p : ℕ → Nat.Primes) {rate : ℝ}
    (h : Tendsto (fun n => (scale n:ℝ)/(p n).val) atTop (𝓝 rate)) (t : ℕ) :
    Tendsto (fun n => setPointFraction t n (p n)) atTop
      (𝓝 ((rate^t/t.factorial)*Real.exp (-rate))) := by
  let g (n : ℕ) : ℝ := ((p n).val.descFactorial n:ℝ)/((p n).val:ℝ)^n
  let u (n : ℕ) : ℝ :=
    let _ : Fact (p n).val.Prime := ⟨(p n).prop⟩
    ((exactSets t n (p n).val).card:ℝ)*n.factorial/((p n).val:ℝ)^n
  have prob := point_limit p h t
  have factor : Tendsto g atTop (𝓝 1) := label_factor p h
  have lower := prob.sub ((tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).sub factor)
  simp only [sub_self,sub_zero] at lower
  have sizes := eventually_modulus p h 0
  have lim : Tendsto u atTop (𝓝 ((rate^t/t.factorial)*Real.exp (-rate))) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower prob
    · filter_upwards [sizes] with n hn
      exact (@finite_event_bounds t n (p n).val ⟨(p n).prop⟩ (by omega)).1
    · filter_upwards [sizes] with n hn
      exact (@finite_event_bounds t n (p n).val ⟨(p n).prop⟩ (by omega)).2
  have ratio := lim.div factor one_ne_zero
  rw [div_one] at ratio
  apply ratio.congr'
  filter_upwards [sizes] with n hn
  let : Fact (p n).val.Prime := ⟨(p n).prop⟩
  have hn' : n ≤ (p n).val := by omega
  have hc : ((p n).val.choose n : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn').ne'
  have pp : ((p n).val : ℝ) ≠ 0 := by exact_mod_cast (p n).prop.ne_zero
  change _ / ((p n).val:ℝ)^n / (((p n).val.descFactorial n:ℝ)/((p n).val:ℝ)^n) = _
  unfold setPointFraction
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

#print axioms Arxiv.«2607.08366».CriticalProfiles.all_labels
#print axioms Arxiv.«2607.08366».CriticalProfiles.finite_event_bounds
#print axioms Arxiv.«2607.08366».CriticalProfiles.unordered_point_limit

end Arxiv.«2607.08366».CriticalProfiles
