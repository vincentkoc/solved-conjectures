import HosoyaInertGapCellDensities

/-! Disjoint rectangular truncations cover the positive odd differences of
the coindex valuations. Both directions of the rectangle grow independently. -/
namespace Arxiv.«2211.10788».NormOrderGaps
open Finset Filter Topology Erdos478 Erdos478.RootMoments Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section

def top (h t : ℕ) := h+2*t+1
abbrev Box (R : ℕ) := Fin R × Fin R
def boxMass (q R : ℕ) : ℝ := ∑ i : Box R, density q i.1 (top i.1 i.2)
def boxEvent (q R p : ℕ) : Prop := ∃ hp : Fact p.Prime, ∃ i : Box R, @Gap q i.1 (top i.1 i.2) p hp

theorem box_union {p q R : ℕ} (pr : p.Prime) :
    (∑ i : Box R, atom q i.1 (top i.1 i.2) p)=if boxEvent q R p then 1 else 0 := by
  let : Fact p.Prime := ⟨pr⟩
  have unique {i j : Box R} (a : Gap q i.1 (top i.1 i.2) p) (b : Gap q j.1 (top j.1 j.2) p) : i=j := by
    have x := a.2.1.symm.trans b.2.1
    have y := a.2.2.symm.trans b.2.2
    exact Prod.ext (Fin.ext x) (Fin.ext (by unfold top at y; omega))
  by_cases yes : boxEvent q R p
  · obtain ⟨_,i,hit⟩ := yes
    rw [if_pos (show boxEvent q R p from ⟨inferInstance,i,hit⟩),sum_eq_single i]
    · simp [atom,pr,hit]
    · intro j _ ne
      have no : ¬Gap q j.1 (top j.1 j.2) p := fun g => ne (unique g hit)
      simp [atom,pr,no]
    · simp
  · rw [if_neg yes]
    exact sum_eq_zero fun i _ => by
      have no : ¬Gap q i.1 (top i.1 i.2) p := fun g => yes ⟨inferInstance,i,g⟩
      simp [atom,pr,no]

theorem box_mean {q : ℕ} [Fact q.Prime] (odd : Odd q) (R : ℕ) (A : PrimeAverage) :
    Tendsto (fun X => A.avg X (fun p => if boxEvent q R p then (1:ℝ) else 0))
      atTop (𝓝 (boxMass q R)) := by
  have law : Tendsto (fun X => A.avg X (∑ i : Box R, atom q i.1 (top i.1 i.2)))
      atTop (𝓝 (boxMass q R)) := by
    simp only [map_sum,boxMass]
    exact tendsto_finsetSum _ fun i _ => cell_mean odd (by unfold top; omega) A
  apply CollisionLaw.mean_of_change A (b:=∑ i : Box R, atom q i.1 (top i.1 i.2)) 11 _ law
  intro p _ pr
  simpa only [Finset.sum_apply] using (box_union (q:=q) (R:=R) pr).symm

def gapMass (q : ℕ) : ℝ := ((q:ℝ)-1)*(q:ℝ)^3/(((q:ℝ)^3-1)*((q:ℝ)^4-1))

theorem box_limit {q : ℕ} (qp : q.Prime) :
    Tendsto (boxMass q) atTop (𝓝 (gapMass q)) := by
  let a : ℝ := 1/(q:ℝ)^3
  let b : ℝ := 1/(q:ℝ)^4
  let c : ℝ := ((q:ℝ)-1)/(q:ℝ)^4
  have gt : (1:ℝ)<q := by exact_mod_cast qp.one_lt
  have nz : (q:ℝ)≠0 := by linarith
  have small (j : ℕ) (pos : j≠0) : 1/(q:ℝ)^j<1 :=
    (div_lt_one (by positivity)).mpr (one_lt_pow₀ gt pos)
  have series (v : ℝ) (vp : 0≤v) (vl : v<1) :
      Tendsto (fun R : ℕ => ∑ i ∈ range R,v^i) atTop (𝓝 (1/(1-v))) := by
    simpa only [one_div] using (hasSum_geometric_of_lt_one vp vl).tendsto_sum_nat
  have factors (h t : ℕ) : density q h (top h t)=c*a^h*b^t := by
    unfold density top
    rw [show h+2*(h+2*t+1)+2=4+3*h+4*t by omega]
    simp only [pow_add,pow_mul,c,a,b,div_pow,one_pow]
    field_simp
  have expr (R : ℕ) : boxMass q R=c*(∑ i ∈ range R,a^i)*(∑ i ∈ range R,b^i) := by
    rw [←Fin.sum_univ_eq_sum_range (fun i => a^i),←Fin.sum_univ_eq_sum_range (fun i => b^i)]
    simp only [boxMass,Fintype.sum_prod_type,factors]
    simp_rw [←mul_sum]
    rw [←sum_mul,←mul_sum]
  have lim := ((tendsto_const_nhds (x:=c)).mul (series a (by dsimp [a]; positivity) (small 3 (by decide)))).mul
    (series b (by dsimp [b]; positivity) (small 4 (by decide)))
  have den (j : ℕ) (pos : j≠0) : (q:ℝ)^j-1≠0 := by have := one_lt_pow₀ gt pos; linarith
  have eq : c*(1/(1-a))*(1/(1-b))=gapMass q := by
    dsimp [c,a,b,gapMass]
    have d3 := den 3 (by decide)
    have d4 := den 4 (by decide)
    field_simp
  rw [show boxMass q=(fun R => c*(∑ i ∈ range R,a^i)*(∑ i ∈ range R,b^i)) from funext expr]
  simpa only [eq] using (show Tendsto (fun R => c*(∑ i ∈ range R,a^i)*(∑ i ∈ range R,b^i)) atTop _ from lim)

#print axioms box_union
#print axioms box_mean
#print axioms box_limit
end
end Arxiv.«2211.10788».NormOrderGaps
