import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Step integrals for odd midpoint samples on the positive half-line. -/
namespace Arxiv.«2501.03234».ThetaOddMeshIntegral
open Set MeasureTheory Filter Function
open scoped Topology
noncomputable section

def index (p : ℕ) (x : ℝ) := ⌊(p:ℝ)*x/2⌋₊
def point (p : ℕ) (x : ℝ) := (2*(index p x:ℝ)+1)/p
def cell (p k : ℕ) := Ico (2*(k:ℝ)/p) (2*((k:ℝ)+1)/p)

theorem member {p k : ℕ} (hp : 0<p) {x : ℝ} :
    x∈cell p k ↔ 0≤x ∧ index p x=k := by
  have h : 0<(p:ℝ) := by exact_mod_cast hp
  constructor
  · intro hx
    have h₀ : 0≤x := (by positivity : 0≤2*(k:ℝ)/p).trans hx.1
    refine ⟨h₀,(Nat.floor_eq_iff (by positivity)).mpr ?_⟩
    constructor
    · linarith only [(div_le_iff₀ h).mp hx.1]
    · linarith only [(lt_div_iff₀ h).mp hx.2]
  · rintro ⟨hx,hi⟩
    have hf := (Nat.floor_eq_iff (by positivity : 0≤(p:ℝ)*x/2)).mp hi
    exact ⟨(div_le_iff₀ h).mpr (by linarith only [hf.1]),(lt_div_iff₀ h).mpr (by linarith only [hf.2])⟩

theorem geometry {p : ℕ} (hp : 0<p) {x : ℝ} (hx : 0≤x) :
    x/2≤point p x ∧ |point p x-x|≤1/(p:ℝ) := by
  have h : 0<(p:ℝ) := by exact_mod_cast hp
  have hz : 0≤(index p x:ℝ) := by positivity
  have hi := (Nat.floor_eq_iff (n:=index p x) (by positivity : 0≤(p:ℝ)*x/2)).mp rfl
  dsimp only [point];rw [abs_le]
  constructor
  · rw [le_div_iff₀ h];linarith only [hi.2,hz]
  · constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ h]
      field_simp;linarith only [hi.2]
    · rw [sub_le_iff_le_add,div_le_iff₀ h]
      field_simp;linarith only [hi.1]

theorem converges {x : ℝ} (hx : 0≤x) : Tendsto (fun p : ℕ => point p x) atTop (𝓝 x) := by
  have hzero : Tendsto (fun p : ℕ => 1/(p:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop (0:ℕ),hzero.eventually_lt_const hε] with p hp h
  rw [Real.dist_eq];exact (geometry hp hx).2.trans_lt h

theorem integral {p : ℕ} (hp : 0<p) (f : ℝ → ℝ)
    (hI : IntegrableOn (fun x => f (point p x)) (Ici 0)) :
    HasSum (fun k : ℕ => 2/(p:ℝ)*f ((2*(k:ℝ)+1)/p)) (∫ x in Ici 0,f (point p x)) := by
  have h : 0<(p:ℝ) := by exact_mod_cast hp
  have hu : (⋃ k,cell p k)=Ici 0 := by
    ext x;constructor
    · intro hx;obtain ⟨k,hk⟩ := mem_iUnion.mp hx;exact ((member hp).mp hk).1
    · intro hx;exact mem_iUnion.mpr ⟨index p x,(member hp).mpr ⟨hx,rfl⟩⟩
  have hd : Pairwise (Disjoint on cell p) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hxi hxj
    exact hij (((member hp).mp hxi).2.symm.trans ((member hp).mp hxj).2)
  have hh := hasSum_integral_iUnion (s:=cell p) (f:=fun x => f (point p x)) (μ:=volume)
    (fun k => (measurableSet_Ico : MeasurableSet (cell p k))) hd (by rwa [hu])
  rw [hu] at hh
  apply hh.congr_fun;intro k
  have he : (∫ x in cell p k,f (point p x))=∫ _x in cell p k,f ((2*(k:ℝ)+1)/p) := by
    apply setIntegral_congr_fun measurableSet_Ico
    intro x hx
    change f ((2*(index p x:ℝ)+1)/p)=f ((2*(k:ℝ)+1)/p)
    rw [((member hp).mp hx).2]
  rw [he,setIntegral_const,cell,Real.volume_real_Ico_of_le (by gcongr;linarith),smul_eq_mul]
  ring

#print axioms geometry
#print axioms integral
end
end Arxiv.«2501.03234».ThetaOddMeshIntegral
