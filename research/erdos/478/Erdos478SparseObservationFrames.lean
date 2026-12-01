import Erdos478SparsePrimeImageEstimator
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Find

/-! Choose the precision level from the common index range alone.
The same mask at a given range serves every modulus and every long interval. -/
namespace Erdos478.ThinnedImages
open Finset Filter
open scoped Topology Classical

def level (T : ℕ) := Nat.findGreatest (fun m ↦ noiseScale m≤T) T

theorem level_grows : Tendsto level atTop atTop := by
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [eventually_ge_atTop (max m (noiseScale m))] with T ht
  exact Nat.le_findGreatest ((le_max_left ..).trans ht) ((le_max_right ..).trans ht)

theorem level_fits : ∀ᶠ T : ℕ in atTop,0<level T ∧ noiseScale (level T)≤T := by
  filter_upwards [level_grows.eventually_ge_atTop 1,eventually_ge_atTop (noiseScale 1),eventually_ge_atTop 1] with T hl hs hp
  exact ⟨hl,Nat.findGreatest_spec (P:=fun m ↦ noiseScale m≤T) hp hs⟩

noncomputable def commonIndices (T : ℕ) : Finset ℕ :=
  if h : ∃ J⊆Ico 1 (T^4+1),goodMask T (level T) J then Classical.choose h else ∅

theorem commonIndices_good : ∀ᶠ T : ℕ in atTop,commonIndices T⊆Ico 1 (T^4+1) ∧ goodMask T (level T) (commonIndices T) := by
  filter_upwards [level_fits,risk_vanishes.eventually_lt_const (by norm_num : (0:ℝ)<1)] with T h r
  have ex := common_mask h.1 h.2 r
  simpa only [commonIndices,dif_pos ex] using Classical.choose_spec ex

def frame (p : ℕ) := (p-1).sqrt

theorem frame_grows : Tendsto frame atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [eventually_ge_atTop (a*a+1)] with p hp
  exact Nat.le_sqrt.mpr (by omega)

theorem full_interval_fits {p : ℕ} (hp : 5≤p) :
    (p,1,p-1)∈queries (frame p) := by
  let T := frame p
  have large : 2≤T := Nat.le_sqrt.mpr (by omega)
  have lower : T^2≤p-1 := by simpa only [pow_two,T,frame] using Nat.sqrt_le (p-1)
  have upper : p≤(T+1)^2 := by have h := Nat.lt_succ_sqrt' (p-1);change p-1<(T+1)^2 at h;omega
  have base : T+1≤T^2 := by nlinarith [Nat.mul_self_le_mul_self large]
  have pu : p≤T^4 := upper.trans ((Nat.pow_le_pow_left base 2).trans_eq (by ring))
  change (p,1,p-1)∈queries T
  exact query_mem (T:=T) (by omega) pu (by decide) (by omega) lower (by omega)

noncomputable def observed (p : ℕ) := commonIndices (frame p)∩Ico 1 p

noncomputable def observedImage (p : ℕ) : ℝ :=
  sparseScore (level (frame p)) (fun i : ℕ ↦ i.factorial%p) (observed p)

theorem full_readout : ∀ᶠ p : ℕ in atTop,
    |observedImage p-((Ico 1 p).image (fun i : ℕ ↦ i.factorial%p)).card|<(p-1:ℕ)*tolerance (level (frame p)) ∧
    ((observed p).card:ℝ)<(2:ℝ)*((p-1:ℕ):ℝ)*sampleRate (level (frame p)) := by
  filter_upwards [frame_grows.eventually commonIndices_good,eventually_ge_atTop 5] with p good hp
  have val := good.2 _ (full_interval_fits hp)
  have rz : residue (p,1,p-1)=(fun i : ℕ ↦ i.factorial%p) := rfl
  simpa only [observedImage,observed,indices,rz,show 1+(p-1)=p by omega,Nat.card_Ico] using val

end Erdos478.ThinnedImages

#print axioms Erdos478.ThinnedImages.level
#print axioms Erdos478.ThinnedImages.level_grows
#print axioms Erdos478.ThinnedImages.level_fits
#print axioms Erdos478.ThinnedImages.commonIndices
#print axioms Erdos478.ThinnedImages.commonIndices_good
#print axioms Erdos478.ThinnedImages.frame
#print axioms Erdos478.ThinnedImages.frame_grows
#print axioms Erdos478.ThinnedImages.full_interval_fits
#print axioms Erdos478.ThinnedImages.observed
#print axioms Erdos478.ThinnedImages.observedImage
#print axioms Erdos478.ThinnedImages.full_readout
