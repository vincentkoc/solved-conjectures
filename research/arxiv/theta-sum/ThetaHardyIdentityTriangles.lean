import ThetaHardyPrimitivePairMass

/-! The increasing triangle contributes exactly half the primitive mass off the diagonal. -/
noncomputable section
open Filter Topology Real Finset
namespace Arxiv.«2501.03234».ThetaHardyIdentityTriangles
open ThetaHardyOddPairContent ThetaHardyPrimitivePairMass ThetaHardyPowerFunction ThetaProfiniteUnits
open ThetaSignedExtremeSpectrum ThetaHardyPowerPeriods ThetaHardyPowerReflection

def base (d : ℝ) (z : ℕ × ℕ) := if primitive z then pair d z else 0
def lower (d : ℝ) (z : ℕ × ℕ) := if z.1<z.2 then base d z else 0
def upper (d : ℝ) (z : ℕ × ℕ) := if z.2≤z.1 then term d z 1 else 0

lemma base_sum (d : ℝ) : (∑' z,base d z)=mass d := by
  unfold mass
  symm
  refine (tsum_subtype {z : ℕ × ℕ | primitive z} (pair d)).trans ?_
  apply tsum_congr
  intro z
  by_cases h : primitive z <;> simp [base,Set.indicator,h]

lemma sbase {d : ℝ} (hd : 0<d) : Summable (base d) := by
  exact ((pair_summable hd).indicator {z | primitive z}).congr fun z => by
    by_cases h : primitive z <;> simp [base,Set.indicator,h]
lemma slower {d : ℝ} (hd : 0<d) : Summable (lower d) := by
  exact ((sbase hd).indicator {z | z.1<z.2}).congr fun z => by
    by_cases h : z.1<z.2 <;> simp [lower,Set.indicator,h]
lemma supper {d : ℝ} (hd : 0<d) : Summable (upper d) := by
  exact ((summable_term hd 1).indicator {z | z.2≤z.1}).congr fun z => by
    by_cases h : z.2≤z.1 <;> simp [upper,Set.indicator,h]

lemma identity_term {u b : ℕ} (h : primitive (u,b)) (d : ℝ) :
    term d (u,b) 1=plus (u,b)*pair d (u,b) := by
  rw [term,if_pos h,weight_eq]
  congr 1
  by_cases hb : b=1
  · simp [cylindrical,ThetaProfiniteUnits.cylinder,rowSign,plus,hb]
  have bp : 2≤b := by have := h.2.1;change b%2=1 at this;omega
  have hf : 1<b.factorial := lt_of_lt_of_le (by decide : 1<Nat.factorial 2) (Nat.factorial_le bp)
  simp [cylindrical,ThetaProfiniteUnits.cylinder,map_one,Units.val_one,ZMod.val_one_eq_one_mod,
    Nat.mod_eq_of_lt hf,rowSign,ThetaCotangentTriangle.reciprocalSign,plus,parity,ZMod.val_natCast]

lemma split (d : ℝ) (z : ℕ × ℕ) : term d z 1=lower d z+upper d z := by
  obtain ⟨u,b⟩ := z
  by_cases h : u<b
  · simp only [lower,upper,h,not_le.mpr h,if_true,if_false,add_zero]
    by_cases p : primitive (u,b)
    · rw [identity_term p,base,if_pos p,ThetaExtremeHardyBias.plus_small h p.1,one_mul]
    · simp [term,base,p]
  · simp [lower,upper,h,le_of_not_gt h]

lemma base_split (d : ℝ) (z : ℕ × ℕ) :
    base d z=lower d z+lower d z.swap+(if z=(1,1) then 1 else 0) := by
  obtain ⟨u,b⟩ := z
  have hs : base d (b,u)=base d (u,b) := by
    have hp : primitive (b,u) ↔ primitive (u,b) := by
      simp only [primitive,Nat.coprime_comm (n:=b) (m:=u)]
      tauto
    simp [base,hp,pair,mul_comm]
  rcases lt_trichotomy u b with h|rfl|h
  · have hn : (u,b)≠(1,1) := by rintro ⟨⟩;omega
    simp [lower,h,not_lt.mpr h.le,hn]
  · by_cases hu : u=1
    · subst u;norm_num [lower,base,primitive,pair,w]
    · have hn : ¬primitive (u,u) := by
        intro H;apply hu;simpa [Nat.Coprime] using H.2.2
      simp [lower,base,hn,hu]
  · have hn : (u,b)≠(1,1) := by rintro ⟨⟩;omega
    simp [lower,h,not_lt.mpr h.le,hn,hs]

set_option maxHeartbeats 550000 in
theorem identity {d : ℝ} (hd : 0<d) : mark d 1-mass d/2=(∑' z,upper d z)-1/2 := by
  have l := slower hd
  have ls : Summable (fun z : ℕ × ℕ => lower d z.swap) := ((Equiv.prodComm ℕ ℕ).summable_iff).mpr l
  have eq := (Equiv.prodComm ℕ ℕ).tsum_eq (lower d)
  change (∑' z : ℕ × ℕ,lower d z.swap)=∑' z,lower d z at eq
  have diag : Summable (fun z : ℕ × ℕ => if z=(1,1) then (1:ℝ) else 0) :=
    summable_of_ne_finset_zero (s:={(1,1)}) (by intro z hz;simp_all)
  have b : (∑' z,base d z)=(∑' z : ℕ × ℕ,(lower d z+lower d z.swap+(if z=(1,1) then 1 else 0))) :=
    tsum_congr (base_split d)
  rw [base_sum,(l.add ls).tsum_add diag,l.tsum_add ls,eq,tsum_ite_eq] at b
  have m : (∑' z,term d z 1)=(∑' z,(lower d z+upper d z)) := tsum_congr (split d)
  rw [l.tsum_add (supper hd)] at m
  change mark d 1=_ at m
  linarith

#print axioms identity
end Arxiv.«2501.03234».ThetaHardyIdentityTriangles
