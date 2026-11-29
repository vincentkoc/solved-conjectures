import Erdos722TwoIndexFlagSteps

/-! # A path of binary-index steps through all local flag profiles -/
namespace Erdos722.EditSpectrum
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings PathTransport MaximalMotions RigidityDistance
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

private def enumerate (S : Finset (Block d)) : S ≃ Fin S.card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe S)

def profile (S : Finset (Block d)) (n : ℕ) (B : Block d) : Fin 7 :=
  if h : B∈S then ⟨min 6 (n-6*(enumerate S ⟨B,h⟩).val),by omega⟩ else 0

theorem first_profile (S : Finset (Block d)) : profile S 0=fun _ => 0 := by
  funext B
  by_cases h : B∈S <;> apply Fin.ext <;> simp [profile,h]

theorem last_profile (S : Finset (Block d)) (B : Block d) (mem : B∈S) :
    profile S (6*S.card) B=6 := by
  have ht := (enumerate S ⟨B,mem⟩).isLt
  apply Fin.ext
  simp only [profile,dif_pos mem]
  change min 6 _=6
  omega

theorem flagged_congr_on (g : Gauge d) (u : BlockOffsets (cubeRule d)) (S : Finset (Block d))
    (f h : Block d → Fin 7) (eq : ∀ B∈S,f B=h B) : flagged g u S f=flagged g u S h := by
  funext B
  by_cases hb : B∈S
  · simp [flagged,interpolate,hb,eq B hb]
  · simp [flagged,interpolate,hb]

theorem profile_step {hd : 3≤d} (g : Gauge d) (u : BlockOffsets (cubeRule d))
    (S : Finset (Block d)) (o : Cube d) (clear : ∀ B∈S,o∉B.val) {n : ℕ} (hn : n<6*S.card) :
    ∃ m : ℕ,1≤m ∧ m≤2 ∧ Nat.card (motionGroup hd (flagged g u S (profile S (n+1))))=
      m*Nat.card (motionGroup hd (flagged g u S (profile S n))) := by
  let z : Fin S.card := ⟨n/6,by omega⟩
  let w := (enumerate S).symm z
  let i : Fin 6 := ⟨n%6,by omega⟩
  have ew : (enumerate S w).val=n/6 := congrArg Fin.val ((enumerate S).apply_symm_apply z)
  apply index_step g u S o clear w.prop i
  · apply Fin.ext
    simp only [profile,dif_pos w.prop,Fin.val_castSucc]
    change min 6 (n-6*(enumerate S w).val)=n%6
    rw [ew]
    omega
  · apply Fin.ext
    simp only [profile,dif_pos w.prop,Fin.val_succ]
    change min 6 (n+1-6*(enumerate S w).val)=n%6+1
    rw [ew]
    omega
  · intro C ne
    by_cases hc : C∈S
    · have diff : (enumerate S ⟨C,hc⟩).val≠n/6 := by
        rw [←ew]
        exact fun eq => ne (congrArg Subtype.val ((enumerate S).injective (Fin.ext eq)))
      apply Fin.ext
      simp only [profile,dif_pos hc]
      omega
    · simp [profile,hc]

#print axioms profile_step
end
end Erdos722.EditSpectrum
