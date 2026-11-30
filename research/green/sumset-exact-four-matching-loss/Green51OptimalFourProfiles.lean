import Green51StarCompletionChecks
import Green51PairCompletionChecks
import Green51FourMatchingWitnesses

/-! # The sharp score and its four possible sorted profiles -/

open scoped Pointwise

open Green51MatchingParityExtremum
namespace Green51ExactFourMatchingLoss

theorem sorted_exact {a b c d : Mask} (ok : admissible a b c d=true)
    (ab : key a≤ key b) (bc : key b≤ key c) (cd : key c≤ key d) :
    target a b c ≤ (cost a).toNat+(cost b).toNat+(cost c).toNat+(cost d).toNat := by
  by_contra! low
  have maxT : target a b c≤19 := by unfold target;split <;> decide
  have total : (cost a).toNat+(cost b).toNat+(cost c).toNat+(cost d).toNat≤18 := by omega
  obtain ⟨ap,bp,cp⟩ := catalogue_inputs ab bc cd total
  have pass : passes a=true := (List.mem_append.mp ap).elim (stars_pass a) (pairs_pass a)
  have check := List.all_eq_true.mp pass b bp
  have room : (cost a).toNat+3*(cost b).toNat≤18 := by
    have hb := key_mono bc
    have hc := key_mono cd
    omega
  simp only [ab,room,and_self,if_true] at check
  exact (not_le.mpr low) (test_impossible ok ab bc cd (List.all_eq_true.mp check c cp))

theorem score_profiles {a b c d : Mask} (ok : admissible a b c d=true)
    (ab : key a≤ key b) (bc : key b≤ key c) (cd : key c≤ key d) :
    18 ≤ (cost a).toNat+(cost b).toNat+(cost c).toNat+(cost d).toNat ∧
    ((cost a).toNat+(cost b).toNat+(cost c).toNat+(cost d).toNat=18 →
      ∃ i : Fin 4,![(cost a).toNat,(cost b).toNat,(cost c).toNat,(cost d).toNat]=profile i) := by
  have h := sorted_exact ok ab bc cd
  unfold target at h
  constructor
  · split at h <;> omega
  intro eq
  split at h
  · rename_i pass
    simp only [optimalPrefix,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at pass
    obtain ⟨x,p⟩ := pass
    rcases p with (⟨y,z|z⟩|⟨y,z⟩)|⟨y,z⟩
    · have e : (cost d).toNat=18 := by omega
      exact ⟨0,by rw [x,y,z,e];rfl⟩
    · have e : (cost d).toNat=12 := by omega
      exact ⟨1,by rw [x,y,z,e];rfl⟩
    · have e : (cost d).toNat=12 := by omega
      exact ⟨2,by rw [x,y,z,e];rfl⟩
    · have e : (cost d).toNat=6 := by omega
      exact ⟨3,by rw [x,y,z,e];rfl⟩
  · omega

end Green51ExactFourMatchingLoss

#print axioms Green51ExactFourMatchingLoss.sorted_exact
#print axioms Green51ExactFourMatchingLoss.score_profiles
