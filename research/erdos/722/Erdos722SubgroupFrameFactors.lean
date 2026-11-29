import Erdos722SlopeProfileMultiplicity

/-! # Exact integer cancellations in the Steiner subgroup profile count -/

namespace Erdos722.SlopeLimit
open Module SlopeCensus
noncomputable section

theorem gauss_times_basis (d k : ℕ) : gauss d k*basisCount k=frameCount d k := by
  have fibre (W : Grass (Plane d) (finrank F (Plane k))) :
      Nat.card {f : Frame (Plane k) (Plane d) // frameRange f=W}=basisCount k := by
    rw [Nat.card_congr (rangeFibre W),frame_card_all,W.2]
    simp [Plane,basisCount]
  have eq := uniform_fibres (frameRange (U:=Plane k) (V:=Plane d)) (basisCount k) fibre
  simpa only [frame_card_all,grass_card,Plane,finrank_fin_fun] using eq.symm

theorem relations_times_basis (a b c h : ℕ) :
    relationCount a b c h*basisCount h=frameCount a h*(frameCount b h*frameCount c h) := by
  have eq := chosen_frame_count (U:=Plane h) (V:=Three (Plane a) (Plane b) (Plane c)) Transverse
  rw [Nat.card_congr threeFrames,Nat.card_prod,Nat.card_prod,frame_card_all,frame_card_all,frame_card_all] at eq
  simp only [show finrank F (Plane h)=h from finrank_fin_fun F,transverse_card] at eq
  simpa only [Plane,finrank_fin_fun] using eq.symm

theorem strata_times_bases (n a b c h : ℕ) :
    stratumCount n a b c h*(basisCount a*(basisCount b*basisCount c)) =
      relationCount a b c h*frameCount n (a+b+c-h) := by
  have eq := forget_bases_count (A:=Plane a) (B:=Plane b) (C:=Plane c) (V:=Plane n) h
  rw [Nat.card_congr (framedRelations h),relationMaps_card] at eq
  simp only [triple_card] at eq
  simpa only [Plane,finrank_fin_fun] using eq.symm

/-- The five basis factors that turn a labelled profile count into counts of frames. -/
theorem multiplicity_times_bases (d k a b c h : ℕ) :
    SlopeCensus.multiplicity d (k,a,b,c,h) *
      (basisCount k*(basisCount h*(basisCount a*(basisCount b*basisCount c)))) =
    frameCount d k*(frameCount a h*(frameCount b h*frameCount c h))*
      frameCount (d-k) (a+b+c-h) := by
  unfold SlopeCensus.multiplicity
  calc
    _ = (gauss d k*basisCount k)*((stratumCount (d-k) a b c h*
      (basisCount a*(basisCount b*basisCount c)))*basisCount h) := by ring
    _ = _ := by
      rw [gauss_times_basis,strata_times_bases,show
        relationCount a b c h*frameCount (d-k) (a+b+c-h)*basisCount h =
        (relationCount a b c h*basisCount h)*frameCount (d-k) (a+b+c-h) by ring,relations_times_basis]
      ring

#print axioms multiplicity_times_bases

#print axioms strata_times_bases
end
end Erdos722.SlopeLimit