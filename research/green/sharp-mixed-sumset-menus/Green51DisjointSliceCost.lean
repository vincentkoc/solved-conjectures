import Green51HypergeometricAtomLaw
import Green51AdaptiveSplitCounting

/-! # The cost of drawing two disjoint subsamples -/

open scoped Pointwise

open Finset Green51BalancedOmissions Green51CrossSumProfiles
namespace Green51SharpMixedMenus
open scoped Classical

theorem disjoint_probability {N m t : ℕ} (room : m≤N) (fit : t≤N) (tp : 0<t) :
    1-(m:ℝ)*t/N ≤ ((N-m).choose t:ℝ)/(N.choose t:ℝ) := by
  let E := range N
  let X := range m
  let Ω := ↥(E.powersetCard t)
  let w (A : Ω) := (A.val∩X).card
  have non : (E.powersetCard t).Nonempty := by
    rw [←card_pos,card_powersetCard];simpa [E] using Nat.choose_pos fit
  letI : Nonempty Ω := non.to_subtype
  have mom := intersection_moment (E:=E) (X:=X) (range_mono room) (by simpa [E] using fit) 1 tp
  have mean : finite_mean (fun A : Ω => (w A:ℝ))=(m:ℝ)*t/N := by
    simpa [w,E,X] using mom
  have atom0 := marginal_exact (E:=E) (X:=X) (b:=t) (j:=0) (range_mono room) (Nat.zero_le t)
  let p (A : Ω) : ℝ := if w A=0 then 1 else 0
  have pmean : finite_mean p=((N-m).choose t:ℝ)/(N.choose t:ℝ) := by
    simpa [event_mean,p,w,atom,E,X] using atom0
  have point (A : Ω) : (1:ℝ)≤p A+(w A:ℝ) := by
    by_cases h : w A=0
    · simp [p,h]
    · have ge : 1≤w A := Nat.one_le_iff_ne_zero.mpr h
      simpa [p,h] using (show (1:ℝ)≤w A by exact_mod_cast ge)
  have h := finite_mean_mono point
  rw [finite_mean_const] at h
  have sum : finite_mean (fun A : Ω => p A+(w A:ℝ))=finite_mean p+finite_mean (fun A : Ω => (w A:ℝ)) := by
    simp [finite_mean,sum_add_distrib,add_div]
  rw [sum,pmean,mean] at h
  linarith

theorem half_disjoint {N m t : ℕ} (room : m≤N) (fit : t≤N) (tp : 0<t) (budget : 2*m*t≤N) :
    (N.choose t:ℝ)≤2*((N-m).choose t:ℝ) := by
  have np : (0:ℝ)<N := by exact_mod_cast tp.trans_le fit
  have load : (m:ℝ)*t/N≤1/2 := by
    apply (div_le_iff₀ np).mpr
    have h : 2*(m:ℝ)*t≤N := by exact_mod_cast budget
    linarith
  have h := disjoint_probability room fit tp
  have denom : (0:ℝ)<N.choose t := by exact_mod_cast Nat.choose_pos fit
  have v : 1/2≤((N-m).choose t:ℝ)/(N.choose t:ℝ) := by linarith
  linarith only [(le_div_iff₀ denom).mp v]

theorem split_fraction {V : Type*} [DecidableEq V] (E : Finset V) {b m : ℕ}
    (small : m<b) (room : b≤E.card) (budget : 2*m*(b-m)≤E.card)
    (F : Finset (Finset V)) (valid : F⊆E.powersetCard b) (D : Finset V→Finset (Finset V))
    (hit : ∀ P∈E.powersetCard m,∀ B∈F,P⊆B → B\P∈D P)
    {δ : ℝ} (dp : 0≤δ) (bound : ∀ P∈E.powersetCard m,((D P).card:ℝ)≤δ*(E.card.choose (b-m):ℝ)) :
    (F.card:ℝ)/(E.card.choose b:ℝ)≤2*δ := by
  have first := split_bound E small.le F valid D hit bound
  have ratio := half_disjoint (small.le.trans room) ((Nat.sub_le b m).trans room) (by omega : 0<b-m) budget
  have eq : (E.card.choose b:ℝ)*(b.choose m:ℝ)=
      (E.card.choose m:ℝ)*((E.card-m).choose (b-m):ℝ) := by exact_mod_cast Nat.choose_mul (n:=E.card) small.le
  have bp : (0:ℝ)<E.card.choose b := by exact_mod_cast Nat.choose_pos room
  have mp : (0:ℝ)<b.choose m := by exact_mod_cast Nat.choose_pos small.le
  apply (div_le_iff₀ bp).mpr
  apply le_of_mul_le_mul_right (a:=(b.choose m:ℝ)) _ mp
  calc (F.card:ℝ)*(b.choose m:ℝ) ≤ _ := first
       _ ≤ (E.card.choose m:ℝ)*(δ*(2*((E.card-m).choose (b-m):ℝ))) := by gcongr
       _ = (2*δ*(E.card.choose b:ℝ))*(b.choose m:ℝ) := by rw [mul_assoc (2*δ),eq];ring

end Green51SharpMixedMenus

#print axioms Green51SharpMixedMenus.disjoint_probability
#print axioms Green51SharpMixedMenus.half_disjoint
#print axioms Green51SharpMixedMenus.split_fraction
