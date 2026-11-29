import HosoyaSignedGcdMass

/-! One lower bound works for all forward translations of the prescribed family. -/
namespace Arxiv.«2211.10788».SignedPrimeGcd
open Finset Filter Topology SignedPrimeTails JointPrimeGcd CunninghamChain.PrimeSeedSieve
open scoped Classical
noncomputable section

def signedShifts (F : Finset SignedPrimeGcd.Test) := insert (0:ℤ) (F.image SignedPrimeGcd.Test.c)

theorem translated_shift_card (F : Finset SignedPrimeGcd.Test) (M : ℕ) :
    (shifts (family F M)).card ≤ (signedShifts F).card := by
  have eq : shifts (family F M) = (signedShifts F).image (translatedSeed M) := by
    simp only [shifts,family,signedShifts,Finset.image_insert,Finset.image_image,Function.comp_def,
      translate,translatedSeed,Int.zero_emod,Int.toNat_zero]
  exact eq ▸ card_image_le

private theorem complexities (F : Finset SignedPrimeGcd.Test) (M : ℕ) :
    (shifts (family F M)).card ≤ F.card+1 ∧ weight (family F M) ≤ F.card*(F.sup SignedPrimeGcd.Test.d+1) := by
  let G := family F M
  have sz : G.card ≤ F.card := card_image_le
  refine ⟨?_,?_⟩
  · exact (card_insert_le ..).trans (Nat.add_le_add_right ((card_image_le).trans sz) _)
  · have up : ∀ t∈G,t.d+1 ≤ F.sup SignedPrimeGcd.Test.d+1 := by
      intro t ht
      obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
      exact Nat.add_le_add_right (le_sup (f:=SignedPrimeGcd.Test.d) hs) _
    change ∑ t∈G,(t.d+1) ≤ _
    exact (sum_le_sum up).trans (by simpa using Nat.mul_le_mul_right (F.sup SignedPrimeGcd.Test.d+1) sz)

theorem translated_gap (bv : BombieriVinogradov) (F : Finset SignedPrimeGcd.Test) (ok : SignedPrimeGcd.good F)
    {A : ℕ} (ap : 0<A) (ret : A∣Nat.fib A) (cover : ∀ q : ℕ,q.Prime → q≤(signedShifts F).card → q∣A)
    (pad : ∀ t∈F,t.k^2∣A) (w : (SignedPrimeGcd.localUnits F A).Nonempty) :
    ∃ η : ℝ, 0<η ∧ ∀ {M : ℕ},0<M → M∣Nat.fib M → A∣M → η≤JointPrimeGcd.mass (family F M) := by
  let E := (F.card+1)^2
  let W := F.card*(F.sup SignedPrimeGcd.Test.d+1)
  let T := (range (E+1)).product (range (W+1))
  have ne : T.Nonempty := ⟨(0,0),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩⟩
  choose η pos lower using fun i : ℕ×ℕ => uniform_joint_gap bv ap ret i.1 i.2
  refine ⟨T.inf' ne η,(lt_inf'_iff ne).mpr (fun i _ => pos i),?_⟩
  intro M mp mr am
  let G := family F M
  let i := ((shifts G).card^2,weight G)
  obtain ⟨sc,wc⟩ := complexities F M
  have ei : i.1≤E := Nat.pow_le_pow_left sc 2
  have wi : i.2≤W := wc
  have hi : i∈T := mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  apply (inf'_le η hi).trans
  apply lower i G (family_good ok M) rfl rfl (fun q qp l => cover q qp (l.trans (translated_shift_card F M)))
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    exact pad s hs
  · obtain ⟨a,ha⟩ := w
    have h := mem_filter.mp ha
    exact ⟨a,mem_filter.mpr ⟨h.1,(local_translate F mp mr am a).mp h.2⟩⟩

theorem local_positive (bv : BombieriVinogradov) (F : Finset SignedPrimeGcd.Test) (ok : SignedPrimeGcd.good F)
    {A : ℕ} (ap : 0<A) (ret : A∣Nat.fib A) (cover : ∀ q : ℕ,q.Prime → q≤(signedShifts F).card → q∣A)
    (pad : ∀ t∈F,t.k^2∣A) (w : (SignedPrimeGcd.localUnits F A).Nonempty) : 0 < SignedPrimeGcd.mass F := by
  obtain ⟨η,pos,gap⟩ := translated_gap bv F ok ap ret cover pad w
  obtain ⟨K,err⟩ := (family_error bv F ok (half_pos pos)).exists
  let M := approximation F K A
  let G := family F M
  obtain ⟨mp,mr,am,pads,small⟩ := approximation_spec F ok K ap
  have lower := gap mp mr am
  have lim := (SignedPrimeGcd.mass_limit bv F ok).add (tendsto_const_nhds (x:=η/2))
  have upper : JointPrimeGcd.mass G ≤ SignedPrimeGcd.mass F+η/2 := by
    apply le_of_tendsto_of_tendsto (JointPrimeGcd.mass_limit bv G (family_good ok M)) lim
    filter_upwards [err] with x hx
    have sub : JointPrimeGcd.seeds G x⊆SignedPrimeGcd.localSeeds F M x := by
      intro p hp
      obtain ⟨px,hit⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨px,(local_translate F mp mr dvd_rfl p).mpr (JointPrimeGcd.local_of_hit ?_ hit)⟩
      intro t ht
      obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
      exact (dvd_pow_self s.k (by decide : 2≠0)).trans (pads s hs)
    have cnt := div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ).mpr (card_le_card sub)) (show 0≤(x.primeCounting:ℝ) by positivity)
    have close := (clip_distance F ok x pads small).trans_lt hx
    rw [Real.dist_eq] at close
    have left := (abs_lt.mp close).1
    change JointPrimeGcd.frequency G x ≤ SignedPrimeGcd.frequency F x+η/2
    change JointPrimeGcd.frequency G x ≤ _ at cnt
    linarith only [left,cnt]
  linarith only [pos,lower,upper]

#print axioms translated_gap
#print axioms local_positive
end
end Arxiv.«2211.10788».SignedPrimeGcd
