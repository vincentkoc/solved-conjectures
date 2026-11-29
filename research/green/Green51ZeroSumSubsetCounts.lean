import Green51SeventeenSpectrum

/-! # Physical zero-sum subsets and relation-word multiplicities -/
open Finset Green50Downsets Green50Sharp Green51PerfectColumns Green51ShortenedColumns
open Green51ShortenedProfiles
namespace Green51SixteenPhysical
local notation "V" => Cube 11
local notation "F" => ZMod 2

def subsets (A : Finset V) (j : ℕ) := (A.powersetCard j).filter (fun T => syndrome T=0)

theorem subsets_count (A : Finset V) (P : Cube A.card →ₗ[F] F×V)
    (eval : ∀z,P z=(((supp z).card:F),syndrome (selected A z))) {j : ℕ} (even : 2∣j) :
    (subsets A j).card=Green51ShortenedProfiles.multiplicity P.ker j := by
  classical
  symm
  apply Finset.card_bij (fun z _ => selected A z.val)
  · intro z hz
    have cnt := (mem_filter.mp hz).2
    have zero := congrArg Prod.snd ((eval z.val).symm.trans z.property)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨selected_sub ..,(selected_card ..).trans cnt⟩,zero⟩
  · intro a _ b _ eq
    exact Subtype.ext (selected_injective A eq)
  · intro T ht
    obtain ⟨mem,z⟩ := mem_filter.mp ht
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp mem
    obtain ⟨w,eq⟩ := selected_onto A sub
    have cnt : (supp w).card=j := (selected_card A w).symm.trans ((congrArg card eq).trans sz)
    have inCode : P w=0 := by
      rw [eval,cnt,eq,z,(ZMod.natCast_eq_zero_iff ..).mpr even]
      rfl
    exact ⟨⟨w,inCode⟩,mem_filter.mpr ⟨mem_univ _,cnt⟩,eq⟩

end Green51SixteenPhysical
#print axioms Green51SixteenPhysical.subsets_count
