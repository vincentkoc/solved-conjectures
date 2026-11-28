import Erdos478SignaturePowers

/-! # A resultant certificate charged once per pair of distinct collisions -/
namespace Erdos478.PrimeSpacing
open Finset
open scoped Classical
noncomputable section

def signatureMass (p K S : ℕ) := ∑ c : Config K S,
  (signatureStarts p (c.1.val+1) (c.2.1.val+1) c.2.2.val).card

theorem signature_mass_dvd {p : ℕ} (hp : p.Prime) (K S : ℕ) :
    p^signatureMass p K S ∣ certificate K S := by
  unfold signatureMass certificate
  rw [←prod_pow_eq_pow_sum]
  apply prod_dvd_prod_of_dvd
  intro c _
  exact signature_power hp (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) _

private theorem oriented {F : Finset (ℕ×ℕ)} (u : F.powersetCard 2) :
    ∃ x∈F, ∃ y∈F, x≠y ∧ x.1≤y.1 ∧ u.val={x,y} := by
  obtain ⟨sub,card⟩ := mem_powersetCard.mp u.prop
  obtain ⟨x,y,ne,rep⟩ := card_eq_two.mp card
  have hxx : x∈F := sub (by simp [rep])
  have hyy : y∈F := sub (by simp [rep])
  by_cases h : x.1≤y.1
  · exact ⟨x,hxx,y,hyy,ne,h,rep⟩
  · exact ⟨y,hyy,x,hxx,ne.symm,by omega,rep.trans (pair_comm ..)⟩

private abbrev Witness (p K S : ℕ) := (c : Config K S) ×
  signatureStarts p (c.1.val+1) (c.2.1.val+1) c.2.2.val

private def decode {p K S : ℕ} (w : Witness p K S) : Finset (ℕ×ℕ) :=
  {(w.2.val,w.1.1.val+1),(w.2.val+w.1.2.2.val,w.1.2.1.val+1)}

/-- The admissible collision pairs can be drawn from any finite collection
whose lengths and diameter of starting indices meet the specified cutoffs. -/
theorem second_moment_le {p K S : ℕ} (F : Finset (ℕ×ℕ))
    (valid : ∀ x∈F, Collision p x.1 x.2 ∧ x.2≤K)
    (diam : ∀ x∈F, ∀ y∈F, y.1-x.1≤S) :
    F.card.choose 2≤signatureMass p K S := by
  choose x hx y hy ne le rep using (oriented (F:=F))
  have xvalid u := valid _ (hx u)
  have yvalid u := valid _ (hy u)
  let cfg (u : F.powersetCard 2) : Config K S :=
    (⟨(x u).2-1,by have := (xvalid u).1.2.1;have := (xvalid u).2;omega⟩,
     ⟨(y u).2-1,by have := (yvalid u).1.2.1;have := (yvalid u).2;omega⟩,
     ⟨(y u).1-(x u).1,by have := diam _ (hx u) _ (hy u);omega⟩)
  have first u : (cfg u).1.val+1=(x u).2 := by dsimp [cfg];have := (xvalid u).1.2.1;omega
  have second u : (cfg u).2.1.val+1=(y u).2 := by dsimp [cfg];have := (yvalid u).1.2.1;omega
  have offset u : (x u).1+(cfg u).2.2.val=(y u).1 := by dsimp [cfg];have := le u;omega
  let code (u : F.powersetCard 2) : Witness p K S := ⟨cfg u,⟨(x u).1,by
    apply mem_filter.mpr
    rw [first,second,offset]
    exact ⟨mem_range.mpr (by have := (xvalid u).1.2.2.1;omega),(xvalid u).1,(yvalid u).1,by simpa using ne u⟩⟩⟩
  have left (u : F.powersetCard 2) : decode (code u)=u.val := by
    dsimp only [decode,code]
    rw [first,second,offset,rep]
  have inj : Function.Injective code := fun u v eq => Subtype.ext <|
    (left u).symm.trans ((congrArg decode eq).trans (left v))
  have bound := Fintype.card_le_of_injective code inj
  simpa only [Fintype.card_coe,card_powersetCard,Fintype.card_sigma,signatureMass,Witness] using bound

theorem second_moment_dvd {p K S : ℕ} (hp : p.Prime) (F : Finset (ℕ×ℕ))
    (valid : ∀ x∈F, Collision p x.1 x.2 ∧ x.2≤K)
    (diam : ∀ x∈F, ∀ y∈F, y.1-x.1≤S) :
    p^(F.card.choose 2) ∣ certificate K S :=
  (pow_dvd_pow p (second_moment_le F valid diam)).trans (signature_mass_dvd hp K S)

#print axioms signatureMass
#print axioms signature_mass_dvd
#print axioms second_moment_le
#print axioms second_moment_dvd
end
end Erdos478.PrimeSpacing
