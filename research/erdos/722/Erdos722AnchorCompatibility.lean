import Erdos722PartialSublineInterpolation
import Erdos722PrimeDegreeEmbeddings

/-! The ambient field-size condition and compatibility of the prescribed
coordinates are independent. A compatible restriction extends in exactly
the degree of the source over its coordinate field. -/
namespace Erdos722.SublineInterpolation
open scoped Classical
open OnePoint Matrix SublineEmbeddings SublinePencils
variable {K L : Type*} [Field K] [Field L] [Fintype K] [Fintype L]

theorem rank_dvd_of_size_power (S : Subfield K) (c : S →+* L) (r : ℕ)
    (power : Fintype.card L=(Fintype.card K)^r) :
    letI : Algebra S L := c.toAlgebra
    Module.finrank S K∣Module.finrank S L := by
  classical
  let : Algebra S L := c.toAlgebra
  let : Fintype S := Fintype.ofFinite S
  refine ⟨r,Nat.pow_right_injective (Fintype.one_lt_card (α:=S)) ?_⟩
  dsimp only
  rw [←Module.card_eq_pow_finrank (K:=S) (V:=L),power,Module.card_eq_pow_finrank (K:=S) (V:=K),pow_mul]

variable [DecidableEq K] [DecidableEq L]
theorem consistent_count
    (E G : Subfield K) (F H : Subfield L) [Fintype E] [Fintype G] [Fintype F] [Fintype H]
    (ep : E≠⊤) (gp : G≠⊤) (ec : 2<Fintype.card E) (gc : 2<Fintype.card G)
    (ef : Nat.card E=Nat.card F) (gh : Nat.card G=Nat.card H) {t s : OnePoint K} (ts : t≠s)
    (a : GL (Fin 2) K) (b : GL (Fin 2) L) (A : Set K) (y : K → L) (r : ℕ)
    (power : Fintype.card L=(Fintype.card K)^r) :
    Nat.card (solutions E G F H t s a b A y)=
      if ∃ c : Subfield.closure A →+* L,matchesAnchors A y c then Module.finrank (Subfield.closure A) K else 0 := by
  classical
  split
  · rename_i yes
    obtain ⟨c,hc⟩ := yes
    rw [prescribed_chart_count E G F H ep gp ec gc ef gh ts a b A y hc,
      if_pos (rank_dvd_of_size_power (Subfield.closure A) c r power)]
  · rename_i no
    obtain ⟨v⟩ := solution_parameters E G F H ep gp ec gc ef gh ts a b A y
    have := no_anchor_restriction A y no
    rw [←Nat.card_congr v,Nat.card_of_isEmpty]

#print axioms rank_dvd_of_size_power
#print axioms consistent_count
end Erdos722.SublineInterpolation
