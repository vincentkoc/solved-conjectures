import Green51FrameObstructions
import Green51FourSpaceMasks
import Green51ZeroSumSubsetCounts

/-! # Computing subset sums of labelled points by binary masks -/

open Finset Green50Downsets Green51PerfectColumns Green51FrameObstructions Green51FourSpace
open scoped Classical
namespace Green51SixteenSites
local notation "V" => Cube 11
def sites (rs : List ℕ) : Finset V := (rs.map (decode 11)).toFinset

theorem entry {a : List ℕ} {y : V} : y∈sites a ↔ ∃v∈a,decode 11 v=y := by
  simp [sites]
private theorem sum_sites (a : List ℕ) (nd : (a.map (decode 11)).Nodup) :
    decode 11 (paritySum a)=syndrome (sites a) := by
  induction a with
  | nil => simp [sites,syndrome,paritySum,decode_zero]
  | cons x l ih =>
    have h := List.nodup_cons.mp nd
    have out : decode 11 x∉sites l := by simpa [sites] using h.1
    have ins : sites (x::l)=insert (decode 11 x) (sites l) := by simp [sites]
    rw [paritySum,decode_xor,ih h.2,ins]
    simp only [syndrome,sum_insert out]
private theorem below (a : List ℕ) (low : ∀v∈a,v<2^11) : paritySum a<2^11 := by
  induction a with
  | nil => decide
  | cons x l ih =>
    exact Nat.xor_lt_two_pow (low x List.mem_cons_self) (ih fun v hv => low v (List.mem_cons_of_mem _ hv))

theorem sum_entries (a : List ℕ) (nd : (a.map (decode 11)).Nodup) (low : ∀v∈a,v<2^11)
    (j : ℕ) (y : V) : (∃S⊆sites a,S.card=j ∧ syndrome S=y) ↔
      encode y∈(a.sublistsLen j).map paritySum := by
  classical
  constructor
  · rintro ⟨S,sub,c,eq⟩
    let l := a.filter (fun v => decode 11 v∈S)
    have inc : l.Sublist a := List.filter_sublist
    have n := (inc.map (decode 11)).nodup nd
    have hit : sites l=S := by
      ext x
      rw [entry]
      constructor
      · rintro ⟨v,h,rfl⟩
        exact (List.mem_filter.mp h).2 |> of_decide_eq_true
      · intro hx
        obtain ⟨v,hv,rfl⟩ := entry.mp (sub hx)
        exact ⟨v,List.mem_filter.mpr ⟨hv,decide_eq_true hx⟩,rfl⟩
    have size : l.length=j := by
      have z : (sites l).card=l.length := (List.toFinset_card_of_nodup n).trans (List.length_map ..)
      rw [hit,c] at z;exact z.symm
    have val := (sum_sites l n).trans ((congrArg syndrome hit).trans eq)
    have limit := below l (fun v hv => low v (inc.subset hv))
    exact List.mem_map.mpr ⟨l,List.mem_sublistsLen.mpr ⟨inc,size⟩,
       (encode_decode limit).symm.trans (congrArg encode val)⟩
  · rintro hit
    obtain ⟨l,hl,eq⟩ := List.mem_map.mp hit
    obtain ⟨inc,size⟩ := List.mem_sublistsLen.mp hl
    have n := (inc.map (decode 11)).nodup nd
    refine ⟨sites l,?_,(List.toFinset_card_of_nodup n).trans ((List.length_map ..).trans size),?_⟩
    · intro u hu
      obtain ⟨v,hv,rfl⟩ := entry.mp hu
      exact entry.mpr ⟨v,inc.subset hv,rfl⟩
    · exact (sum_sites l n).symm.trans ((congrArg (decode 11) eq).trans (decode_encode y))
end Green51SixteenSites
#print axioms Green51SixteenSites.sum_entries
