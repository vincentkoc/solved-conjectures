import Green33ReflectedRowParity

/-! Elementary inverse-multiplier obstruction for two-level sum rows.
Only the size of the doubling kernel enters the proof. -/
namespace Green33SupportProfile
open Finset
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem off_row_count (S : Finset G) (c : G) (L : ℕ)
    (center : (reflectedRow S c).card=S.card)
    (off : ∀ z,z≠c → (reflectedRow S z).card=L) :
    S.card^2=S.card+(Fintype.card G-1)*L := by
  have h:=sum_erase_add (univ:Finset G) (fun z=>(reflectedRow S z).card) (mem_univ c)
  have eq : (∑ z∈(univ:Finset G).erase c,(reflectedRow S z).card)=∑ _z∈(univ:Finset G).erase c,L :=
    sum_congr rfl (fun z hz=>off z (mem_erase.mp hz).1)
  rw [eq,center,row_count_mass] at h
  simpa [card_erase_of_mem (mem_univ c),add_comm] using h.symm

theorem odd_rows_cover_doubles (S : Finset G) (c : G) (L : ℕ) (odd : L%2=1)
    (off : ∀ z,z≠c → (reflectedRow S z).card=L) : Fintype.card G-1≤S.card := by
  have cover : (univ:Finset G).erase c ⊆ S.image (fun x=>x+x) := by
    intro z hz
    have parity:=row_parity S z
    rw [off z (mem_erase.mp hz).1,odd] at parity
    have pos : 0<(doubleFiber S z).card := by omega
    obtain ⟨x,hx⟩:=card_pos.mp pos
    exact mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  simpa [card_erase_of_mem (mem_univ c)] using (card_le_card cover).trans card_image_le

theorem isolated_double (S : Finset G) (c : G) (L : ℕ) (even : L%2=0)
    (off : ∀ z,z≠c → (reflectedRow S z).card=L) (x : G) (hx : x∈S)
    (isolated : ∀ y∈S,y+y=x+x → y=x) : x+x=c := by
  by_contra ne
  have single : doubleFiber S (x+x)={x} := by
    ext y
    simp only [doubleFiber,mem_filter,mem_singleton]
    exact ⟨fun h=>isolated y h.1 h.2, fun e=>by subst y;exact ⟨hx,rfl⟩⟩
  have par:=row_parity S (x+x)
  rw [off _ ne,even,single,card_singleton] at par
  omega

theorem size_from_period (S : Finset G) (c : G) (L : ℕ) (h : G) (hn : h≠0) (hh : h+h=0)
    (kernel : ∀ x y:G,y+y=x+x → y=x ∨ y=x+h)
    (center : (reflectedRow S c).card=S.card) (even : L%2=0)
    (off : ∀ z,z≠c → (reflectedRow S z).card=L) : S.card≤L+1 := by
  let T:=S \ reflectedRow S (c+h)
  have nh (x:G) (hx:x∈T) : x+h∉S := by
    intro mem
    have rx: c-(x+h)∈S := (reflection_full S c center _).mp mem
    have id : c+h-x=c-(x+h) := by calc
      _ = (c-(x+h))+(h+h) := by abel
      _ = _ := by rw [hh,add_zero]
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,id.symm ▸ rx⟩)
  have iso (x:G) (hx:x∈T) (y:G) (hy:y∈S) (e:y+y=x+x) : y=x := by
    rcases kernel x y e with v|v
    · exact v
    · exact (nh x hx (v ▸ hy)).elim
  have fixed (x:G) (hx:x∈T) : x+x=c :=
    isolated_double S c L even off x (mem_sdiff.mp hx).1 (iso x hx)
  have small : T.card≤1 := card_le_one.mpr (fun x hx y hy=>
    iso y hy x (mem_sdiff.mp hx).1 ((fixed x hx).trans (fixed y hy).symm))
  have count := card_sdiff_add_card_eq_card (filter_subset (fun x=>c+h-x∈S) S)
  change T.card+(reflectedRow S (c+h)).card=S.card at count
  rw [off _ (by simpa using hn)] at count
  omega

#print axioms off_row_count
#print axioms odd_rows_cover_doubles
#print axioms isolated_double
#print axioms size_from_period
end Green33SupportProfile
