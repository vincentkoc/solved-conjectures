import Erdos478IntervalSignDiscrepancies

/-! Return to the literal natural factorials at the starts in a translated
interval. No index wraps modulo the observation prime. -/
namespace Erdos478.LocalSignWindows
open Finset FactorialSignWords
open scoped BigOperators Classical
variable (p : ℕ) [Fact p.Prime]

noncomputable def literalStarts (A L : ℕ) (S : Finset ℕ) (e : ℕ → ℤ) :=
  ((range L).filter (fun j ↦ ∀ i∈S,facSign p (A+j+i)=e i)).image (fun j ↦ A+j)

theorem mem_literalStarts (A L n : ℕ) (S : Finset ℕ) (e : ℕ → ℤ) :
    n∈literalStarts p A L S e ↔ A≤n ∧ n<A+L ∧ ∀ i∈S,facSign p (n+i)=e i := by
  constructor
  · rintro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨hj,m⟩ := mem_filter.mp hj
    have := mem_range.mp hj
    exact ⟨by omega,by omega,m⟩
  · rintro ⟨lo,hi,hit⟩
    have eq : A+(n-A)=n := by omega
    exact mem_image.mpr ⟨n-A,mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa only [eq] using hit⟩,eq⟩

theorem literal_count (A L h : ℕ) (S : Finset ℕ) (height : ∀ i∈S,i≤h) (fit : A+L+h≤p) (e : ℕ → ℤ) :
    (literalStarts p A L S e).card=countWindow p (A:ZMod p) L S e := by
  rw [literalStarts,card_image_of_injective _ (show Function.Injective (fun j : ℕ ↦ A+j) from fun _ _ h ↦ Nat.add_left_cancel h)]
  unfold countWindow
  congr 1
  apply filter_congr
  intro j hj
  have jl := mem_range.mp hj
  have eq (i : ℕ) (hi : i∈S) : (((A:ZMod p)+j)+i).val=A+j+i := by
    have := height i hi
    rw [←Nat.cast_add,←Nat.cast_add,ZMod.val_natCast_of_lt (by omega)]
  exact forall₂_congr (fun i hi ↦ by rw [eq i hi])

theorem growing_literal_windows (A L k : ℕ) (large : movingThreshold k≤p) (fit : A+L+k≤p)
    (long : p≤2^k*L) (S : Finset ℕ) (sub : S⊆range k) (e : ℕ → ℤ) (signs : ∀ i∈S,e i=1 ∨ e i= -1) :
    ((k+1:ℕ):ℤ)*|(2:ℤ)^S.card*(literalStarts p A L S e).card-L|≤L := by
  rw [literal_count p A L k S (fun i hi ↦ (mem_range.mp (sub hi)).le) fit]
  exact growing_cyclic_windows p k L large (by omega) long S sub _ e signs

end Erdos478.LocalSignWindows

#print axioms Erdos478.LocalSignWindows.literalStarts
#print axioms Erdos478.LocalSignWindows.mem_literalStarts
#print axioms Erdos478.LocalSignWindows.literal_count
#print axioms Erdos478.LocalSignWindows.growing_literal_windows
