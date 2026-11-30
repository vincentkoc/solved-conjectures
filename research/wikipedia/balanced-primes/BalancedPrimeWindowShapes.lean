import BalancedPrimeWindowEndpoints

/-! # Counting balanced shapes of bounded diameter -/

open Finset
namespace BalancedPrimes.WindowCount

abbrev Shape (k H : ℕ) := Fin (2*k+1) → Fin (H+1)

def value {k H : ℕ} (w : Shape k H) (i : ℕ) : ℤ :=
  if hi : i<2*k+1 then ((w ⟨i,hi⟩).val:ℤ) else 0

open scoped Classical in
noncomputable def shapes (k H : ℕ) : Finset (Shape k H) :=
  univ.filter fun w => value w 0=0 ∧ balance k (value w)

def interior {k H : ℕ} (w : Shape k H) (i : Fin (2*k-1)) : Fin (H+1) :=
  w ⟨i.val+1,by have := i.isLt; omega⟩

theorem shape_count {k : ℕ} (hk : 0<k) (H : ℕ) : (shapes k H).card ≤ (H+1)^(2*k-1) := by
  classical
  have inj : Set.InjOn (interior (k:=k) (H:=H)) (shapes k H : Set (Shape k H)) := by
    intro u hu v hv same
    have ⟨zu,bu⟩ := (mem_filter.mp hu).2
    have ⟨zv,bv⟩ := (mem_filter.mp hv).2
    have pref (i : ℕ) (hi : i<2*k) : value u i = value v i := by
      cases i with
      | zero => exact zu.trans zv.symm
      | succ i =>
        have h : i<2*k-1 := by omega
        have e := congrFun same (⟨i,h⟩ : Fin (2*k-1))
        simpa [interior,value,show i+1<2*k+1 by omega] using congrArg (fun t : Fin (H+1) => (t.val:ℤ)) e
    have endp := endpoint_forced hk bu bv pref
    funext i
    have h : value u i.val = value v i.val := by
      by_cases b : i.val<2*k
      · exact pref _ b
      · have e : i.val=2*k := by have := i.isLt; omega
        simpa only [e] using endp
    simp only [value,dif_pos i.isLt] at h
    apply Fin.ext
    exact_mod_cast h
  have sz := card_le_card_of_injOn (s:=shapes k H)
    (t:=(univ:Finset (Fin (2*k-1) → Fin (H+1)))) interior (fun _ _ => mem_univ _) inj
  simpa using sz

end BalancedPrimes.WindowCount

#print axioms BalancedPrimes.WindowCount.shape_count
