import EmirpOrientationDigits

/-! Fixed-width digit reversal identifies residue classes with leading decimal blocks. -/
namespace Emirp.Orientation

def flip (k n : ℕ) := Nat.ofDigits 10 (Nat.digitsAppend 10 k n).reverse

private theorem flip_digits {k n : ℕ} (hn : n < 10^k) :
    Nat.digitsAppend 10 k (flip k n)=(Nat.digitsAppend 10 k n).reverse := by
  apply (Nat.setInvOn_digitsAppend_ofDigits (by decide : 1 < 10) k).1
  exact ⟨by simp [Nat.length_digitsAppend (by decide : 1<10) k hn],
    fun j hj => Nat.lt_of_mem_digitsAppend (by decide : 1<10) k j (List.mem_reverse.mp hj)⟩

theorem flip_bound {k n : ℕ} (hn : n < 10^k) : flip k n < 10^k := by
  apply Nat.mapsTo_ofDigits (by decide : 1<10) k
  exact ⟨by simp [Nat.length_digitsAppend (by decide : 1<10) k hn],
    fun j hj => Nat.lt_of_mem_digitsAppend (by decide : 1<10) k j (List.mem_reverse.mp hj)⟩

theorem flip_flip {k n : ℕ} (hn : n < 10^k) : flip k (flip k n)=n := by
  unfold flip
  rw [show Nat.digitsAppend 10 k (Nat.ofDigits 10 (Nat.digitsAppend 10 k n).reverse)=_ from flip_digits hn,
    List.reverse_reverse]
  exact (Nat.setInvOn_digitsAppend_ofDigits (by decide : 1<10) k).2 hn

theorem reverse_prefix {n j h : ℕ} (len : ((10:ℕ).digits n).length=j+h) :
    reverse10 n / 10^h=flip j (n%10^j) := by
  let L := (10:ℕ).digits n
  have small : ∀ x∈L,x<10 := fun _ hx => Nat.digits_lt_base (by decide : 1<10) hx
  have get : Nat.digitsAppend 10 j (n%10^j)=L.take j := by
    rw [Nat.self_mod_pow_eq_ofDigits_take j n (by decide : 2≤10)]
    apply (Nat.setInvOn_digitsAppend_ofDigits (by decide : 1<10) j).1
    exact ⟨by simp [len],fun x hx => small x (List.mem_of_mem_take hx)⟩
  change Nat.ofDigits 10 L.reverse / 10^h=Nat.ofDigits 10 (Nat.digitsAppend 10 j (n%10^j)).reverse
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop h (by decide : 0<10) L.reverse (fun x hx => small x (List.mem_reverse.mp hx)),
    List.drop_reverse,get]
  change L.length=j+h at len
  rw [len,Nat.add_sub_cancel]

theorem prefix_cell {n j h v : ℕ} (len : ((10:ℕ).digits n).length=j+h) (bound : v < 10^j) :
    reverse10 n/10^h=v ↔ n%10^j=flip j v := by
  rw [reverse_prefix len]
  constructor
  · intro eq
    rw [← eq,flip_flip (Nat.mod_lt _ (by positivity))]
  · intro eq
    rw [eq,flip_flip bound]

#print axioms Emirp.Orientation.flip_bound
#print axioms Emirp.Orientation.flip_flip
#print axioms Emirp.Orientation.reverse_prefix
#print axioms Emirp.Orientation.prefix_cell

end Emirp.Orientation
