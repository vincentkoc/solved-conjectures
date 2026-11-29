import Green35SidonSparseLimit
import Green33Multiplicity

/-! Cilleruelo–Ruzsa–Vinuesa, Lemma 7.1, in the ordered interval normalization. -/
namespace Green35SidonCyclic
open Finset Green35Sidon Green33Multiplicity
variable {q : ℕ} [NeZero q]

def paste (A : Finset ℕ) (C : Finset (ZMod q)) : Finset ℕ :=
  (A ×ˢ C).image (fun ac => q*ac.1+ac.2.val)

theorem card_paste (A : Finset ℕ) (C : Finset (ZMod q)) : (paste A C).card=A.card*C.card := by
  have hd (a : ℕ) (c : ZMod q) : (q*a+c.val)/q=a := by
    rw [Nat.mul_add_div (NeZero.pos q),Nat.div_eq_of_lt c.val_lt,Nat.add_zero]
  have hm (a : ℕ) (c : ZMod q) : (q*a+c.val)%q=c.val := by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt c.val_lt]
  rw [paste,card_image_of_injective,card_product]
  rintro ⟨a,c⟩ ⟨b,d⟩ h
  change q*a+c.val=q*b+d.val at h
  exact Prod.ext (by simpa only [hd] using congrArg (·/q) h)
    (ZMod.val_injective q (by simpa only [hm] using congrArg (·%q) h))

theorem paste_range {n : ℕ} {A : Finset ℕ} (fit : A⊆range n) (C : Finset (ZMod q)) :
    paste A C⊆range (q*n) := by
  rintro x hx
  obtain ⟨⟨a,c⟩,h,rfl⟩ := mem_image.mp hx
  have ha := mem_range.mp (fit (mem_product.mp h).1)
  apply mem_range.mpr
  have edge := Nat.mul_le_mul_left q (show a+1≤n from ha)
  change q*a+c.val < q*n
  nlinarith only [c.val_lt,edge]

/-- For each residue pair the ordinary integer sum fixes the coarse sum uniquely.
Both the cyclic and interval caps count the diagonal. -/
theorem paste_cap {g h : ℕ} {A : Finset ℕ} {C : Finset (ZMod q)}
    (capA : ∀ z,(fiber A z).card≤g) (capC : ∀ z,reps C z≤h) (z : ℕ) :
    (fiber (paste A C) z).card≤g*h := by
  classical
  let pairs := (C ×ˢ C).filter (fun cd => cd.1+cd.2=(z:ZMod q))
  let coarse (cd : ZMod q×ZMod q) := (z-(cd.1.val+cd.2.val))/q
  let blockPairs (cd : ZMod q×ZMod q) := (fiber A (coarse cd)).image
    (fun ab => (q*ab.1+cd.1.val,q*ab.2+cd.2.val))
  have cover : fiber (paste A C) z ⊆ pairs.biUnion blockPairs := by
    rintro ⟨x,y⟩ xy
    obtain ⟨prod,sum⟩ := mem_filter.mp xy
    obtain ⟨hx,hy⟩ := mem_product.mp prod
    obtain ⟨⟨a,c⟩,ac,ex⟩ := mem_image.mp hx
    obtain ⟨⟨b,d⟩,bd,ey⟩ := mem_image.mp hy
    obtain ⟨ha,hc⟩ := mem_product.mp ac
    obtain ⟨hb,hd⟩ := mem_product.mp bd
    change q*a+c.val=x at ex
    change q*b+d.val=y at ey
    change x+y=z at sum
    have value : q*(a+b)+(c.val+d.val)=z := by nlinarith only [sum,ex,ey]
    have sumC : c+d=(z:ZMod q) := by rw [←value];simp
    refine mem_biUnion.mpr ⟨(c,d),mem_filter.mpr ⟨mem_product.mpr ⟨hc,hd⟩,sumC⟩,?_⟩
    refine mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,?_⟩,Prod.ext ex ey⟩
    change a+b=(z-(c.val+d.val))/q
    rw [←value,Nat.add_sub_cancel_right,Nat.mul_div_cancel_left _ (NeZero.pos q)]
  calc (fiber (paste A C) z).card ≤ (pairs.biUnion blockPairs).card := card_le_card cover
       _ ≤ ∑ cd ∈ pairs,(blockPairs cd).card := card_biUnion_le
       _ ≤ ∑ _cd ∈ pairs,g := sum_le_sum (fun cd _ => card_image_le.trans (capA (coarse cd)))
       _ = pairs.card*g := by simp
       _ ≤ h*g := Nat.mul_le_mul_right g (capC (z:ZMod q))
       _ = g*h := Nat.mul_comm ..

#print axioms card_paste
#print axioms paste_range
#print axioms paste_cap
end Green35SidonCyclic
