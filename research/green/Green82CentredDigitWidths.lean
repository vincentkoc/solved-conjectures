import Green82PrescribedOrderNecessity
import Green82SeparatedDigitMasks

/-! # Separated geometric digits annihilating one prime-power order -/

open Polynomial Green82SeparatedDigitMasks

namespace Green82CentredDigitWidths

def stride (q b W : ℕ) := b+q*(W+1)*2

theorem large_stride {q b W : ℕ} (hq : 0<q) : W<stride q b W := by
  unfold stride
  have h := Nat.le_mul_of_pos_left (W+1) hq
  omega

theorem geom_zero {q b p W : ℕ} {z : ℂ} (hq : IsPrimitiveRoot z q)
    (h : q=b*p) (hb : 0<b) (hp : 1<p) :
    (∑ i ∈ Finset.range p, z^(stride q b W*i))=0 := by
  have hq' : 0<q := h ▸ Nat.mul_pos hb (by omega)
  have hz := IsPrimitiveRoot.pow hq' hq h
  have he : z^(stride q b W)=z^b := by
    simp [stride,pow_add,pow_mul,hq.pow_eq_one]
  simpa only [pow_mul,he] using (show ∑ i ∈ Finset.range p, (z^b)^i=0 from hz.geom_sum_eq_zero hp)

theorem poly_zero {B : Finset ℕ} {q b p W : ℕ} (hB : ∀ x ∈ B, x≤W)
    {z : ℂ} (hq : IsPrimitiveRoot z q) (h : q=b*p) (hb : 0<b) (hp : 1<p) :
    aeval z (poly (append B p (stride q b W)))=0 := by
  have hq' : 0<q := h ▸ Nat.mul_pos hb (by omega)
  rw [poly_append (fun x hx => (hB x hx).trans_lt (large_stride hq')),map_mul,map_sum]
  simp only [map_pow,aeval_X,geom_zero hq h hb hp,mul_zero]

theorem even_increment {p e W : ℕ} (hp : p.Prime) (h : p^(e+1)≠2) :
    Even (stride (p^(e+1)) (p^e) W*(p-1)) := by
  rcases hp.eq_two_or_odd with h₂|ho
  · subst p
    cases e with
    | zero => simp at h
    | succ e =>
      refine ⟨2^e + 2^(e+1+1)*(W+1),?_⟩
      simp only [stride,pow_succ,Nat.reduceSub,mul_one]
      ring
  · have hk : p-1=p/2+p/2 := by omega
    exact ⟨stride (p^(e+1)) (p^e) W*(p/2),by rw [hk,Nat.mul_add]⟩

#print axioms poly_zero
end Green82CentredDigitWidths
