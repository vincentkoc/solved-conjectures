import Green33ParityOffsetOverlap
import Green33ParitySlides
import Green33CriticalCosetMass

/-! Consequences for every long-order shift of every asymptotically
optimal ordinary even cyclic basis, without a condition on either seed. -/
namespace Green33DifferenceMixing
open Finset Filter Green33Primitive Green33ParitySlides Green33SingerBlockingLayers
open scoped Classical Pointwise Topology

def parityBudget {v:ℕ+} (A C:Finset (ZMod v)):ℕ:=errorBudget (2*v.val) (A.card+C.card)

def offsetCount {v:ℕ+} (A C:Finset (ZMod v)) (t:ZMod v):ℕ:=
  (((t +ᵥ (A+A))∩((1:ZMod v) +ᵥ (C+C))).card)

theorem critical_offset_tradeoff (v:ℕ→ℕ+) (A C:∀ i,Finset (ZMod (v i)))
    (grow:Tendsto (fun i=>(v i).val) atTop atTop)
    (full:∀ i,split (A i) (C i)+split (A i) (C i)=univ)
    (critical:Tendsto (fun i=>((split (A i) (C i)).card:ℝ)/Real.sqrt ((2*(v i).val:ℕ):ℝ)) atTop (𝓝 (Real.sqrt 2)))
    (s:ℝ) (small:s<1/4) :
    ∀ᶠ i in atTop,∀ t:ZMod (v i),
      parityBudget (A i) (C i)*(v i).val<((A i).card^2+parityBudget (A i) (C i))*addOrderOf t →
      s*(v i:ℝ)<(parityBudget (A i) (C i):ℝ)*offsetCount (A i) (C i) t := by
  let n (i:ℕ):ℝ:=v i
  let a (i:ℕ):ℝ:=(A i).card
  let u (i:ℕ):ℝ:=(A i+A i).card
  let b (i:ℕ):ℕ:=parityBudget (A i) (C i)
  have pos (i:ℕ):0<n i:=by dsimp only [n];positivity
  obtain ⟨mass,_⟩:=balance A C full critical
  change Tendsto (fun i=>a i/Real.sqrt (n i)) atTop (𝓝 1) at mass
  have square:Tendsto (fun i=>a i^2/n i) atTop (𝓝 1):=by
    have eq (i:ℕ):Real.sqrt (n i)^2=n i:=Real.sq_sqrt (pos i).le
    simpa only [div_pow,eq,one_pow] using mass.pow 2
  have layer:Tendsto (fun i=>u i/n i) atTop (𝓝 (1/2)):= (critical_support A C grow full critical).1
  have product:Tendsto (fun i=>(1-u i/n i)*(a i^2/n i)) atTop (𝓝 (1/2)):=by
    convert (layer.const_sub 1).mul square using 1
    norm_num
  have late:=product.eventually_const_lt (show 2*s<1/2 by linarith only [small])
  filter_upwards [late] with i left
  intro t long
  have fit:((A i).card+(C i).card)^2+2*((A i).card+(C i).card)≤4*(v i).val+b i:=by
    have h:=fits (2*(v i).val) ((A i).card+(C i).card)
    dsimp only [b,parityBudget];omega
  have finite:=parity_offset_tradeoff (A i) (C i) (full i) (b i) fit t long
  let o:ℝ:=offsetCount (A i) (C i) t
  have cap:n i*(a i^2+b i)≤u i*(a i^2+b i)+2*n i*(b i:ℝ)*o:=by
    dsimp only [n,a,u,o,offsetCount]
    exact_mod_cast finite
  have us:u i≤n i:=by
    have h:=card_le_univ (A i+A i)
    change ((A i+A i).card:ℝ)≤((v i).val:ℝ)
    exact_mod_cast (show (A i+A i).card≤(v i).val from by simpa using h)
  have hu:=mul_le_mul_of_nonneg_right us (Nat.cast_nonneg (b i))
  have base:2*s*n i*n i<(n i-u i)*a i^2:=by
    have clean:(1-u i/n i)*(a i^2/n i)=(n i-u i)*a i^2/(n i*n i):=by field_simp [(pos i).ne']
    rw [clean,lt_div_iff₀ (mul_pos (pos i) (pos i))] at left
    linarith only [left]
  change s*n i<(b i:ℝ)*o
  apply lt_of_mul_lt_mul_left (a:=2*n i) _ (by positivity)
  nlinarith only [base,cap,hu]

#print axioms critical_offset_tradeoff
end Green33DifferenceMixing
