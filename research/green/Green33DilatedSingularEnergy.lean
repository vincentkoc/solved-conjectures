import Green33OrdinaryDilatedWindow

/-! In the singular class the total energy of the centered histogram
is large, but the product at any two distinct sites is small. -/
namespace Green33DilatedProfile
open Finset Green33ReflectionRigidity
open scoped Pointwise Classical

private theorem signed_product (x y:ℝ) (hx:-2≤x) (hy:-2≤y) :
    |x*y|≤x*y+4*(|x|+|y|) := by
  rw [abs_mul]
  rcases le_total 0 x with px|nx <;> rcases le_total 0 y with py|ny
  · rw [abs_of_nonneg px,abs_of_nonneg py];linarith
  · rw [abs_of_nonneg px,abs_of_nonpos ny]
    nlinarith only [mul_nonneg px (show 0≤y+2 by linarith),ny]
  · rw [abs_of_nonpos nx,abs_of_nonneg py]
    nlinarith only [mul_nonneg py (show 0≤x+2 by linarith),nx]
  · rw [abs_of_nonpos nx,abs_of_nonpos ny];linarith

/-- Bounds for the total variation, the centered second moment, and
each product at distinct output residues. -/
theorem singular_energy_of_fibers {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (two:∀ t:G,(univ.filter (fun y:G=>y+y=t)).card≤2) (D:Finset G) (c:G)
    (stable:reflectedPart D c=D) (full:D+D=univ) (H:ℕ) (bd:D.card^2≤2*Fintype.card G+H)
    (size:D.card%3=1) :
    let k:ℝ:=D.card
    let W:=k*(H+6)
    let a (z:G):=|(dilated D z:ℝ)-2|
    (∑ z,a z)≤5*W ∧ k^2-8*W≤∑ z,a z^2 ∧
      ∀ x y:G,x≠y → a x*a y≤50*W := by
  let k:ℝ:=D.card
  let Q:ℝ:=Fintype.card G
  let W:=k*(H+6)
  let g (z:G):=(dilated D z:ℝ)-2
  let a (z:G):=|g z|
  have one:1≤k:=by
    have h:1≤D.card:=by omega
    dsimp [k];exact_mod_cast h
  have h0:0≤(H:ℝ):=Nat.cast_nonneg _
  have hw:(H:ℝ)≤W:=by dsimp [W];nlinarith only [one,mul_nonneg (sub_nonneg.mpr one) h0]
  have w6:6≤W:=by dsimp [W];nlinarith only [one,mul_nonneg (le_trans (by norm_num) one) h0]
  have sumA:(∑ z,a z)≤5*W:=by
    have h:=spike_variation D c stable full H (by simpa using bd) size
    change (∑ z,a z)≤(H:ℝ)+4*k*(H+6) at h
    dsimp only [W] at hw ⊢;linarith
  have mag:(∑ z:G,(dilated D z:ℝ))=k^2:=by dsimp [k];exact_mod_cast dilated_mass D
  have trans (f:G→ℝ) (v:G) : (∑ z,f (z+v))=∑ z,f z:=
    Fintype.sum_equiv (Equiv.addRight v) _ _ (fun _=>rfl)
  have center (v:G) : (∑ z,g (z+v)*g z) =
      (∑ z,(dilated D (z+v):ℝ)*dilated D z)-4*k^2+4*Q := by
    have eq (z:G):g (z+v)*g z=(dilated D (z+v):ℝ)*dilated D z-
        2*(dilated D (z+v):ℝ)-2*dilated D z+4:=by dsimp [g];ring
    simp only [eq,sum_sub_distrib,sum_add_distrib,←mul_sum,trans (fun z=>(dilated D z:ℝ)),mag,
      sum_const,card_univ,nsmul_eq_mul,Q]
    ring
  have lim:2*k*(3*((H:ℝ)+4)+5)≤6*W:=by dsimp [W];linarith only [one]
  have lo:2*Q≤k^2+2:=by dsimp [Q,k];exact_mod_cast (show 2*Fintype.card G≤D.card^2+2 by simpa using order_bound D full)
  have up:k^2≤2*Q+H:=by dsimp [Q,k];exact_mod_cast bd
  have corr (v:G) : |(∑ z,(dilated D (z+v):ℝ)*dilated D z)-
      (2*k^2+(if v=0 then k^2 else 0))|≤6*W :=
    (correlation_budget D c v stable full H 2 (by simpa using bd) two).trans lim
  refine ⟨sumA,?_,?_⟩
  · have at0:=(abs_le.mp (corr 0)).1
    have id:=center 0
    simp only [add_zero,if_true] at at0 id
    change k^2-8*W≤∑ z,a z^2
    simp only [a,sq_abs,pow_two (g _)]
    linarith only [at0,id,up,hw]
  intro x y ne
  let v:=x-y
  have vn:v≠0:=sub_ne_zero.mpr ne
  have cv:=(abs_le.mp (corr v)).2
  rw [if_neg vn,add_zero] at cv
  have csmall:(∑ z,g (z+v)*g z)≤7*W:=by rw [center];linarith only [cv,lo,w6]
  have pt (z:G):a (z+v)*a z ≤ g (z+v)*g z+4*(a (z+v)+a z):=by
    have floor (t:G) : -2≤g t:=by dsimp [g];linarith only [Nat.cast_nonneg (α:=ℝ) (dilated D t)]
    dsimp only [a];rw [←abs_mul];exact signed_product _ _ (floor _) (floor _)
  have raw:=sum_le_sum (s:=univ) (fun z _=>pt z)
  simp only [sum_add_distrib,←mul_sum,trans a] at raw
  have atY:=single_le_sum (s:=univ) (f:=fun z=>a (z+v)*a z)
    (fun z _=>mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mem_univ y)
  rw [show y+v=x by dsimp [v];abel] at atY
  change a x*a y≤50*W
  linarith only [raw,atY,csmall,sumA,w6]

theorem singular_energy {q:ℕ+} (D:Finset (ZMod q)) (c:ZMod q)
    (stable:reflectedPart D c=D) (full:D+D=univ) (H:ℕ) (bd:D.card^2≤2*q.val+H)
    (size:D.card%3=1) :
    let k:ℝ:=D.card
    let W:=k*(H+6)
    let a (z:ZMod q):=|(dilated D z:ℝ)-2|
    (∑ z,a z)≤5*W ∧ k^2-8*W≤∑ z,a z^2 ∧
      ∀ x y:ZMod q,x≠y → a x*a y≤50*W := by
  simpa only [ZMod.card] using singular_energy_of_fibers (cyclic_fiber q) D c stable full H (by simpa using bd) size

#print axioms singular_energy_of_fibers
#print axioms singular_energy
end Green33DilatedProfile
