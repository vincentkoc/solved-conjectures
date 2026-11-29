import Green33SeedMultiples

/-! Expose the simultaneous interval directions in the all-cofactor
construction, before assigning any of them to quotient labels. -/
namespace Green33AllCofactorRepair
open Finset Filter Green33SeedMultiples
open scoped Pointwise

private lemma eventually_root_small (W : ℕ) :
    ∀ᶠ n : ℕ in atTop, W*(n.sqrt.sqrt+1) ≤ n.sqrt := by
  filter_upwards [eventually_ge_atTop (((2*W+2)^2)^2)] with n hn
  have h₁ := Nat.le_sqrt'.mpr hn
  have h₂ := Nat.le_sqrt'.mpr h₁
  have h₃ := Nat.sqrt_le' n.sqrt
  nlinarith only [h₃,Nat.mul_le_mul_right (n.sqrt.sqrt+1) h₂,
    Nat.mul_le_mul_left (n.sqrt.sqrt) h₂,h₂]

theorem cofactor_arms (J : Type*) [Fintype J] :
    ∃ K:ℕ,∀ᶠ P:ℕ+ in atTop,∃ w:J→ℕ,∃ h:ℕ,
      P.val.sqrt≤h ∧ h≤P.val.sqrt+K*(P.val.sqrt.sqrt+1) ∧
      ∀ a b:J,a≠b→∀ x:ℤ,∃ t<h,∃ u<h,∃ e:ℤ,
        x=(w a:ℤ)*t+(w b:ℤ)*u+P.val*e := by
  classical
  obtain ⟨L,H,hL,f,hfi,hf,hgap⟩ := Green33DenseModulus.slopes J
  -- One grid works for the varying low digit c and keeps the overhead uniform in P.
  let T := L.factorial*L
  have hT : 0 < T := Nat.mul_pos (Nat.factorial_pos _) hL
  obtain ⟨C₀,hC₀,rect⟩ := factors_in_classes (T:ℤ) (by exact_mod_cast hT)
  let C := C₀+L
  have hC : 1 ≤ C := by dsimp [C]; omega
  let F := 8*(H+1)^2+H+1
  let K := (1+2*F)*C.toNat
  refine ⟨K,?_⟩
  filter_upwards [tendsto_PNat_val_atTop_atTop.eventually (eventually_root_small ((H+4)*C.toNat))]
    with P hlarge
  let r : ℤ := P.val.sqrt
  let u : ℤ := P.val.sqrt.sqrt + 1
  let E := C*u
  obtain ⟨c,a,b,hc,hcL,classes⟩ := factor_classes (by exact_mod_cast hL : (0:ℤ)<L) P.val
  obtain ⟨p,q,hpT,hqT,hrp,hper₀,hside,hside₀,hδ,hδ₀⟩ := rect P.val a b
  have hcast : (c.toNat:ℤ)=c := Int.toNat_of_nonneg (by omega)
  have hfac : c.toNat ∣ L.factorial := Nat.dvd_factorial (by omega) (by omega)
  have hfaci : c ∣ (L.factorial:ℤ) := by
    rw [← hcast]; exact_mod_cast hfac
  have hdT : c*(L:ℤ) ∣ (T:ℤ) := by simpa [T] using mul_dvd_mul_right hfaci (L:ℤ)
  obtain ⟨hbase,hqL,hcon,hprod⟩ := classes p q (hdT.trans hpT) (hdT.trans hqT)
  have hu : 1 ≤ u := by dsimp [u]; exact le_add_of_nonneg_left (Int.natCast_nonneg _)
  have hCL : C₀*u ≤ E := by
    dsimp only [C,E]; nlinarith only [mul_nonneg (Int.natCast_nonneg L) (show 0 ≤ u by omega)]
  have hper := hper₀.trans hCL
  have hside' := hside₀.trans hCL
  have hδ' := hδ₀.trans hCL
  have hcE : c ≤ E := by
    have h := le_mul_of_one_le_right (show 0 ≤ C by omega) hu
    change c ≤ C*u; dsimp only [C] at *; omega
  change r ≤ p at hrp
  change p-r ≤ E at hper
  change p-q ≤ E at hside'
  change (P.val:ℤ)-p*q ≤ E at hδ'
  have hnat : ((C.toNat:ℕ):ℤ)=C := Int.toNat_of_nonneg (by omega)
  have hEpos : 0 < E := by
    dsimp [E,u]; positivity
  have hlarge' : ((H:ℤ)+4)*E ≤ r := by
    dsimp only [E,r,u]
    rw [← hnat]
    exact_mod_cast (by simpa [Nat.mul_assoc] using hlarge :
      (H+4)*(C.toNat*(P.val.sqrt.sqrt+1)) ≤ P.val.sqrt)
  have hHE : 0 ≤ (H:ℤ)*E := mul_nonneg (Int.natCast_nonneg _) hEpos.le
  have hfit : ((H:ℤ)+1)*E ≤ p := by linarith
  have hq : 0 < q := by linarith
  have hpp : p ≤ 2*q := by linarith
  have hnn : (P.val:ℤ) ≤ 2*(p*q) := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) (show 0 ≤ p by omega)
    nlinarith only [this,hδ',hrp,hlarge',hHE,hEpos]
  let R := (F:ℤ)*E
  let I := Ico (-R) (p+R)
  let w (a : J) := c+f a*p
  have hit {a b : J} (hab : f a < f b) (x : ℤ) :
      ∃ t ∈ I, ∃ u ∈ I, ∃ e : ℤ, x=w a*t+w b*u+P.val*e := by
    obtain ⟨hdL,hdi⟩ := hgap a b hab
    obtain ⟨t,v,e,h₁,h₂,h₃,h₄,he⟩ := weighted_pair (by omega) hcE hq (by omega) hpp hnn
      (hf a).1 hab (hf b).2 hbase (hdL.trans hqL) (hdL.trans hcon) hdi ((mul_dvd_mul_left c hdL).trans hprod)
      hside hside' hδ hδ' hfit x
    have hR : R=(8*((H:ℤ)+1)^2+H+1)*E := by simp [R,F]
    exact ⟨t,mem_Ico.mpr (by simpa only [hR] using And.intro h₁ h₂),
      v,mem_Ico.mpr (by simpa only [hR] using And.intro h₃ h₄),e,he⟩
  have hwidth : p+R-(-R) ≤ r+K*u := by
    have hK : (K:ℤ)=(1+2*(F:ℤ))*C := by simp [K,hnat]
    dsimp only [R]
    rw [hK]
    dsimp only [E] at *
    nlinarith only [hper]
  have Rpos : 0≤R:=by dsimp [R];positivity
  let len:=p+2*R
  have lenpos : 0≤len:=by dsimp [len];omega
  let w' (a:J):ℕ:=(w a).toNat
  have wcast (a:J) : (w' a:ℤ)=w a:=Int.toNat_of_nonneg (by
    dsimp [w];nlinarith only [hc,mul_nonneg (hf a).1 (by omega : 0≤p)])
  refine ⟨w',len.toNat,?_,?_,?_⟩
  · apply (Int.ofNat_le).mp
    rw [Int.toNat_of_nonneg lenpos]
    change r≤p+2*R
    omega
  · apply Int.toNat_le.mpr
    push_cast
    change p+2*R≤r+(K:ℤ)*u
    linarith
  · intro a b ne x
    have pair : ∃ t∈I,∃ v∈I,∃ e:ℤ,x-(w a+w b)*R=w a*t+w b*v+P.val*e := by
      rcases lt_or_gt_of_ne (fun eq=>ne (hfi eq)) with ab|ba
      · exact hit ab _
      · obtain ⟨v,hv,t,ht,e,eq⟩:=hit ba (x-(w a+w b)*R)
        exact ⟨t,ht,v,hv,e,by linarith only [eq]⟩
    obtain ⟨t,ht,v,hv,e,eq⟩:=pair
    obtain ⟨tl,tu⟩:=mem_Ico.mp ht
    obtain ⟨vl,vu⟩:=mem_Ico.mp hv
    have th : 0≤t+R:=by omega
    have vh : 0≤v+R:=by omega
    refine ⟨(t+R).toNat,?_,(v+R).toNat,?_,e,?_⟩
    · omega
    · omega
    · rw [wcast,wcast,Int.toNat_of_nonneg th,Int.toNat_of_nonneg vh]
      nlinarith only [eq]

#print axioms cofactor_arms
end Green33AllCofactorRepair
