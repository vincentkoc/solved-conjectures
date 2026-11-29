import Green33PrimeQuarticCharacter

/-! A simple rational root gives cancellation of a complete quadratic character sum
in every fixed degree as the prime tends to infinity. The auxiliary polynomial is
the notebook's Stepanov construction. -/
namespace Green35SidonCharacterPatterns
open Finset Polynomial
open scoped BigOperators Polynomial

/-- The auxiliary width can be fixed before the field characteristic is chosen. -/
def width (m D : ℕ) : ℕ := 2*m*(m+2+2*m*D)+1

private theorem count_positive {p m D : ℕ} [Fact p.Prime] (hm : 0<m)
    (big : 2*width m D+3≤p) (g : (ZMod p)[X]) (deg : g.natDegree≤D)
    (a : ZMod p) (root : g.rootMultiplicity a=1) :
    2*m*(univ.filter (fun x : ZMod p => quadraticChar (ZMod p) (g.eval x)=1)).card ≤
      (m+1)*p+width m D+(p/2)*D := by
  classical
  let f := g.comp (X+C a)
  have order : f.natTrailingDegree=1 := (rootMultiplicity_eq_natTrailingDegree.symm.trans root)
  have nf : f≠0 := by rintro e; simp [e] at order
  have degree : f.natDegree≤D := by
    have h := natDegree_comp_le (p:=g) (q:=X+C a)
    rw [natDegree_X_add_C,mul_one] at h
    exact h.trans deg
  let S := univ.filter (fun x : ZMod p => quadraticChar (ZMod p) (g.eval x)=1)
  let P := S.image (fun x => x-a)
  have same : P.card=S.card := card_image_of_injective _ (fun _ _ e => sub_left_inj.mp e)
  have oddp : p≠2 := by omega
  have oddF : ringChar (ZMod p)≠2 := by rwa [ringChar.eq (ZMod p) p]
  have tests (y : ZMod p) (hy : y∈P) : y^p=y+0 ∧ f.eval y≠0 ∧ f.eval y^(p/2)=1 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have one := (mem_filter.mp hx).2
    have nz : g.eval x≠0 := by intro e; simp [e] at one
    have sq := (FiniteField.isSquare_iff oddF nz).mp ((quadraticChar_one_iff_isSquare nz).mp one)
    simpa [f,eval_comp,ZMod.card] using
      And.intro (FiniteField.pow_card (x-a)) (And.intro nz sq)
  have width_bound : 2*m≤width m D := by
    have h := Nat.mul_le_mul_left (2*m) (show 1≤m+2+2*m*D by omega)
    simp only [mul_one] at h
    unfold width
    omega
  have more : 2*m*(width m D+(m+1)+2*m*f.natDegree+1)<2*((m+1)*width m D) := by
    have e := Nat.mul_le_mul_left (2*m) degree
    have part := Nat.mul_le_mul_left (2*m) (show (m+1)+2*m*f.natDegree+1≤m+2+2*m*D by omega)
    have bound : 2*m*((m+1)+2*m*f.natDegree+1)<width m D := by unfold width; omega
    nlinarith only [bound]
  have half : ((p/2)*f.natTrailingDegree)%p=p/2 := by
    rw [order,mul_one,Nat.mod_eq_of_lt (by omega)]
  have raw := Green33PrimeQuarticCharacter.stepanov_bound (I:=width m D) (J:=m+1) (r:=2*m)
    (n:=p/2) f nf 0 P tests (by omega) (by omega) (by omega)
    (by rw [half];omega) (by rw [half];omega) more
  rw [same] at raw
  exact raw.trans (by gcongr)

/-- A complete character sum for a polynomial of degree at most `D` with a simple
root in the prime field has an arbitrarily small relative bound. -/
theorem simple_root_cancellation {p m D : ℕ} [Fact p.Prime] (hm : 0<m)
    (big : 2*width m D+3≤p) (g : (ZMod p)[X]) (deg : g.natDegree≤D)
    (a : ZMod p) (root : g.rootMultiplicity a=1) :
    (2*m:ℤ)*|∑ x : ZMod p, quadraticChar (ZMod p) (g.eval x)| ≤
      (D+2:ℤ)*p+2*width m D+2*m*D := by
  classical
  let χ := quadraticChar (ZMod p)
  let P := univ.filter (fun x : ZMod p => χ (g.eval x)=1)
  let M := univ.filter (fun x : ZMod p => χ (g.eval x)= -1)
  let Z := univ.filter (fun x : ZMod p => g.eval x=0)
  have pos := count_positive hm big g deg a root
  change 2*m*P.card≤_ at pos
  have gn : g≠0 := by rintro rfl; simp at root
  have oddF : ringChar (ZMod p)≠2 := by rw [ringChar.eq (ZMod p) p];omega
  obtain ⟨u,nonresidue⟩ := quadraticChar_exists_neg_one' oddF
  let t := C (u:ZMod p)*g
  have tr : t.rootMultiplicity a=1 := by
    rw [show t=C (u:ZMod p)*g from rfl,rootMultiplicity_mul
      (mul_ne_zero (C_ne_zero.mpr u.ne_zero) gn),rootMultiplicity_C,zero_add,root]
  have neg := count_positive hm big t ((natDegree_C_mul_le ..).trans deg) a tr
  have twist : univ.filter (fun x : ZMod p => quadraticChar (ZMod p) (t.eval x)=1)=M := by
    ext x
    simp only [M,t,χ,mem_filter,mem_univ,true_and,eval_mul,eval_C,map_mul,nonresidue,neg_one_mul]
    omega
  rw [twist] at neg
  have zeros : Z.card≤D := by
    have sub : Z⊆g.roots.toFinset := fun x hx =>
      Multiset.mem_toFinset.mpr ((mem_roots gn).mpr (mem_filter.mp hx).2)
    exact (card_le_card sub).trans (g.roots.toFinset_card_le.trans ((card_roots' g).trans deg))
  have parts (x : ZMod p) :
      (if χ (g.eval x)=1 then (1:ℤ) else 0)+(if χ (g.eval x)= -1 then 1 else 0)+
      (if g.eval x=0 then 1 else 0)=1 ∧
      χ (g.eval x)=(if χ (g.eval x)=1 then 1 else 0)-(if χ (g.eval x)= -1 then 1 else 0) := by
    by_cases z : g.eval x=0
    · simp [z,χ]
    · rcases quadraticChar_dichotomy z with h|h <;> simp [χ,h,z]
  have mass := sum_congr (s₁:=univ) rfl (fun x _ => (parts x).1)
  have values := sum_congr (s₁:=univ) rfl (fun x _ => (parts x).2)
  simp only [sum_add_distrib,sum_sub_distrib,sum_boole,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul,mul_one] at mass values
  change (P.card:ℤ)+M.card+Z.card=p at mass
  change (∑ x : ZMod p,χ (g.eval x))=(P.card:ℤ)-M.card at values
  change (2*m:ℤ)*|∑ x : ZMod p,χ (g.eval x)|≤_
  rw [values]
  have bound (n : ℕ) (h : 2*m*n≤(m+1)*p+width m D+(p/2)*D) :
      2*(2*m:ℤ)*n ≤ 2*(m+1:ℤ)*p+2*width m D+(p:ℤ)*D := by
    have half := Nat.mul_le_mul_right D (show 2*(p/2)≤p by omega)
    exact_mod_cast (show 2*(2*m)*n≤2*(m+1)*p+2*width m D+p*D by nlinarith only [h,half])
  have eq := congrArg (fun z : ℤ => (2*m:ℤ)*z) mass
  have zero_bound : (2*m:ℤ)*Z.card≤(2*m:ℤ)*D := by exact_mod_cast Nat.mul_le_mul_left (2*m) zeros
  rcases le_total (M.card:ℤ) P.card with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [bound _ pos,eq,zero_bound]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [bound _ neg,eq,zero_bound]

#print axioms simple_root_cancellation
end Green35SidonCharacterPatterns
