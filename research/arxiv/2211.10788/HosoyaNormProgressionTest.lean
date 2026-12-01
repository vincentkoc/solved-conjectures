import HosoyaSplitNormPrimeClasses

/-! Effective criterion for sums of two squares in an arbitrary arithmetic progression. -/

namespace Arxiv.«2211.10788».SquareSumIndices
open Finset

def classTest (r m : ℕ) := let g := r.gcd m; Certificate g (r/g) (m/g)

private theorem reduced {r m : ℕ} (mp : 0<m) :
    let g := r.gcd m
    0<g ∧ 0<m/g ∧ (r/g).Coprime (m/g) ∧ g*(r/g)=r ∧ g*(m/g)=m := by
  have gp := Nat.gcd_pos_of_pos_right r mp
  exact ⟨gp,Nat.div_pos (Nat.le_of_dvd mp (Nat.gcd_dvd_right ..)) gp,
    Nat.coprime_div_gcd_div_gcd gp,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)⟩

theorem classTest_of_residue {r m x y : ℕ} (mp : 0<m) (res : x^2+y^2 ≡ r [MOD m]) :
    classTest r m := by
  let n := (x+m)^2+y^2
  let g := r.gcd m
  have np : 0<n := by dsimp [n];positivity
  obtain ⟨gp,vp,cu,gr,gm⟩ := reduced (r:=r) mp
  change g*(r/g)=r at gr
  change g*(m/g)=m at gm
  have r' : n ≡ r [MOD m] := ((Nat.add_modEq_right (a:=x) (n:=m)).pow 2 |>.add_right (y^2)).trans res
  have dv : g∣n := (r'.dvd_iff (Nat.gcd_dvd_right r m)).mpr (Nat.gcd_dvd_left r m)
  have gn := Nat.mul_div_cancel' dv
  have norm : NormSum (g*(n/g)) := by rw [gn];exact ⟨x+m,y,rfl⟩
  have wpos := Nat.div_pos (Nat.le_of_dvd np dv) gp
  have red : g*(n/g) ≡ g*(r/g) [MOD g*(m/g)] := by simpa only [gn,gr,gm] using r'
  exact certificate_of_norm gp wpos cu (red.mul_left_cancel' gp.ne') norm

/-- One divisor of the square of the content supplies a fixed represented
carrier, while the other factor runs through arbitrarily large split primes. -/
theorem classTest_prime_ray {r m : ℕ} (mp : 0<m) (test : classTest r m) :
    ∃ C : ℕ, 0<C ∧ C∣(r.gcd m)^2 ∧ NormSum C ∧ ∀ B : ℕ, ∃ p>B,
      p.Prime ∧ p ≡ 1 [MOD 4] ∧ C*p ≡ r [MOD m] ∧ NormSum (C*p) := by
  let g := r.gcd m
  obtain ⟨gp,vp,cu,gr,gm⟩ := reduced (r:=r) mp
  change g*(r/g)=r at gr
  change g*(m/g)=m at gm
  obtain ⟨h,div,content,all⟩ := certificate_prime_witness vp cu test
  have hp := Nat.pos_of_dvd_of_pos div gp
  refine ⟨g*h,Nat.mul_pos gp hp,by simpa only [pow_two] using Nat.mul_dvd_mul_left g div,content,?_⟩
  intro B
  obtain ⟨p,big,pr,split,res,norm⟩ := all B
  have scaled : g*(h*p) ≡ g*(r/g) [MOD g*(m/g)] := res.mul_left' g
  exact ⟨p,big,pr,split,by simpa only [Nat.mul_assoc,gr,gm] using scaled,norm⟩

theorem norm_residue_iff {r m : ℕ} (mp : 0<m) :
    (∃ x y : ℕ, x^2+y^2 ≡ r [MOD m]) ↔ classTest r m := by
  constructor
  · rintro ⟨x,y,hit⟩
    exact classTest_of_residue mp hit
  · intro test
    obtain ⟨C,_,_,_,all⟩ := classTest_prime_ray mp test
    obtain ⟨p,_,_,_,hit,x,y,eq⟩ := all 0
    exact ⟨x,y,eq ▸ hit⟩

#print axioms classTest_of_residue
#print axioms classTest_prime_ray
#print axioms norm_residue_iff

end Arxiv.«2211.10788».SquareSumIndices
