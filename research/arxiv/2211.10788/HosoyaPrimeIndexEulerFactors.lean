import HosoyaSignedPrimeIndexRootLaw
import HosoyaSymmetricCharacterMass
import HosoyaOddQuadraticTruncations

/-! Signed finite Euler products for the primes eligible at prime indices. -/
namespace Arxiv.«2211.10788».AlmostPrimeSupport
open Polynomial Finset Filter Topology DicksonModels PrimaryObstructions OddHosoyaAction OddHosoyaAction.QuadraticCRT
open Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments
open scoped Classical
noncomputable section

def symmetricMass (s : Finset Nat.Primes) (v : ℕ → ℝ) : ℝ :=
  ((∏ l∈padded s, (1-mass s v l))+
     ∏ l∈padded s, (if l=five ∨ l=eleven then -mass s v l else 1-mass s v l))/2

private def weights {t : Finset Nat.Primes} (s : Finset Nat.Primes) (r : ℕ) (i : t) (M : Motion (degree r i)) : ℝ :=
  if i.val∈s then motionAgreement (primeAt i) (r+1) M else 1

private theorem local_unsigned (A : PrimeAverage) {t : Finset Nat.Primes} (s : Finset Nat.Primes)
    (r : ℕ) (i : t) (odd : Odd (primeAt i)) :
    uniform (Motion (degree r i)) (weights s r i)=1-mass s (fun l => 2*truncMass l (r+1)) i.val := by
  change uniform _ (fun M => if i.val∈s then motionAgreement (primeAt i) (r+1) M else 1)=_
  by_cases h : i.val∈s
  · simpa only [mass,if_pos h] using symmetric_tower_mean A odd (r+1)
  · simp only [mass,if_neg h,sub_zero]
    exact uniform_one _

private theorem local_signed (A : PrimeAverage) {t : Finset Nat.Primes} (s : Finset Nat.Primes)
    (r : ℕ) (i : t) (odd : Odd (primeAt i)) :
    uniform (Motion (degree r i)) (fun M => twist r i M*weights s r i M)=
    if i.val=five ∨ i.val=eleven then -mass s (fun l => 2*truncMass l (r+1)) i.val
    else 1-mass s (fun l => 2*truncMass l (r+1)) i.val := by
  by_cases tag : i.val=five ∨ i.val=eleven
  · by_cases h : i.val∈s
    · simpa only [twist,weights,mass,if_pos tag,if_pos h,neg_mul] using symmetric_weighted A odd r
    · simpa only [twist,weights,mass,if_pos tag,if_neg h,mul_one,neg_zero] using slope_char_zero odd (baseDivides r i)
  · simpa only [twist,if_neg tag,one_mul] using local_unsigned A s r i odd

private def rootWeight {t : Finset Nat.Primes} (s : Finset Nat.Primes) (r : ℕ)
    (xs : (t × Fin (r+1)) × Bool → ℕ) : ℝ :=
  ∏ i : t, if i.val∈s then agreement (fun j : Fin (r+1) × Bool => xs ((i,j.1),j.2)) else 1

def indexScore (s : Finset Nat.Primes) (r p : ℕ) : ℝ :=
  if IsSquare (-11:ZMod p) then
    ∏ i : padded s, if i.val∈s then agreement (fun j : Fin (r+1) × Bool =>
      primeRoots (model ℤ (levelAt (primeAt i) j.1) j.2) p) else 1
  else 0

theorem index_score_mean (A : PrimeAverage) (s : Finset Nat.Primes)
    (odds : ∀ l∈s, Odd l.val) (r : ℕ) :
    Tendsto (fun X => A.avg X (indexScore s r)) atTop
      (𝓝 (symmetricMass s (fun l => 2*truncMass l (r+1)))) := by
  let t := padded s
  have odd (i : t) : Odd (primeAt i) := by
    obtain ⟨l,hl⟩ := i
    rcases mem_insert.mp hl with rfl|hl
    · exact (by decide : Odd 5)
    rcases mem_insert.mp hl with rfl|hl
    · exact (by decide : Odd 11)
    exact odds l hl
  have oN : Odd (modulus t r) := prod_induction (degree r) Odd (fun _ _ => Odd.mul) odd_one (fun i _ => (odd i).pow)
  let : NeZero (modulus t r) := ⟨oN.pos.ne'⟩
  have h5 : five∈t := mem_insert_self ..
  have h11 : eleven∈t := mem_insert_of_mem (mem_insert_self ..)
  let d := fun j : t × Fin (r+1) => levelAt (primeAt j.1) j.2
  let instD (j : t × Fin (r+1)) : NeZero (d j) := level_ne_zero _ _
  have hd (j : t × Fin (r+1)) : d j∣modulus t r := (level_dvd _ _).trans (divides r j.1)
  let w := rootWeight (t:=t) s r
  let F := fun M : Motion (modulus t r) => ∏ i : t, weights s r i (M.reduce (divides r i))
  have eq (M : Motion (modulus t r)) : w (fun j => (M.reduce (hd j.1)).fixedCount j.2)=F M := by
    unfold w rootWeight F weights
    apply prod_congr rfl
    intro i _
    split_ifs
    · unfold motionAgreement
      congr 1
      funext j
      rw [Motion.reduce_trans]
    · rfl
  let H5 : 5∣modulus t r := (baseDivides r ⟨five,h5⟩).trans (divides r ⟨five,h5⟩)
  let H11 : 11∣modulus t r := (baseDivides r ⟨eleven,h11⟩).trans (divides r ⟨eleven,h11⟩)
  have law := signed_root_mean A oN H5 H11 d hd w
  simp_rw [eq] at law
  rw [sign_half H5 H11 F] at law
  have unsigned := Motion.coprime_product (degree (t:=t) r) (coprime r) (weights s r)
  have signed := Motion.coprime_product (degree (t:=t) r) (coprime r) (fun i M => twist r i M*weights s r i M)
  have fac (M : Motion (modulus t r)) : (∏ i : t, twist r i (M.reduce (divides r i))*weights s r i (M.reduce (divides r i)))=
      (signProduct H5 H11 M:ℝ)*F M := by rw [prod_mul_distrib,twists r h5 h11]
  simp_rw [fac] at signed
  change uniform _ F=_ at unsigned
  rw [unsigned,signed] at law
  simp_rw [local_unsigned A s r _ (odd _),local_signed A s r _ (odd _)] at law
  unfold symmetricMass
  rw [←prod_coe_sort (padded s) (fun l => 1-mass s (fun l => 2*truncMass l (r+1)) l),
    ←prod_coe_sort (padded s) (fun l => if l=five ∨ l=eleven then -mass s (fun l => 2*truncMass l (r+1)) l
      else 1-mass s (fun l => 2*truncMass l (r+1)) l)]
  exact law

#print axioms index_score_mean
end
end Arxiv.«2211.10788».AlmostPrimeSupport
