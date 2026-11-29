import HosoyaOddQuadraticCRT
import HosoyaOddJointTruncations

/-! Joint finite-depth survival for the quadratic test and any finite set of odd prime powers. -/
namespace Arxiv.«2211.10788».OddHosoyaAction.QuadraticCRT
open Polynomial Finset Filter Topology DicksonModels PrimaryObstructions Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments
open scoped Classical
noncomputable section

def padded (s : Finset Nat.Primes) := insert five (insert eleven s)
def mass (s : Finset Nat.Primes) (v : ℕ → ℝ) (l : Nat.Primes) : ℝ := if l∈s then v l.val else 0

/-- Mean survival, including the quadratic character contribution at 5 and 11. -/
def survival (s : Finset Nat.Primes) (v : ℕ → ℝ) : ℝ :=
  (3*(∏ l∈padded s, (1-mass s v l))+
    ∏ l∈padded s, (if l=five ∨ l=eleven then -mass s v l else 1-mass s v l))/4

private def weights {t : Finset Nat.Primes} (s : Finset Nat.Primes) (r : ℕ) (i : t) (M : Motion (degree r i)) : ℝ :=
  if i.val∈s then motionSurvival (primeAt i) (r+1) M else 1

private theorem local_unsigned (A : PrimeAverage) {t : Finset Nat.Primes} (s : Finset Nat.Primes)
    (r : ℕ) (i : t) (odd : Odd (primeAt i)) :
    uniform (Motion (degree r i)) (weights s r i)=1-mass s (fun l => truncMass l (r+1)) i.val := by
  change uniform _ (fun M => if i.val∈s then motionSurvival (primeAt i) (r+1) M else 1)=_
  by_cases h : i.val∈s
  · simpa only [mass,if_pos h] using motion_survival_mean A odd (r+1)
  · simp only [mass,if_neg h,sub_zero]
    exact uniform_one _

private theorem local_signed (A : PrimeAverage) {t : Finset Nat.Primes} (s : Finset Nat.Primes)
    (r : ℕ) (i : t) (odd : Odd (primeAt i)) :
    uniform (Motion (degree r i)) (fun M => twist r i M*weights s r i M)=
    if i.val=five ∨ i.val=eleven then -mass s (fun l => truncMass l (r+1)) i.val
    else 1-mass s (fun l => truncMass l (r+1)) i.val := by
  by_cases tag : i.val=five ∨ i.val=eleven
  · by_cases h : i.val∈s
    · simpa only [twist,weights,mass,if_pos tag,if_pos h] using weighted_survival odd r A
    · simpa only [twist,weights,mass,if_pos tag,if_neg h,mul_one,neg_zero] using slope_char_zero odd (baseDivides r i)
  · simpa only [twist,if_neg tag,one_mul] using local_unsigned A s r i odd

private def rootWeight {t : Finset Nat.Primes} (s : Finset Nat.Primes) (r : ℕ)
    (xs : (t × Fin (r+1)) × Bool → ℕ) : ℝ :=
  ∏ i : t, if i.val∈s then survives (fun j : Fin (r+1) × Bool => xs ((i,j.1),j.2)) else 1

private theorem rootWeight_prime (s : Finset Nat.Primes) (r p : ℕ) [Fact p.Prime] (hp : 11<p) :
    rootWeight (t:=padded s) s r (fun j => primeRoots (model ℤ (levelAt (primeAt j.1.1) j.1.2) j.2) p)=
    if boundedFailure s (r+1) p then 0 else 1 := by
  unfold rootWeight
  simp_rw [survives_prime hp]
  split_ifs with hit
  · obtain ⟨l,hl,bad⟩ := hit
    let i : padded s := ⟨l,mem_insert_of_mem (mem_insert_of_mem hl)⟩
    apply prod_eq_zero (mem_univ i)
    rw [if_pos (show i.val∈s from hl),if_pos (show trunc (primeAt i) (r+1) p from bad)]
  · apply prod_eq_one
    intro i _
    by_cases h : i.val∈s
    · rw [if_pos h,if_neg (show ¬trunc (primeAt i) (r+1) p from fun bad => hit ⟨i.val,h,bad⟩)]
    · rw [if_neg h]

theorem truncated_survival (A : PrimeAverage) (s : Finset Nat.Primes) (odds : ∀ l∈s, Odd l.val) (r : ℕ) :
    Tendsto (fun X => A.avg X (fun p => if JointExclusion.quadraticObstruction p ∨ boundedFailure s (r+1) p
      then (0:ℝ) else 1)) atTop (𝓝 (survival s (fun l => truncMass l (r+1)))) := by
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
    · unfold motionSurvival
      congr 1
      funext j
      rw [Motion.reduce_trans]
    · rfl
  let H5 : 5∣modulus t r := (baseDivides r ⟨five,h5⟩).trans (divides r ⟨five,h5⟩)
  let H11 : 11∣modulus t r := (baseDivides r ⟨eleven,h11⟩).trans (divides r ⟨eleven,h11⟩)
  have law := quadratic_divisor_mean A oN H5 H11 d hd w
  simp_rw [eq] at law
  rw [sign_average H5 H11 F] at law
  have unsigned := Motion.coprime_product (degree (t:=t) r) (coprime r) (weights s r)
  have signed := Motion.coprime_product (degree (t:=t) r) (coprime r) (fun i M => twist r i M*weights s r i M)
  have fac (M : Motion (modulus t r)) : (∏ i : t, twist r i (M.reduce (divides r i))*weights s r i (M.reduce (divides r i)))=
      (signProduct H5 H11 M:ℝ)*F M := by rw [prod_mul_distrib,twists r h5 h11]
  simp_rw [fac] at signed
  change uniform _ F=_ at unsigned
  rw [unsigned,signed] at law
  simp_rw [local_unsigned A s r _ (odd _),local_signed A s r _ (odd _)] at law
  unfold survival
  rw [←prod_coe_sort (padded s) (fun l => 1-mass s (fun l => truncMass l (r+1)) l),
    ←prod_coe_sort (padded s) (fun l => if l=five ∨ l=eleven then -mass s (fun l => truncMass l (r+1)) l
      else 1-mass s (fun l => truncMass l (r+1)) l)]
  apply CollisionLaw.mean_of_change A (b:=fun p => if JointExclusion.quadraticObstruction p then 0
    else w (fun j => primeRoots (model ℤ (d j.1) j.2) p)) 11 _ law
  intro p hp pr
  let : Fact p.Prime := ⟨pr⟩
  change (if _ then _ else _)=(if _ then _ else rootWeight _ _ _)
  rw [rootWeight_prime s r p hp]
  by_cases q : JointExclusion.quadraticObstruction p <;> simp [q]

#print axioms truncated_survival
end
end Arxiv.«2211.10788».OddHosoyaAction.QuadraticCRT
