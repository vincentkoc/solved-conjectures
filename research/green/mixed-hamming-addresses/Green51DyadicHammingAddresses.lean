import Green51MixedHammingWitness

/-! # Exact representation obstruction in dyadic ambient dimensions -/

open scoped Pointwise

open Finset Real Green50Downsets Green51TopLayers Green51PopularLayers Green51AddressPopularity Green53ParityThreshold Module
open scoped Classical
namespace Green51MixedHamming

def exponent (j : ℕ) := 2*j+2

def dimension (j : ℕ) := 2^(exponent j)

def data_rank (j : ℕ) := dimension j-exponent j

def radial_index (j : ℕ) := data_rank j/2-1

theorem split (j : ℕ) : dimension j=data_rank j+exponent j := by
  have aux := Nat.lt_two_pow_self (n:=exponent j)
  dsimp [data_rank,dimension] at *
  omega

theorem rank_eq (j : ℕ) : data_rank j=2*radial_index j+2 := by
  have h : j+2≤2^(2*j+1) := by
    have a := Nat.lt_two_pow_self (n:=2*j+1)
    omega
  have p : dimension j=2^(2*j+1)*2 := by unfold dimension exponent; rw [show 2*j+2=2*j+1+1 by omega,pow_succ]
  dsimp [radial_index,data_rank,exponent] at *
  omega

theorem obstruction (j : ℕ) :
    ∃ A : Finset (Cube (dimension j)),
      2*A.card+exponent j*(data_rank j).choose (data_rank j/2)=2^(dimension j) ∧
      ∀ H : Submodule F (Cube (dimension j)), dimension j≤finrank F H+1 →
        ∃ z∈H, 2*dimension j*(representatives A z).card≤2^(dimension j) := by
  exact finite_obstruction (K:=1) (dim:=split j)
    (show 2^exponent j=data_rank j*1+exponent j by simpa [dimension] using split j)
    (rank_eq j) (by simp [dimension])

theorem density_gap {j : ℕ} {A : Finset (Cube (dimension j))}
    (size : 2*A.card+exponent j*(data_rank j).choose (data_rank j/2)=2^(dimension j)) :
    1/2-(A.dens:ℝ)=(exponent j:ℝ)/(dimension j:ℝ)*Green51HammingCapacity.central (data_rank j) := by
  have dim := split j
  have poweq : (2:ℝ)^(dimension j)=(2:ℝ)^(data_rank j)*(dimension j:ℝ) := by
    conv_lhs => rw [dim,pow_add]
    simp [dimension]
  have cast : 2*(A.card:ℝ)+(exponent j:ℝ)*((data_rank j).choose (data_rank j/2):ℝ)=(2:ℝ)^(dimension j) := by exact_mod_cast size
  have np : (dimension j:ℝ)≠0 := by unfold dimension; positivity
  have mp : (2:ℝ)^(data_rank j)≠0 := by positivity
  rw [nnratCast_dens]
  simp only [Green50Downsets.Cube,Fintype.card_pi,Fintype.card_fin,ZMod.card,prod_const,card_univ,Nat.cast_pow,Nat.cast_ofNat]
  unfold Green51HammingCapacity.central
  rw [poweq] at *
  field_simp [np,mp]; nlinarith only [cast]

end Green51MixedHamming

#print axioms Green51MixedHamming.dimension
#print axioms Green51MixedHamming.exponent
#print axioms Green51MixedHamming.data_rank
#print axioms Green51MixedHamming.radial_index
#print axioms Green51MixedHamming.split
#print axioms Green51MixedHamming.rank_eq
#print axioms Green51MixedHamming.obstruction
#print axioms Green51MixedHamming.density_gap
