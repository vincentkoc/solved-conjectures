import Erdos478WindowRepetitions

/-! At every prime above an explicit cutoff, all factorial collisions
of the chosen lengths form a matching on the canonical index set. -/
namespace Erdos478.IndexRestrictions
open Finset LocalSpacing

def edges (s : Finset ℕ) (p : ℕ) : Finset (ℕ×ℕ) :=
  ((Ico 1 p) ×ˢ (Ico 1 p)).filter fun z ↦
    z.1<z.2 ∧ z.2-z.1∈s ∧ z.1.factorial%p=z.2.factorial%p

theorem mem_edges {s : Finset ℕ} {p i j : ℕ} : (i,j)∈edges s p ↔
    1 ≤ i ∧ i<j ∧ j<p ∧ j-i∈s ∧ i.factorial%p=j.factorial%p := by
  simp only [edges,mem_filter,mem_product,mem_Ico]
  constructor
  · rintro ⟨⟨⟨ip,_⟩,⟨_,jp⟩⟩,ij,hs,eq⟩
    exact ⟨ip,ij,jp,hs,eq⟩
  · rintro ⟨ip,ij,jp,hs,eq⟩
    exact ⟨⟨⟨ip,ij.trans jp⟩,⟨ip.trans ij.le,jp⟩⟩,ij,hs,eq⟩

def endpointsOf (e : ℕ×ℕ) : Finset ℕ := {e.1,e.2}

theorem edge_matching {s : Finset ℕ} {p H : ℕ} (hp : p.Prime) (bound : ∀ k∈s,k≤H)
    (cut : (2*H+2)^(H^2)<p) {e f : ℕ×ℕ} (he : e∈edges s p) (hf : f∈edges s p)
    (ne : e≠f) : Disjoint (endpointsOf e) (endpointsOf f) := by
  rcases e with ⟨i,j⟩
  rcases f with ⟨u,v⟩
  obtain ⟨_,ij,jp,hs,eq⟩ := mem_edges.mp he
  obtain ⟨_,uv,vp,ht,eq'⟩ := mem_edges.mp hf
  have h₁ := bound _ hs
  have h₂ := bound _ ht
  rw [Finset.disjoint_left]
  intro a ha hb
  simp only [endpointsOf,mem_insert,mem_singleton] at ha hb
  let lo := min i u
  let hi := max j v
  have len : hi-lo≤2*H := by dsimp [lo,hi];omega
  have rng : lo+(hi-lo)=hi := by dsimp [lo,hi];omega
  have h : Repetition p lo (hi-lo) i j := ⟨min_le_left ..,ij,by rw [rng];exact le_max_left ..,eq⟩
  have g : Repetition p lo (hi-lo) u v := ⟨min_le_right ..,uv,by rw [rng];exact le_max_right ..,eq'⟩
  have lim := prime_le_of_two_repetitions hp (show lo+(hi-lo)<p by rw [rng];exact max_lt jp vp) h g ne
  apply cut.not_ge
  calc
    p ≤ (hi-lo+2)^((j-i)*(v-u)) := lim
    _ ≤ (2*H+2)^((j-i)*(v-u)) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (2*H+2)^(H^2) := Nat.pow_le_pow_right (by omega) (by simpa [pow_two] using Nat.mul_le_mul h₁ h₂)

theorem edge_vertices {s : Finset ℕ} {p : ℕ} {e : ℕ×ℕ} (he : e∈edges s p) :
    endpointsOf e⊆Ico 1 p ∧ (endpointsOf e).card=2 := by
  rcases e with ⟨i,j⟩
  obtain ⟨ip,ij,jp,_,_⟩ := mem_edges.mp he
  exact ⟨fun x hx ↦ by simp [endpointsOf] at hx;rcases hx with rfl|rfl <;> simp [*] <;> omega,
    by simp [endpointsOf,ij.ne]⟩

#print axioms edges
#print axioms mem_edges
#print axioms endpointsOf
#print axioms edge_matching
#print axioms edge_vertices
end Erdos478.IndexRestrictions
