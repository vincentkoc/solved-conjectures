import HosoyaBinaryDescent

/-! A square-class obstruction to binary recurrence products over a ground field. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
noncomputable section
variable {K : Type*} [Field K]

private theorem aligned_square (F : Subfield K) {a b c d u v A B C D U V : K}
    (ab : a≠b) (an : a≠ -b) (cd : c≠d) (a0 : a≠0) (b0 : b≠0) (d0 : d≠0)
    (A0 : A≠0) (B0 : B≠0) (C0 : C≠0) (D0 : D≠0)
    (trace : a+b∈F) (h0 : A+B∈F) (h1 : A*a+B*b∈F)
    (sq : ∃ z∈F, z^2=u/v) (mix : a*d=b*c)
    (eq : ∀ n : ℕ, (A*a^n+B*b^n)*(C*c^n+D*d^n)=U*u^n+V*v^n) :
    ∃ z∈F, z^2= -(U/V) := by
  obtain ⟨cancel,h|h⟩ := aligned_parameters ab an cd a0 d0 A0 B0 C0 D0 mix eq
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact endpoint_square F ab an b0 d0 B0 D0 mix cancel trace h0 h1 sq
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    obtain ⟨x,hx,xx⟩ := sq
    have flipped : ∃ z∈F, z^2=(a*c)/(b*d) :=
      ⟨x⁻¹,F.inv_mem hx,by rw [inv_pow,xx,inv_div]⟩
    obtain ⟨y,hy,yy⟩ := endpoint_square F ab an b0 d0 B0 D0 mix cancel trace h0 h1 flipped
    exact ⟨y⁻¹,F.inv_mem hy,by rw [inv_pow,yy,inv_neg,inv_div]⟩

/-- A product with two active roots in each factor, and nonzero trace in the first,
forces the negative amplitude ratio to be a square over the same field as the
square root of the frequency ratio and the first factor's trace and first values. -/
theorem binary_square_obstruction (F : Subfield K) {a b c d u v A B C D U V : K}
    (ab : a≠b) (an : a≠ -b) (cd : c≠d) (a0 : a≠0) (b0 : b≠0) (c0 : c≠0) (d0 : d≠0)
    (A0 : A≠0) (B0 : B≠0) (C0 : C≠0) (D0 : D≠0)
    (trace : a+b∈F) (h0 : A+B∈F) (h1 : A*a+B*b∈F) (sq : ∃ z∈F, z^2=u/v)
    (eq : ∀ n : ℕ, (A*a^n+B*b^n)*(C*c^n+D*d^n)=U*u^n+V*v^n) :
    ∃ z∈F, z^2= -(U/V) := by
  rcases opposite_collision ab cd a0 b0 c0 d0 A0 B0 C0 D0 eq with cross|cross
  · exact aligned_square F ab an cd.symm a0 b0 c0 A0 B0 D0 C0 trace h0 h1 sq cross
      (fun n => by simpa only [add_comm (D*d^n)] using eq n)
  · exact aligned_square F ab an cd a0 b0 d0 A0 B0 C0 D0 trace h0 h1 sq cross eq

#print axioms binary_square_obstruction
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
