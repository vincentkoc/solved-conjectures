import Green33ParitySurplusMask

/-! The doubled uniform mask at an even group order is supported on
the doubling image. Keeping this mask gives the coset term in the
fifth-power identity for one missing Lee-sphere point. -/
namespace Green33EvenOrderDefect

theorem fifth_identity {R:Type} [CommRing R] (X N P J J₂ A k q L E:R)
    (first:X^2=2*J-N+L+E*A) (second:N^2=2*J₂-P+L+E)
    (sumLE:L+E=k+1) (jj:J^2=q*J) (jn:J*N=k*J) (ja:J*A=J)
    (jx:J*X=k*J) (aa:A^2=1) :
    X*P=(4*q+4)*k*J+2*(X*J₂)-2*L*(X*N)-2*E*((X*N)*A)+
      (L^2+E^2+L+E)*X+2*L*E*(X*A)-X^5 := by
  have four:X^4=(4*q+4)*J+2*J₂-P+(L^2+E^2+L+E)+2*L*E*A-2*L*N-2*E*(N*A):=by
    rw [show X^4=(X^2)^2 by ring,first]
    linear_combination 4*jj+second-4*jn+4*E*ja+E^2*aa+4*J*sumLE
  linear_combination X*four+(4*q+4)*jx

#print axioms fifth_identity
end Green33EvenOrderDefect
