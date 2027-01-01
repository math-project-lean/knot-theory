import RotatedSpin
import NormalColour
import PhysicalBlocks

noncomputable section

set_option autoImplicit false
set_option Elab.async false

open Filter Topology
open scoped Matrix

namespace Knot036.Chart

open Gaussian

def curvatureSix (R : Fin 4 → Fin 4 → Spin) (p q : Fin 6) : ℝ :=
  R (diracPairFirst p) (diracPairSecond p) (diracPairSecond q) (diracPairFirst q)

variable (R : Fin 4 → Fin 4 → Spin)
  (h1 : ∀ i j, R i j = -(R j i))
  (h2 : ∀ i j, (R i j)ᵀ = -(R i j))
  (h3 : ∀ i j k l, R i j l k + R j k l i + R k i l j = 0)

include h1 h2 h3 in
theorem curvature_pair_exchange (i j k l : Fin 4) : R i j l k = R k l j i := by
  let T (a b c d : Fin 4) : ℝ := R a b d c
  have hFirst (a b c d : Fin 4) : T a b c d = -T b a c d := by
    simpa only [T, Matrix.neg_apply] using congrArg (fun M : Spin => M d c) (h1 a b)
  have hLast (a b c d : Fin 4) : T a b c d = -T a b d c := by
    simpa only [T, Matrix.transpose_apply, Matrix.neg_apply] using
      congrArg (fun M : Spin => M c d) (h2 a b)
  have hBianchi (a b c d : Fin 4) :
      T a b c d + T b c a d + T c a b d = 0 := h3 a b c d
  have hA := hBianchi i j k l
  rw [hFirst k i j l] at hA
  have hB := hBianchi i j l k
  rw [hLast i j l k, hFirst l i j k] at hB
  have hC := hBianchi i k l j
  rw [hLast i k l j, hFirst l i k j, hLast i l k j, neg_neg] at hC
  have hD := hBianchi j k l i
  rw [hLast j k l i, hLast k l j i, hFirst l j k i, hLast j l k i, neg_neg] at hD
  change T i j k l = T k l i j
  linarith only [hA, hB, hC, hD]

include h1 h2 h3 in
theorem curvature_six_symm (p q : Fin 6) : curvatureSix R p q = curvatureSix R q p :=
  curvature_pair_exchange R h1 h2 h3 (diracPairFirst p) (diracPairSecond p)
    (diracPairFirst q) (diracPairSecond q)

include h1 h2 h3 in
theorem curvature_six_bianchi :
    curvatureSix R 0 3 + curvatureSix R 1 4 + curvatureSix R 2 5 = 0 := by
  have hReverse : R 2 0 3 1 = R 0 2 1 3 := by
    have hFirst := congrArg (fun M : Spin => M 3 1) (h1 2 0)
    have hLast := congrArg (fun M : Spin => M 1 3) (h2 0 2)
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hFirst hLast
    linarith only [hFirst, hLast]
  have h := h3 0 1 2 3
  rw [curvature_pair_exchange R h1 h2 h3 1 2 0 3, hReverse] at h
  change R 0 1 3 2 + R 0 2 1 3 + R 0 3 2 1 = 0
  linarith only [h]

theorem connectionField_bianchi (Γ : Connection Plane) (z : Plane)
    (h : ∀ᶠ x in 𝓝 z, ∀ v w, Γ x v w = Γ x w v)
    (hΓ : DifferentiableAt ℝ Γ z) :
    ∀ v w u, connectionField Γ z v w u + connectionField Γ z w u v +
      connectionField Γ z u v w = 0 := by
  have hEv (r v w : Plane) :
      fderiv ℝ (fun x => Γ x v w) z r = fderiv ℝ Γ z r v w := by
    have h1 := hΓ.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
    have h2 := h1.clm_apply (hasFDerivAt_const w z)
    rw [h2.fderiv]
    simp
  have hSymmD (r v w : Plane) : fderiv ℝ Γ z r v w = fderiv ℝ Γ z r w v := by
    have hh : (fun x => Γ x v w) =ᶠ[𝓝 z] (fun x => Γ x w v) :=
      h.mono fun x hx => hx v w
    rw [← hEv,← hEv,hh.fderiv_eq (𝕜 := ℝ)]
  have hSymm : ∀ v w, Γ z v w = Γ z w v := h.self_of_nhds
  intro v w u
  simp only [connectionField, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.mul_apply]
  rw [hSymmD v w u, hSymmD w v u, hSymmD u w v, hSymm w u, hSymm v u, hSymm w v]
  abel

#print axioms curvatureSix
#print axioms curvature_pair_exchange
#print axioms curvature_six_symm
#print axioms curvature_six_bianchi
#print axioms connectionField_bianchi

end Knot036.Chart
