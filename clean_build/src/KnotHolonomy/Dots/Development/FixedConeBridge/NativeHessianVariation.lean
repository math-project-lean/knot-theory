import KnotHolonomy.Dots.Development.FixedConeBridge.NativeConnectionVariation

/-! The original smooth native Hessian, evaluated in its actual physical cone frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection
attribute [local instance] LieRing.ofAssociativeRing

variable (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
  (A A' : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2) (hA' : ∀ p v, A' p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (hreg' : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A' z.proj z.2))

/-- The positive ordinary-divergence row of the genuine spatial Hessian. -/
theorem nativeHessian_connection_difference_gauge (u : SmoothExtended K) (p : Complement K) :
    (nativeConeExtendedHessian K hnu z₀ A' hA' hreg' u).1 p -
        (nativeConeExtendedHessian K hnu z₀ A hA hreg u).1 p =
      ∑ j : Fin 3, SU2HolderBracket.bracket
        (nativeMatrixOneForm K A' hA' p (patchedConeFrame K nu z₀ p j) -
          nativeMatrixOneForm K A hA p (patchedConeFrame K nu z₀ p j))
        (u.2 p (patchedConeFrame K nu z₀ p j)) :=
  nativeDivergence_connection_difference K A A' hA hA' hreg hreg' hnu z₀ u.2 p

/-- The actual negative-gradient plus Hodge-curl rows, with genuine frame and signs. -/
theorem nativeHessian_connection_difference_frame (u : SmoothExtended K) (p : Complement K)
    (j : Fin 3) :
    (nativeConeExtendedHessian K hnu z₀ A' hA' hreg' u).2 p (patchedConeFrame K nu z₀ p j) -
        (nativeConeExtendedHessian K hnu z₀ A hA hreg u).2 p (patchedConeFrame K nu z₀ p j) =
      -SU2HolderBracket.bracket
          (nativeMatrixOneForm K A' hA' p (patchedConeFrame K nu z₀ p j) -
            nativeMatrixOneForm K A hA p (patchedConeFrame K nu z₀ p j)) (u.1 p) +
        SU2HolderBracket.bracket
          (nativeMatrixOneForm K A' hA' p (patchedConeFrame K nu z₀ p (coneHodgeFirst j)) -
            nativeMatrixOneForm K A hA p (patchedConeFrame K nu z₀ p (coneHodgeFirst j)))
          (u.2 p (patchedConeFrame K nu z₀ p (coneHodgeSecond j))) -
        SU2HolderBracket.bracket
          (nativeMatrixOneForm K A' hA' p (patchedConeFrame K nu z₀ p (coneHodgeSecond j)) -
            nativeMatrixOneForm K A hA p (patchedConeFrame K nu z₀ p (coneHodgeSecond j)))
          (u.2 p (patchedConeFrame K nu z₀ p (coneHodgeFirst j))) := by
  change (-hilbertNativeAdjointConnection (𝓡 3) A' hA' u.1 p (patchedConeFrame K nu z₀ p j) +
      patchedConeHodgeTwo K nu z₀ p
        (nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A' hA') u.2 p)
        (patchedConeFrame K nu z₀ p j)) -
    (-hilbertNativeAdjointConnection (𝓡 3) A hA u.1 p (patchedConeFrame K nu z₀ p j) +
      patchedConeHodgeTwo K nu z₀ p
        (nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A hA) u.2 p)
        (patchedConeFrame K nu z₀ p j)) = _
  rw [patchedConeHodgeTwo_frame K hnu, patchedConeHodgeTwo_frame K hnu]
  have hc := nativeHilbertConnection_difference K A A' hA hA' u.1 p
    (patchedConeFrame K nu z₀ p j)
  have hd := nativeSmoothD1_connection_difference K A A' hA hA' u.2 p
    (patchedConeFrame K nu z₀ p (coneHodgeFirst j))
    (patchedConeFrame K nu z₀ p (coneHodgeSecond j))
  rw [sub_eq_iff_eq_add.mp hc, sub_eq_iff_eq_add.mp hd]
  abel

end KnotHolonomy.Dots.Development.FixedConeBridge
