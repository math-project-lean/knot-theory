import KnotHolonomy.Dots.Development.GaugeGeometry.NativeOriginalFlatComplex
import KnotHolonomy.Dots.Development.SphereIntegration.ConeHessianGreen

/-! Literal flatness of the original boundary connection makes the SAME
tagged Hilbert native differential a complex.  The fixed coefficient CLE
intertwines genuine derivatives of smooth sections; no domain identity is
inferred from the smooth statement. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold NormedSpace FiberBundle MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.NativeHilbertFlatComplex
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections
open SingularAnalysis SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

variable (K : Representative)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

private def hilbertSectionToActual (sigma : ConeSmoothSection K HilbertSU2) :
    ConeSmoothSection K su2 :=
  ⟨fun p => toActual (sigma p),
    (contMDiff_trivial_section_iff (𝓡 3) su2 _).mpr
      (toActual.contDiff.comp_contMDiff
        ((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp sigma.contMDiff))⟩

/-- The genuine smooth exterior square is transported through the fixed
Hilbert-to-actual coefficient equivalence.  Actual local vector-field
extensions supply differentiability for the Koszul formula. -/
theorem nativeHilbert_D1_D0_toActual
    (sigma : ConeSmoothSection K HilbertSU2) (p : Complement K)
    (v w : TangentSpace (𝓡 3) p) :
    toActual (nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A hA)
      (nativeSmoothD0 (hilbertNativeAdjointConnection (𝓡 3) A hA)
        (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) sigma) p v w) =
    nativeSmoothD1 (nativeAdjointConnection (𝓡 3) A hA)
      (nativeSmoothD0 (nativeAdjointConnection (𝓡 3) A hA)
        (nativeAdjointConnection_contMDiff (𝓡 3) A hA hreg)
        (hilbertSectionToActual K sigma)) p v w := by
  let alpha := nativeSmoothD0 (hilbertNativeAdjointConnection (𝓡 3) A hA)
    (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) sigma
  let beta := nativeSmoothD0 (nativeAdjointConnection (𝓡 3) A hA)
    (nativeAdjointConnection_contMDiff (𝓡 3) A hA hreg)
    (hilbertSectionToActual K sigma)
  have hd (q : Complement K) (u : TangentSpace (𝓡 3) q) :
      toActual (alpha q u) = beta q u := by
    exact hilbertNativeAdjointConnection_toActual (𝓡 3) A hA sigma q u
      ((mdifferentiableAt_trivial_section_iff (𝓡 3) HilbertSU2 sigma q).mp
        sigma.mdifferentiableAt)
  have hv := alpha.mdifferentiableAt.clm_bundle_apply
    (mdifferentiableAt_extend (𝓡 3) (EuclideanSpace ℝ (Fin 3)) v)
  have hw := alpha.mdifferentiableAt.clm_bundle_apply
    (mdifferentiableAt_extend (𝓡 3) (EuclideanSpace ℝ (Fin 3)) w)
  change toActual (nativeSmoothD1 _ alpha p v w) = nativeSmoothD1 _ beta p v w
  rw [nativeSmoothD1_apply,nativeSmoothD1_apply,
    nativeCovariantExteriorDerivative_apply_extend,nativeCovariantExteriorDerivative_apply_extend,
    map_sub,map_sub,
    hilbertNativeAdjointConnection_toActual (𝓡 3) A hA _ p v
      ((mdifferentiableAt_trivial_section_iff (𝓡 3) HilbertSU2 _ p).mp hw),
    hilbertNativeAdjointConnection_toActual (𝓡 3) A hA _ p w
      ((mdifferentiableAt_trivial_section_iff (𝓡 3) HilbertSU2 _ p).mp hv)]
  simp only [hd]

/-- The original flat connection, with no new curvature assumption in the
Hilbert realization, gives the actual square-zero identity. -/
theorem nativeHilbert_D1_D0_eq_zero_of_flat
    (hflat : ∀ p, complementCurvature K A p = 0)
    (sigma : ConeSmoothSection K HilbertSU2) :
    nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A hA)
      (nativeSmoothD0 (hilbertNativeAdjointConnection (𝓡 3) A hA)
        (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) sigma) = 0 := by
  funext p
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  apply toActual.injective
  rw [nativeHilbert_D1_D0_toActual K A hA hreg sigma p v w]
  have he := congrArg (fun L => L (hilbertSectionToActual K sigma) p v w)
    (nativeOriginal_smoothD1_comp_smoothD0_of_flat K A hA hreg hflat)
  simpa using he

/-- Curl of the genuine native gradient vanishes for the original literal
flat connection, on the unchanged native smooth section carriers. -/
theorem nativeHilbert_HodgeD1_D0_eq_zero_of_flat
    {nu : ℝ} (hnu : nu ≠ 0) (z0 : Circle)
    (hflat : ∀ p, complementCurvature K A p = 0)
    (sigma : ConeSmoothSection K HilbertSU2) :
    nativeSmoothHodgeD1 K hnu z0 (hilbertNativeAdjointConnection (𝓡 3) A hA)
      (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg)
      (nativeSmoothD0 (hilbertNativeAdjointConnection (𝓡 3) A hA)
        (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) sigma) = 0 := by
  apply ContMDiffSection.ext
  intro p
  apply ContinuousLinearMap.ext
  intro v
  rw [nativeSmoothHodgeD1_apply,nativeHilbert_D1_D0_eq_zero_of_flat K A hA hreg hflat sigma]
  simp [patchedConeHodgeTwo_apply]

#print axioms nativeHilbert_D1_D0_toActual
#print axioms nativeHilbert_D1_D0_eq_zero_of_flat
#print axioms nativeHilbert_HodgeD1_D0_eq_zero_of_flat
end KnotHolonomy.ContractRevision20261029.NativeHilbertFlatComplex
end
