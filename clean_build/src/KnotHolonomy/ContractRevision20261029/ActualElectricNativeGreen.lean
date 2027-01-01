import KnotHolonomy.ContractRevision20261020.NativeConeHessianMaximalGraph

set_option maxHeartbeats 8000000

/-! The SAME native Hessian admits all smooth electric slices against
the ORIGINAL compact smooth tests. Only the test is compact; the electric
slice is not silently cut off, and its scalar Hessian output is retained. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualElectricNativeGreen
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261020.NativeFredholm

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

/-- The actual full Green formula for an arbitrary smooth electric
one-form and the SAME original compact smooth test. It includes genuine
integrability of both original geometric pairings. -/
theorem nativeElectricSmooth_Green_compact_test
    (alpha : ConeSmoothOneForm K HilbertSU2)
    (v : ConeSmoothSection K HilbertSU2 × ConeSmoothOneForm K HilbertSU2)
    (hv : HasCompactSupport (fun p => fiberCoordinates K nu z0 p (v.1 p,v.2 p))) :
    let B := nativeConeExtendedHessian K hnu.ne' z0 A hA hreg
    let U : ConeSmoothSection K HilbertSU2 × ConeSmoothOneForm K HilbertSU2 := (0,alpha)
    let L := fun p => extendedInner K nu z0 p ((B U).1 p,(B U).2 p) (v.1 p,v.2 p)
    let R := fun p => extendedInner K nu z0 p (U.1 p,U.2 p) ((B v).1 p,(B v).2 p)
    Integrable L (patchedConeMeasure K nu) ∧ Integrable R (patchedConeMeasure K nu) ∧
      (∫ p, L p ∂patchedConeMeasure K nu) = ∫ p, R p ∂patchedConeMeasure K nu := by
  dsimp only
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
  let B := nativeConeExtendedHessian K hnu.ne' z0 A hA hreg
  let U : ConeSmoothSection K HilbertSU2 × ConeSmoothOneForm K HilbertSU2 := (0,alpha)
  let mu := patchedConeMeasure K nu
  let f := fun p => nativeConeOneFormInner K nu z0 p (nativeSmoothD0 cov hcov v.1 p) (alpha p)
  let g := fun p => inner ℝ (v.1 p) (coneSmoothCoordinateDivergence K hnu.ne' z0 cov hcov alpha p)
  let c := fun p => nativeConeOneFormInner K nu z0 p (v.2 p) (nativeSmoothHodgeD1 K hnu.ne' z0 cov hcov alpha p)
  let d := fun p => nativeConeOneFormInner K nu z0 p (alpha p) (nativeSmoothHodgeD1 K hnu.ne' z0 cov hcov v.2 p)
  obtain ⟨hv0,hv1⟩ := nativeConePair_components_hasCompactSupport K hnu.ne' z0 v hv
  obtain ⟨hf,hg,hfg⟩ := nativeConeGaugeGreen_integral K hnu z0 A hA hreg v.1 alpha hv0
  obtain ⟨hc,hd,hcd⟩ := nativeConeCurlGreen_integral K hnu z0 A hA hreg v.2 alpha hv1
  change Integrable f mu at hf
  change Integrable g mu at hg
  change Integrable c mu at hc
  change Integrable d mu at hd
  change (∫ p, f p ∂mu) = -(∫ p, g p ∂mu) at hfg
  change (∫ p, c p ∂mu) = ∫ p, d p ∂mu at hcd
  have hR : (fun p => extendedInner K nu z0 p (U.1 p,U.2 p) ((B v).1 p,(B v).2 p)) =
      (fun p => -f p+d p) := by
    funext p
    rw [nativeConeExtendedHessian_pairing]
    change inner ℝ (0 : HilbertSU2) _-f p+d p = -f p+d p
    rw [inner_zero_left,zero_sub]
  have hL : (fun p => extendedInner K nu z0 p ((B U).1 p,(B U).2 p) (v.1 p,v.2 p)) =
      (fun p => g p+c p) := by
    funext p
    calc
      _ = extendedInner K nu z0 p (v.1 p,v.2 p) ((B U).1 p,(B U).2 p) := by
        rw [← fiberCoordinates_inner K hnu.ne',← fiberCoordinates_inner K hnu.ne']
        exact real_inner_comm _ _
      _ = _ := by
        rw [nativeConeExtendedHessian_pairing]
        change g p-nativeConeOneFormInner K nu z0 p
          (nativeSmoothD0 cov hcov (0 : ConeSmoothSection K HilbertSU2) p) (v.2 p)+c p = g p+c p
        rw [map_zero]
        change g p-nativeConeOneFormInner K nu z0 p (0 : NativeOneForm K p) (v.2 p)+c p = g p+c p
        simp only [nativeConeOneFormInner,zero_apply,inner_zero_left,Finset.sum_const_zero,sub_zero]
  rw [hL,hR]
  refine ⟨hg.add hc,hf.neg.add hd,?_⟩
  change (∫ p, g p+c p ∂mu) = ∫ p, -f p+d p ∂mu
  rw [integral_add hg hc,integral_add (f := fun p => -f p) hf.neg hd,integral_neg,hfg,hcd,neg_neg]

#print axioms nativeElectricSmooth_Green_compact_test
end KnotHolonomy.ContractRevision20261029.ActualElectricNativeGreen
end
