import KnotHolonomy.ContractRevision20261029.ActualProductEndTimeJetReadout

/-! The literal time component of the same smooth physical one-form is
an original smooth boundary section. Global smooth extensions are used only
as local germs and are constructed internally from the actual time field. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualProductEndTimeComponent
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeProductEndFields NativeProductEndInverse
open NativeProductEndSmoothOneForm NativeProductEndCartan NativeEndTranslation
open NativeProductEndHilbertConnection NativeProductEndHilbertSpatial
open NativeEndParameterGeometry NativeReferenceCurvatureFromSolution
open KnotHolonomy.ContractRevision20261021.ActualProductEndTimeField
open KnotHolonomy.ContractRevision20261021.ActualProductEndMixedReadout

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

theorem actualTimeContraction_slice_contMDiff (side : Bool)
    (anchor : physicalEndOpen G side) (a : CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (t : Completion.PositiveTime) :
    ContMDiff (𝓡 3) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞
      (nativeProductEndHilbertSlice E side (actualTimeContraction E side anchor a) t) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro x
  let q := nativeProductEndSlicePoint G side t x
  obtain ⟨Z,hZ,heZ⟩ := nativeProductEndPushforward_globalExtension G side anchor
    (fun _ => (0,1)) (actualProductEndTimeLift_contMDiff (K := K) side) q ⟨(x.val,t),rfl⟩
  let TZ : Section E := fun r => oneFormLinear a r (Z r)
  have hTZ : SmoothSection E J TZ := originalOneForm_contraction_smooth E J a ha Z hZ
  have hgZ : ∀ᶠ r in 𝓝 q, TZ r = actualTimeContraction E side anchor a r := by
    filter_upwards [heZ] with r hr
    exact congrArg (oneFormLinear a r) hr
  have hg := actualHilbertSlice_germ E side t x TZ (actualTimeContraction E side anchor a) hgZ
  exact ((nativeProductEndHilbertSlice_contMDiff E J side TZ hTZ t) x).congr_of_eventuallyEq hg.symm

/-- Only the actual scalar component is packaged. Its smoothness above is
proved from the original smooth physical tensor, rather than assumed. -/
def actualProductEndTimeSmoothSection (side : Bool)
    (anchor : physicalEndOpen G side) (a : CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (t : Completion.PositiveTime) :
    ConeSmoothSection (ASDGeometry.endKnot (K := K) side) SU2HilbertTrace.HilbertSU2 :=
  ⟨nativeProductEndHilbertSlice E side (actualTimeContraction E side anchor a) t,
    (contMDiff_trivial_section_iff (𝓡 3) SU2HilbertTrace.HilbertSU2 _).mpr
      (actualTimeContraction_slice_contMDiff E J side anchor a ha t)⟩

theorem actualProductEndTimeSmoothSection_apply (side : Bool)
    (anchor : physicalEndOpen G side) (a : CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a)
    (t : Completion.PositiveTime)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) :
    actualProductEndTimeSmoothSection E J side anchor a ha t x =
      nativeProductEndHilbertSlice E side (actualTimeContraction E side anchor a) t x := rfl

#print axioms actualTimeContraction_slice_contMDiff
#print axioms actualProductEndTimeSmoothSection
end KnotHolonomy.ContractRevision20261029.ActualProductEndTimeComponent
end
