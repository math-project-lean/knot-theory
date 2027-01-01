import KnotHolonomy.ContractRevision20261031.ActualNormalTimeContinuous

/-!
Read the time contractions of two SAME physical boundary suspensions in
the SAME actual cover frame. Their real inner product is exactly the
original boundary scalar inner product times chi squared. Both actual
fiber isometries and the retained scalar sign are used explicitly.
SOURCE ONLY until matching native and recursive-axiom verification.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261031.ActualNormalScalarTimeGram
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ContractRevision20261020
open NativeCanonicalNormalTensor NativeProductEndSmoothOneForm NativeProductEndAdjointFrame
open NativeProductEndTangentBasis NativeEndTranslation NativeEndParameterGeometry
open NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndOneFormReadout
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261029
open ActualSupportedEndSuspension ActualEndSmoothTestReadout ActualEndSignedL2Readback
open ActualNormalCovariantMaximalWeak ActualNormalTransposeCovariantPairing
open ActualNormalTimeContinuous

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

include hS in
theorem actualSignedBoundarySuspension_time_coordinate
    (c : ℝ) (hc : c*c=1) (circle0 : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2)
      ((nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property)
      (actualSignedBoundarySuspension S c circle0 side anchor u chi
        (nativeProductEndPoint S.completion side p)
        (fun _ => actualParallelEndFrame S.completion nu circle0 side anchor 0
          (nativeProductEndPoint S.completion side p))) = c • (chi p.2.val • u p.1 0) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let alpha := actualSignedBoundarySuspension S c circle0 side anchor u chi
  have hh := congrArg (fun v : RealForm => v 0)
    (actualSignedBoundarySuspension_readback S hS c hc circle0 side anchor u chi p ht)
  change c • nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2)
    ((nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property)
    (oneFormLinear alpha (nativeProductEndPoint S.completion side p)
      (actualProductEndFrame S.completion nu circle0 side (p.1.val,p.2)
        ((nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property) 0)) =
      chi p.2.val • u p.1 0 at hh
  rw [oneFormLinear_apply,← actualParallelEndFrame_atPoint S.completion nu circle0 side anchor p 0] at hh
  have he := congrArg (fun v : HilbertSU2 => c • v) hh
  simpa only [smul_smul,hc,one_smul,alpha] using he

def actualNormalTimeContraction (s : Completion.Surface disk) (circle0 : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side) (T : CovariantTensor S.bundle 1)
    (z : Model 4) : AdjointModel :=
  nativeNormalTensorPullback S s T z
    (fun _ => actualNormalEndFrameExtension S hS s circle0 side anchor z 0)

/-- Same inverse covering differential, same physical time vector. -/
theorem actualNormalTimeContraction_physical
    (s : Completion.Surface disk) (circle0 : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side) (T : CovariantTensor S.bundle 1)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    actualNormalTimeContraction S hS s circle0 side anchor T z.val =
      (S.atlas.charts s).fiberIsometry z
        (T (coverPoint nu (S.atlas.charts s).chart z)
          (fun _ => actualParallelEndFrame S.completion nu circle0 side anchor 0
            (coverPoint nu (S.atlas.charts s).chart z))) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  unfold actualNormalTimeContraction
  simp only [actualNormalEndFrameExtension,dif_pos z.property,actualNormalEndFrameVector]
  exact actualNormalTensorPullback_preimage S hS s T z _

include hS in
/-- The exact real Gram pairing is preserved. In particular this can
compare eta with the already admitted original constant diagonal mode,
without identifying the atlas frame with the original global end frame. -/
theorem actualNormalScalarTime_inner_atPoint
    (s : Completion.Surface disk) (c : ℝ) (hc : c*c=1)
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (u v : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val)
    (hbase : nativeProductEndPoint S.completion side p = coverPoint nu (S.atlas.charts s).chart z) :
    inner ℝ
      (actualNormalTimeContraction S hS s circle0 side anchor
        (actualSignedBoundarySuspension S c circle0 side anchor u chi) z.val)
      (actualNormalTimeContraction S hS s circle0 side anchor
        (actualSignedBoundarySuspension S c circle0 side anchor v chi) z.val) =
      (chi p.2.val)^2 * inner ℝ (u p.1 0) (v p.1 0) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  rw [actualNormalTimeContraction_physical,actualNormalTimeContraction_physical,
    LinearIsometryEquiv.inner_map_map,← hbase]
  let E := nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2)
    ((nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property)
  rw [← E.inner_map_map]
  rw [actualSignedBoundarySuspension_time_coordinate S hS c hc circle0 side anchor u chi p ht,
    actualSignedBoundarySuspension_time_coordinate S hS c hc circle0 side anchor v chi p ht]
  simp only [real_inner_smul_left,real_inner_smul_right]
  calc
    _ = (c*c) * (chi p.2.val)^2 * inner ℝ (u p.1 0) (v p.1 0) := by ring
    _ = _ := by rw [hc,one_mul]

#print axioms actualSignedBoundarySuspension_time_coordinate
#print axioms actualNormalTimeContraction_physical
#print axioms actualNormalScalarTime_inner_atPoint
end KnotHolonomy.ContractRevision20261031.ActualNormalScalarTimeGram
end
