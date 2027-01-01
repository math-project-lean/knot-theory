import P053N12RawTargetOriginalNativePhysicalAlternating
import KnotHolonomy.ContractRevision20261021.ActualHodgeOrbifoldTensor

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix
namespace KnotHolonomy.P036OriginalNativeHodgeCoefficients
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeNormalCoverHodge
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P036OriginalNativePhysicalCore
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

/-- The original signed Hodge coefficients on the original full-native
atlas. Both branches are retained literal original coefficients. -/
def coefficient (i : OriginalNativeChart S) (z : Model 4) : Fin 6 → Fin 6 → ℝ :=
  match i with
  | Sum.inl p => actualNormalCoverHodgeCoefficient S p z
  | Sum.inr q => nativeChartHodgeCoefficient S.completion S.metricData.metric q z

theorem coefficient_contDiffOn (hS : S.GeometryConditions) (i : OriginalNativeChart S)
    (k l : Fin 6) :
    ContDiffOn ℝ ∞ (fun z => coefficient S i z k l) ((originalNativeAtlas S).domain i) := by
  cases i with
  | inl p => exact actualNormalCoverHodgeCoefficient_contDiffOn S hS p k l
  | inr q =>
    apply (nativeChartHodgeCoefficient_contDiffOn S.completion S.metricData.metric q k l).mono
    intro z hz
    exact (by simpa [extChartAt] using hz.1)

/-- Six physical coefficients in the actual original tangent and colour
frames at a particular off-axis lift. -/
def nativeSixAt (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i)
    (F : (TangentSpace (𝓡 4) (originalNativePoint S i z)) [⋀^Fin 2]→L[ℝ]
      ASDAdjoint.Fiber S.bundle (originalNativePoint S i z)) (k : Fin 6) :
    ASDAdjoint.AdjointModel :=
  originalNativeFrame S i z
    (actualTwoFormFrameCoefficient F
      (fun a => originalNativeTangent S i z (EuclideanSpace.basisFun (Fin 4) ℝ a)) k)

/-- Original physical Hodge readback, with its original orientation sign,
not an independently chosen native Hodge operator. -/
theorem physicalHodge_nativeSixAt (hS : S.GeometryConditions)
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i)
    (F : (TangentSpace (𝓡 4) (originalNativePoint S i z)) [⋀^Fin 2]→L[ℝ]
      ASDAdjoint.Fiber S.bundle (originalNativePoint S i z)) (k : Fin 6) :
    nativeSixAt S i z
        (ASDGeometry.hodgeAt S.completion S.metricData.metric (originalNativePoint S i z) F) k =
      ∑ l, coefficient S i z.val k l • nativeSixAt S i z F l := by
  cases i with
  | inl p =>
    let w : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart :=
      ⟨z.val, z.property⟩
    change originalNativeFrame S (Sum.inl p) z
      (actualTwoFormFrameCoefficient
        (ASDGeometry.hodgeAt S.completion S.metricData.metric
          (ASDAdjoint.coverPoint nu (S.atlas.charts p).chart w) F)
        (fun a => ASDAdjoint.coverTangent nu (S.atlas.charts p).chart w
          (EuclideanSpace.basisFun (Fin 4) ℝ a)) k) =
      ∑ l, actualNormalCoverHodgeCoefficient S p z.val k l •
        originalNativeFrame S (Sum.inl p) z
          (actualTwoFormFrameCoefficient F
            (fun a => ASDAdjoint.coverTangent nu (S.atlas.charts p).chart w
              (EuclideanSpace.basisFun (Fin 4) ℝ a)) l)
    rw [actualHodgeAt_coverCoefficients S hS p w F k]
    simp only [map_sum, map_smul]
    rfl
  | inr q =>
    have hz : z.val ∈ (extChartAt (𝓡 4) q).target := by
      simpa [extChartAt] using z.property.1.1
    change originalNativeFrame S (Sum.inr q) z
      (actualTwoFormFrameCoefficient
        (ASDGeometry.hodgeAt S.completion S.metricData.metric
          ((extChartAt (𝓡 4) q).symm z.val) F) (chartFrame q z.val) k) =
      ∑ l, nativeChartHodgeCoefficient S.completion S.metricData.metric q z.val k l •
        originalNativeFrame S (Sum.inr q) z
          (actualTwoFormFrameCoefficient F (chartFrame q z.val) l)
    rw [nativeHodgeAt_chartCoefficients S.completion S.metricData.metric q z.val hz F k]
    simp only [map_sum, map_smul]

def nativeSixCoefficients (F : ASDClosedGraph.TwoForm S.bundle)
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) : Fin 6 → ASDAdjoint.AdjointModel :=
  nativeSixAt S i z (F (originalNativePoint S i z))

theorem physicalHodge_nativeSix (hS : S.GeometryConditions)
    (F : ASDClosedGraph.TwoForm S.bundle)
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) (k : Fin 6) :
    nativeSixCoefficients S
        (fun q => ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q)) i z k =
      ∑ l, coefficient S i z.val k l • nativeSixCoefficients S F i z l :=
  physicalHodge_nativeSixAt S hS i z (F (originalNativePoint S i z)) k

theorem physicalAlternating_nativeSix
    (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 2)
    (Ro : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 2)
    (s : OriginalAlternatingCore S Ra)
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) (k : Fin 6) :
    nativeSixCoefficients S (physicalAlternating S Ra s) i z k =
      actualTwoFormFrameCoefficient (s.val i z.val) (EuclideanSpace.basisFun (Fin 4) ℝ) k := by
  have h := physicalAlternating_nativeRead S Ra Ro s i z
    ![EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairFirst k),
      EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairSecond k)]
  have hv : (fun j : Fin 2 => originalNativeTangent S i z
      (![EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairFirst k),
          EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairSecond k)] j)) =
      ![originalNativeTangent S i z (EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairFirst k)),
        originalNativeTangent S i z (EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairSecond k))] := by
    funext j
    fin_cases j <;> rfl
  rw [hv] at h
  exact h

#print axioms coefficient_contDiffOn
#print axioms physicalHodge_nativeSixAt
#print axioms physicalHodge_nativeSix
#print axioms physicalAlternating_nativeSix
end KnotHolonomy.P036OriginalNativeHodgeCoefficients
