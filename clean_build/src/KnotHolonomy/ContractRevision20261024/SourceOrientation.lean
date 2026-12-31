import KnotHolonomy.Handoff20261011.TargetPositivePushOffOrientation

/-!
Actual orientation repair for the 2026-10-24 SOURCE epoch.

The old target surface positive-normal frame remains unchanged.  Its positive
determinant contains an extra minus on the normal vector and does not assert
that the ambient target chart preserves orientation.  Here the ambient frame
is computed without that extra minus, and the positive SOURCE normal variation
is constructed from the same existing carrier, actual sphere chart, and motion.

This file proves no linking/signature or ASD/index identification.
-/
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

run_cmd Lean.logInfo "SOURCE_ORIENTATION_MODULE_START"

namespace KnotHolonomy.ContractRevision20261024.SourceOrientation
open KnotHolonomy.Geometry KnotHolonomy.Family
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.KnotType
open DoubleTwistSeifertPositiveBandSurface
open KnotHolonomy.Handoff20261011.TargetSeifertPairing
open KnotHolonomy.Handoff20261011.TargetPositivePushOffOrientation
open SurfaceLocalGeometry
open OrientedSphereChart (E4)
open KnotNormalOrientation (rowFrame)

variable (m : ℕ) (hm : 0 < m)
local instance : ChartedSpace NativeHalfSpace (PositiveCarrier m hm) := positiveChartedSpace m hm
local instance : IsManifold (𝓡∂ 2) ∞ (PositiveCarrier m hm) := positive_isManifold m hm

/-- All four actual vectors are reflected; no normal vector is negated again. -/
theorem mirror_frame_det (x n v t : E4) :
    (rowFrame (TwoTermRationalNumerator.ambientPlaneMirror x)
      (TwoTermRationalNumerator.ambientPlaneMirror n)
      (TwoTermRationalNumerator.ambientPlaneMirror v)
      (TwoTermRationalNumerator.ambientPlaneMirror t)).det =
      -(rowFrame x n v t).det := by
  have h := mirror_reversed_normal_frame_det x n v t
  rw [rowFrame_det_neg_normal] at h
  simpa only [neg_neg] using congrArg Neg.neg h

/-- The genuine outward-first standard frame of the OLD target ambient chart. -/
def oldTargetStandardFrame (x : Space) : Matrix (Fin 4) (Fin 4) ℝ :=
  rowFrame (targetAmbientMap m hm x)
    (targetAmbientDerivative m hm x (Pi.single 0 1))
    (targetAmbientDerivative m hm x (Pi.single 1 1))
    (targetAmbientDerivative m hm x (Pi.single 2 1))

theorem oldTargetStandardFrame_det (x : Space) :
    (oldTargetStandardFrame m hm x).det = -(pullbackStandardFrame m hm x).det := by
  unfold oldTargetStandardFrame pullbackStandardFrame
  rw [targetAmbientMap_eq_mirror]
  simp_rw [targetAmbientDerivative_eq_mirror]
  exact mirror_frame_det _ _ _ _

/-- The ambient target chart is orientation reversing at EVERY actual point. -/
theorem oldTargetStandardFrame_det_neg (x : Space) :
    (oldTargetStandardFrame m hm x).det < 0 := by
  rw [oldTargetStandardFrame_det]
  exact neg_lt_zero.mpr (pullbackStandardFrame_det_pos m hm x)

run_cmd Lean.logInfo "SOURCE_ORIENTATION_FRAME_DONE"

/-- Actual positive raw normal time, before the OLD target reflection. -/
def sourceNormalOffset (ε : ℝ) (p : PositiveCarrier m hm) : S3 :=
  (originalSphereMotion m hm).final.symm
    (OrientedSphereChart.embedding (rawNormalOffset m hm ε p))

@[simp] theorem sourceNormalOffset_zero (p : PositiveCarrier m hm) :
    sourceNormalOffset m hm 0 p = DoubleTwistSeifertSphereBridge.originalEmbedding m hm p := by
  rw [DoubleTwistSeifertSphereBridge.originalEmbedding_same_pullback]
  simp only [sourceNormalOffset, rawNormalOffset_zero]

theorem sourceNormalOffset_joint_contMDiff :
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡∂ 2)) (𝓡 3) ∞
      (fun q : ℝ × PositiveCarrier m hm => sourceNormalOffset m hm q.1 q.2) :=
  (originalSphereMotion m hm).final.symm.contMDiff.comp
    (OrientedSphereChart.embedding.contMDiff.comp (rawNormalOffset_joint_contMDiff m hm))

/-- The positive-time velocity is the derivative of the actual SOURCE variation. -/
theorem sourceNormalOffset_ambient_hasDerivAt (p : PositiveCarrier m hm) :
    HasDerivAt (fun ε : ℝ => (sourceNormalOffset m hm ε p : E4))
      (pullbackAmbientDerivative m hm (p : Space) (positiveUnitNormal m hm p)) 0 := by
  have hmap := (((pullbackAmbientMap_contDiff m hm).differentiable (by simp)).differentiableAt
    (x := (p : Space))).hasFDerivAt
  have hmap' : HasFDerivAt (pullbackAmbientMap m hm)
      (pullbackAmbientDerivative m hm (p : Space)) (rawNormalOffset m hm 0 p) := by
    simpa only [pullbackAmbientDerivative, rawNormalOffset_zero] using hmap
  exact hmap'.comp_hasDerivAt 0 (rawNormalOffset_hasDerivAt m hm p 0)

run_cmd Lean.logInfo "SOURCE_ORIENTATION_VARIATION_DONE"

/-- SOURCE position, actual positive normal velocity and actual surface chart tangents. -/
def sourceChartNormalFrame
    (e : OpenPartialHomeomorph (PositiveCarrier m hm) NativeHalfSpace)
    (p : PositiveCarrier m hm) : Matrix (Fin 4) (Fin 4) ℝ :=
  let A := fderivWithin ℝ
    (PositiveSurfaceSphereBridge.rawChartInverse (positiveNativeInclusion m hm) e)
    (e.extend (𝓡∂ 2)).target ((e.extend (𝓡∂ 2)) p)
  rowFrame (pullbackAmbientMap m hm (p : Space))
    (pullbackAmbientDerivative m hm (p : Space) (positiveUnitNormal m hm p))
    (pullbackAmbientDerivative m hm (p : Space) (A normalVector))
    (pullbackAmbientDerivative m hm (p : Space) (A tangentVector))

theorem sourceChartNormalFrame_det
    (e : OpenPartialHomeomorph (PositiveCarrier m hm) NativeHalfSpace)
    (p : PositiveCarrier m hm) :
    (sourceChartNormalFrame m hm e p).det =
      (pullbackStandardFrame m hm (p : Space)).det *
        PositiveSurfaceSphereBridge.nativeChartDensity (positiveNativeInclusion m hm)
          (positiveUnitNormal m hm) e p :=
  rowFrame_linearMap_det (pullbackAmbientDerivative m hm (p : Space))
    (pullbackAmbientMap m hm (p : Space)) (positiveUnitNormal m hm p) _ _

/-- The positive SOURCE coorientation holds in every native oriented surface chart. -/
theorem sourceChartNormalFrame_det_pos
    (e : OpenPartialHomeomorph (PositiveCarrier m hm) NativeHalfSpace)
    (p : PositiveCarrier m hm)
    (he : e ∈ (DoubleTwistSeifertGenusUpper.actualSurface m hm).core.orientation.charts)
    (hp : p ∈ e.source) : 0 < (sourceChartNormalFrame m hm e p).det := by
  rw [sourceChartNormalFrame_det]
  exact mul_pos (pullbackStandardFrame_det_pos m hm (p : Space))
    (positiveCoorientedAtlas_density_pos m hm e p he hp)

theorem sourceNormalOffset_positive_coorientation (p : PositiveCarrier m hm) :
    ∃ e ∈ (DoubleTwistSeifertGenusUpper.actualSurface m hm).core.orientation.charts,
      p ∈ e.source ∧ 0 < (sourceChartNormalFrame m hm e p).det := by
  obtain ⟨e, he, hp⟩ := positiveCoorientedAtlas_covers m hm p
  exact ⟨e, he, hp, sourceChartNormalFrame_det_pos m hm e p he hp⟩

/-- The OLD target positive offset is the mirror of the SOURCE negative offset. -/
theorem oldTargetNormalOffset_eq_mirror_source_negative (ε : ℝ) (p : PositiveCarrier m hm) :
    targetNormalOffset m hm ε p =
      TwoTermRationalNumerator.spherePlaneMirror (sourceNormalOffset m hm (-ε) p) := rfl

run_cmd Lean.logInfo "SOURCE_ORIENTATION_PUBLIC_DONE"

/-! Current-context Data checks. Public contracts remain the original ten.
Each typed alias closes the entire function telescope; each equality pins the
actual original definition RHS. These are not new geometric assumptions. -/
private def data_oldTargetStandardFrame_type :
    ∀ (m : ℕ) (hm : 0 < m) (x : Space), Matrix (Fin 4) (Fin 4) ℝ :=
  @oldTargetStandardFrame

private def data_sourceNormalOffset_type :
    ∀ (m : ℕ) (hm : 0 < m) (ε : ℝ) (p : PositiveCarrier m hm), S3 :=
  @sourceNormalOffset

private def data_sourceChartNormalFrame_type :
    ∀ (m : ℕ) (hm : 0 < m)
      (e : OpenPartialHomeomorph (PositiveCarrier m hm) NativeHalfSpace)
      (p : PositiveCarrier m hm), Matrix (Fin 4) (Fin 4) ℝ :=
  @sourceChartNormalFrame

run_cmd Lean.logInfo "SOURCE_ORIENTATION_DATA_TYPES_DONE"

private theorem data_oldTargetStandardFrame_value :
    @oldTargetStandardFrame =
      (fun (m : ℕ) (hm : 0 < m) (x : Space) =>
        rowFrame (targetAmbientMap m hm x)
          (targetAmbientDerivative m hm x (Pi.single 0 1))
          (targetAmbientDerivative m hm x (Pi.single 1 1))
          (targetAmbientDerivative m hm x (Pi.single 2 1))) := rfl

private theorem data_sourceNormalOffset_value :
    @sourceNormalOffset =
      (fun (m : ℕ) (hm : 0 < m) (ε : ℝ) (p : PositiveCarrier m hm) =>
        (originalSphereMotion m hm).final.symm
          (OrientedSphereChart.embedding (rawNormalOffset m hm ε p))) := rfl

private theorem data_sourceChartNormalFrame_value :
    @sourceChartNormalFrame =
      (fun (m : ℕ) (hm : 0 < m) =>
        letI : ChartedSpace NativeHalfSpace (PositiveCarrier m hm) := positiveChartedSpace m hm
        letI : IsManifold (𝓡∂ 2) ∞ (PositiveCarrier m hm) := positive_isManifold m hm
        fun (e : OpenPartialHomeomorph (PositiveCarrier m hm) NativeHalfSpace)
          (p : PositiveCarrier m hm) =>
          let A := fderivWithin ℝ
            (PositiveSurfaceSphereBridge.rawChartInverse (positiveNativeInclusion m hm) e)
            (e.extend (𝓡∂ 2)).target ((e.extend (𝓡∂ 2)) p)
          rowFrame (pullbackAmbientMap m hm (p : Space))
            (pullbackAmbientDerivative m hm (p : Space) (positiveUnitNormal m hm p))
            (pullbackAmbientDerivative m hm (p : Space) (A normalVector))
            (pullbackAmbientDerivative m hm (p : Space) (A tangentVector))) := rfl

run_cmd Lean.logInfo "SOURCE_EOF"

end KnotHolonomy.ContractRevision20261024.SourceOrientation

attribute [local instance]
  KnotHolonomy.ContractRevision20261024.SourceOrientation.instChartedSpaceNativeHalfSpacePositiveCarrier
  KnotHolonomy.ContractRevision20261024.SourceOrientation.instIsManifoldRealEuclideanSpaceFinOfNatNatEuclideanHalfSpaceModelWithCornersEuclideanHalfSpaceSomeENatTopPositiveCarrier
