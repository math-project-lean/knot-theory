import KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndTransport
import KnotHolonomy.ContractRevision20261025.NativeActualNormalMapFlowBundle
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
The actual original tube curves solve the vector field of the constructed
relative transport. The field equation retains the original closed radius;
time-one existence and equality hold on the entire original open tube, at
every original nonnegative end time, with no time translation or radius cut.

The initial tangent vector is the actual tube normal velocity. Identifying
it with a chosen representative of the normal quotient is a separate task.
This file does not assert that missing identification or a tubular embedding.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold TauCeti
open scoped Topology ContDiff Manifold Bundle
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.Completion
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotExterior
open KnotHolonomy.Family.KnotTubeRadiusExtension
open KnotHolonomy.ContractRevision20261025.NativeActualClosedEndTubeRegion
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261025.NativeOriginalSeamMetric
open KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates
open KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTangentTransport
open KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndTransport
open KnotHolonomy.ContractRevision20261025.NativeParameterizedTransportFlow
open KnotHolonomy.ContractRevision20261025.NativeActualTimeOneMap

local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2

attribute [local instance] Complex.finrank_real_complex_fact

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndFlow.endRadialSource,
    `KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndFlow.endRadialCurve,
    `KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndFlow.endRadialSource_mem_source,
    `KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndFlow.endRadialCurve_mem_closed,
    `KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndFlow.endRadialCurve_zero,
    `KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndFlow.wholeSeamInverse_inverse_apply,
    `KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndFlow.endRadialVector,
    `KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndFlow.endRadialTangentParameter,
    `KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndFlow.endRadialVector_eq_mfderiv,
    `KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndFlow.endRadialCurve_hasMFDerivAt,
    `KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndFlow.endRadial_field_eq_closed,
    `KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndFlow.endRadialCurve_isMIntegralCurveOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndFlow.endRadialLift_isMIntegralCurveOn,
    `KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndFlow.exists_originalRadius_flow_interval,
    `KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndFlow.timeOne_eq_originalEndTube
  ] do
    if env.contains name then
      throwError "Actual relative end-flow declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndFlow

variable {K : Representative} {d : ImmersedDisk K}

def endRadialSource (d : ImmersedDisk K) (c : Circle) (t : EndTime)
    (v : N2) (a : ℝ) : Source × SeamTime d :=
  ((c, a • v), seamTimeOfEndTime d t)

def endRadialCurve (d : ImmersedDisk K) (side : Bool) (c : Circle)
    (t : EndTime) (v : N2) (a : ℝ) : Ambient d :=
  wholeSeamTubeMap d side (endRadialSource d c t v a)

theorem endRadialSource_mem_source (G : Geometry d) (side : Bool)
    (c : Circle) (t : EndTime) (v : N2) (a : ℝ)
    (ha : ‖a • v‖ ≤ tubeRadius (endKnot (K := K) side)) :
    endRadialSource d c t v a ∈ (wholeSeamTubeHomeomorph G side).source := by
  rw [wholeSeamTubeHomeomorph_source]
  refine ⟨?_, mem_univ _⟩
  change ‖a • v‖ < extendedRadius (endKnot (K := K) side)
  exact lt_of_le_of_lt ha (tubeRadius_lt_extendedRadius _)

theorem endRadialCurve_mem_closed (d : ImmersedDisk K) (side : Bool)
    (c : Circle) (t : EndTime) (v : N2) (a : ℝ)
    (ha : ‖a • v‖ ≤ tubeRadius (endKnot (K := K) side)) :
    endRadialCurve d side c t v a ∈ actualClosedEndTube d side := by
  rw [actualClosedEndTube_eq_range]
  let z : ClosedTubeSource (endKnot (K := K) side) := ⟨(c, a • v), ha⟩
  refine ⟨(z, t), ?_⟩
  exact (wholeSeamTube_nonnegative_time d side (c, a • v) t).symm

theorem endRadialCurve_zero (d : ImmersedDisk K) (side : Bool)
    (c : Circle) (t : EndTime) (v : N2) :
    endRadialCurve d side c t v 0 =
      originalEndWithZero d side (endKnot (K := K) side c, t) := by
  change wholeSeamTubeMap d side ((c, (0 : ℝ) • v), seamTimeOfEndTime d t) = _
  rw [zero_smul, wholeSeamTube_nonnegative_time, tubeMap_zero]

/-- The inverse derivative used in the actual transport is precisely the
derivative of the actual original tube map, throughout its proved source. -/
theorem wholeSeamInverse_inverse_apply (G : Geometry d) (side : Bool)
    (z : Source × SeamTime d) (hz : z ∈ (wholeSeamTubeHomeomorph G side).source)
    (u : TangentSpace wholeSeamTubeModel z) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (wholeSeamInverseDerivative G side (wholeSeamTubeMap d side z)).inverse u =
      mfderiv wholeSeamTubeModel (𝓡 4) (wholeSeamTubeMap d side) z u := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let H := wholeSeamTubeHomeomorph G side
  have ht : H z ∈ H.target := H.map_source hz
  have hH : MDifferentiableAt wholeSeamTubeModel (𝓡 4) H z :=
    (wholeSeamTubeMap_contMDiff G side).mdifferentiable (by simp) z
  have hI : MDifferentiableAt (𝓡 4) wholeSeamTubeModel H.symm (H z) :=
    ((wholeSeamTubeHomeomorph_symm_contMDiffOn G side).contMDiffAt
      (H.open_target.mem_nhds ht)).mdifferentiableAt (by simp)
  have he : H.symm ∘ H =ᶠ[𝓝 z] id := by
    filter_upwards [H.open_source.mem_nhds hz] with y hy
    exact H.left_inv hy
  apply (wholeSeamInverseDerivative_isInvertible G side _ ht).inverse_apply_eq.mpr
  have hc := mfderiv_comp_apply z hI hH u
  rw [he.mfderiv_eq, mfderiv_id] at hc
  exact hc

/-- Actual ambient pure normal velocity of the original whole tube. -/
def endRadialVector (G : Geometry d) (side : Bool) (v : N2) (x : Ambient d) :
    letI := G.ambientCharts
    TangentSpace (𝓡 4) x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (wholeSeamInverseDerivative G side x).inverse
    ((0, (NormedSpace.fromTangentSpace (𝕜 := ℝ)
      ((wholeSeamTubeHomeomorph G side).symm x).1.2).symm v), 0)

def endRadialTangentParameter (G : Geometry d) (side : Bool) (c : Circle)
    (t : EndTime) (v : N2) :
    letI := G.ambientCharts
    TangentBundle (𝓡 4) (Ambient d) := by
  letI := G.ambientCharts
  exact TotalSpace.mk' (Model 4) (endRadialCurve d side c t v 0)
    (endRadialVector G side v (endRadialCurve d side c t v 0))

theorem endRadialVector_eq_mfderiv (G : Geometry d) (side : Bool)
    (c : Circle) (t : EndTime) (v : N2) (a : ℝ)
    (ha : ‖a • v‖ ≤ tubeRadius (endKnot (K := K) side)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    endRadialVector G side v (endRadialCurve d side c t v a) =
      mfderiv wholeSeamTubeModel (𝓡 4) (wholeSeamTubeMap d side)
        (endRadialSource d c t v a)
        ((0, (NormedSpace.fromTangentSpace (𝕜 := ℝ) (a • v)).symm v), 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hz := endRadialSource_mem_source G side c t v a ha
  have hi := (wholeSeamTubeHomeomorph G side).left_inv hz
  unfold endRadialVector
  change (wholeSeamInverseDerivative G side
    (wholeSeamTubeHomeomorph G side (endRadialSource d c t v a))).inverse
      ((0, (NormedSpace.fromTangentSpace (𝕜 := ℝ)
        ((wholeSeamTubeHomeomorph G side).symm
          (wholeSeamTubeHomeomorph G side (endRadialSource d c t v a))).1.2).symm v), 0) = _
  rw [hi]
  exact wholeSeamInverse_inverse_apply G side _ hz _

theorem endRadialCurve_hasMFDerivAt (G : Geometry d) (side : Bool)
    (c : Circle) (t : EndTime) (v : N2) (a : ℝ)
    (ha : ‖a • v‖ ≤ tubeRadius (endKnot (K := K) side)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) (endRadialCurve d side c t v) a
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (endRadialVector G side v (endRadialCurve d side c t v a))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hn : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, N2) (fun s : ℝ => s • v) a
      ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
    simpa only [id_eq, one_smul, ContinuousLinearMap.smulRight_one_eq_toSpanSingleton] using
      ((hasDerivAt_id a).smul_const v).hasFDerivAt.hasMFDerivAt
  have hs := ((hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 1) c a).prodMk hn).prodMk
    (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (seamTimeOfEndTime d t) a)
  have hH := ((wholeSeamTubeMap_contMDiff G side).mdifferentiable (by simp)
    (endRadialSource d c t v a)).hasMFDerivAt
  have hc := hH.comp a hs
  apply hc.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro r
  rw [endRadialVector_eq_mfderiv G side c t v a ha]
  let D := mfderiv wholeSeamTubeModel (𝓡 4) (wholeSeamTubeMap d side)
    (endRadialSource d c t v a)
  let b : ℝ := NormedSpace.fromTangentSpace (𝕜 := ℝ) a r
  let u : TangentSpace wholeSeamTubeModel (endRadialSource d c t v a) :=
    ((0, (NormedSpace.fromTangentSpace (𝕜 := ℝ) (a • v)).symm v), 0)
  change D ((0, (NormedSpace.fromTangentSpace (𝕜 := ℝ) (a • v)).symm (b • v)), 0) =
    b • D u
  rw [← map_smul D b u]
  apply congrArg D
  change (((0 : TangentSpace (𝓡 1) c),
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (a • v)).symm (b • v)),
      (0 : TangentSpace 𝓘(ℝ, ℝ) (seamTimeOfEndTime d t))) =
    ((b • (0 : TangentSpace (𝓡 1) c),
      b • (NormedSpace.fromTangentSpace (𝕜 := ℝ) (a • v)).symm v),
      b • (0 : TangentSpace 𝓘(ℝ, ℝ) (seamTimeOfEndTime d t)))
  simp only [map_smul, smul_zero]

/-- This equality covers the original CLOSED radius, at every original
nonnegative end time. No final end-map equality is assumed. -/
theorem endRadial_field_eq_closed (G : Geometry d) (side : Bool)
    (c : Circle) (t : EndTime) (v : N2) (a : ℝ)
    (ha : ‖a • v‖ ≤ tubeRadius (endKnot (K := K) side)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    transportVectorField (actualRelativeEndTransport G)
        (endRadialTangentParameter G side c t v) (endRadialCurve d side c t v a) =
      endRadialVector G side v (endRadialCurve d side c t v a) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hzero : ‖(0 : ℝ) • v‖ ≤ tubeRadius (endKnot (K := K) side) := by
    simpa only [zero_smul, norm_zero] using (tubeRadius_pos (endKnot (K := K) side)).le
  have hp := endRadialCurve_mem_closed d side c t v 0 hzero
  have hx := endRadialCurve_mem_closed d side c t v a ha
  change actualRelativeEndTransport G (endRadialCurve d side c t v 0)
      (endRadialCurve d side c t v a)
      (endRadialVector G side v (endRadialCurve d side c t v 0)) = _
  rw [actualRelativeEndTransport_eq_wholeSeam G side _ _ hp hx]
  exact wholeSeamTransport_normal G side _ _
    (wholeSeamTube_closed_end_subset_target G side hp) v

theorem endRadialCurve_isMIntegralCurveOn (G : Geometry d) (side : Bool)
    (c : Circle) (t : EndTime) (v : N2) (s : Set ℝ)
    (hs : ∀ a ∈ s, ‖a • v‖ ≤ tubeRadius (endKnot (K := K) side)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    IsMIntegralCurveOn (I := 𝓡 4) (endRadialCurve d side c t v)
      (transportVectorField (actualRelativeEndTransport G)
        (endRadialTangentParameter G side c t v)) s := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro a ha
  rw [endRadial_field_eq_closed G side c t v a (hs a ha)]
  exact (endRadialCurve_hasMFDerivAt G side c t v a (hs a ha)).hasMFDerivWithinAt

theorem endRadialLift_isMIntegralCurveOn (G : Geometry d) (side : Bool)
    (c : Circle) (t : EndTime) (v : N2) (s : Set ℝ)
    (hs : ∀ a ∈ s, ‖a • v‖ ≤ tubeRadius (endKnot (K := K) side)) :
    letI : TopologicalSpace (Ambient d) :=
      (fun {s : TopologicalSpace (Ambient d)} (_ : @T2Space (Ambient d) s) => s) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    IsMIntegralCurveOn (I := (𝓡 4).tangent.prod (𝓡 4))
      (fun a => (endRadialTangentParameter G side c t v, endRadialCurve d side c t v a))
      (liftedTransportVectorField (actualRelativeEndTransport G)) s := by
  letI : TopologicalSpace (Ambient d) :=
    (fun {s : TopologicalSpace (Ambient d)} (_ : @T2Space (Ambient d) s) => s) G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hcurve := endRadialCurve_isMIntegralCurveOn G side c t v s hs
  intro a ha
  have hd := (hasMFDerivWithinAt_const (I := 𝓘(ℝ, ℝ))
    (I' := (𝓡 4).tangent) (endRadialTangentParameter G side c t v) s a).prodMk
      (hcurve a ha)
  apply hd.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro r
  change (0, (NormedSpace.fromTangentSpace (𝕜 := ℝ) a r) •
      transportVectorField (actualRelativeEndTransport G)
        (endRadialTangentParameter G side c t v) (endRadialCurve d side c t v a)) =
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) a r) •
      (0 : TangentSpace (𝓡 4).tangent (endRadialTangentParameter G side c t v)),
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) a r) •
        transportVectorField (actualRelativeEndTransport G)
          (endRadialTangentParameter G side c t v) (endRadialCurve d side c t v a))
  rw [smul_zero]

/-- Every original open-tube vector admits flow time beyond both 0 and 1.
The selected geometric radius itself remains unchanged. -/
theorem exists_originalRadius_flow_interval (side : Bool) (v : N2)
    (hv : ‖v‖ < tubeRadius (endKnot (K := K) side)) :
    ∃ b : ℝ, 1 < b ∧ ∀ a ∈ Ioo (-b) b,
      ‖a • v‖ ≤ tubeRadius (endKnot (K := K) side) := by
  by_cases hzero : ‖v‖ = 0
  · refine ⟨2, by norm_num, ?_⟩
    intro a ha
    rw [norm_smul, hzero, mul_zero]
    exact (tubeRadius_pos (endKnot (K := K) side)).le
  have hp : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hzero)
  have hone : (1 : ℝ) < tubeRadius (endKnot (K := K) side) / ‖v‖ :=
    (lt_div_iff₀ hp).mpr (by simpa only [one_mul] using hv)
  obtain ⟨b, hb, hbR⟩ := exists_between hone
  refine ⟨b, hb, ?_⟩
  intro a ha
  rw [norm_smul, Real.norm_eq_abs]
  exact ((mul_lt_mul_of_pos_right (abs_lt.mpr ha) hp).trans
    ((lt_div_iff₀ hp).mp hbR)).le

/-- True time-one domain membership and exact original tube value for the
same original tangent field, every side, circle point, nonnegative end time,
and normal vector in the full original open radius. -/
theorem timeOne_eq_originalEndTube (G : Geometry d) (side : Bool)
    (c : Circle) (t : EndTime) (v : N2)
    (hv : ‖v‖ < tubeRadius (endKnot (K := K) side)) :
    letI : TopologicalSpace (Ambient d) :=
      (fun {s : TopologicalSpace (Ambient d)} (_ : @T2Space (Ambient d) s) => s) G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    endRadialTangentParameter G side c t v ∈ transportTimeOneDomain (actualRelativeEndTransport G) ∧
      transportTimeOneMap (actualRelativeEndTransport G) (endRadialTangentParameter G side c t v) =
        originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t) := by
  letI : TopologicalSpace (Ambient d) :=
    (fun {s : TopologicalSpace (Ambient d)} (_ : @T2Space (Ambient d) s) => s) G.ambientT2
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : T2Space (TangentBundle (𝓡 4) (Ambient d)) := actualAmbientTangentBundle_t2 G
  obtain ⟨b, hb, hbounds⟩ := exists_originalRadius_flow_interval (K := K) side v hv
  have hcurve := endRadialLift_isMIntegralCurveOn G side c t v (Ioo (-b) b) hbounds
  have hzero : (0 : ℝ) ∈ Ioo (-b) b := by constructor <;> linarith
  have hone : (1 : ℝ) ∈ Ioo (-b) b := by constructor <;> linarith
  have hW := (liftedTransportVectorField_contMDiff (actualRelativeEndTransport G)
    (actualRelativeEndTransport_contMDiff G)).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  refine ⟨hcurve.subset_maximalIntegralCurveInterval hzero rfl hone, ?_⟩
  have he := congrArg
    (fun y : TangentBundle (𝓡 4) (Ambient d) × Ambient d => y.2)
    (hcurve.eqOn_maximalIntegralCurve hW hzero rfl hone)
  change transportTimeOneMap (actualRelativeEndTransport G)
    (endRadialTangentParameter G side c t v) = endRadialCurve d side c t v 1 at he
  rw [he]
  change wholeSeamTubeMap d side ((c, (1 : ℝ) • v), seamTimeOfEndTime d t) = _
  rw [one_smul, wholeSeamTube_nonnegative_time]

end KnotHolonomy.ContractRevision20261025.NativeActualRelativeEndFlow
end
