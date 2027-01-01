import P015IncomingFixedParameter
import P015IncomingDeckOrientation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
  (sphereAmbientTangent sphereAmbientTangent_inner_position sphereAmbientTangent_injective
   tubeAmbientRows ambientTangentGram ambientRows_det_sq_eq_tangentGram)
open KnotHolonomy.ContractRevision20261109 SourcePositiveMetricGram
open GG41Original GG41Product GG41IncomingMeasure

local instance : Fact (Module.finrank ℝ E4 = 3+1) := ⟨by simp [E4]⟩

/-- The actual outward-normal-first form on the entire native sphere. -/
def incomingBoundaryOrientation (y : UnitS3) :
    NativeBoundaryCoord [⋀^Fin 3]→L[ℝ] ℝ :=
  (physicalFourVolume.curryLeft y.val).compContinuousLinearMap (sphereAmbientTangent y)

theorem incomingBoundaryOrientation_apply (y : UnitS3) (v : Fin 3 → NativeBoundaryCoord) :
    incomingBoundaryOrientation y v =
      physicalFourVolume (Fin.cons y.val (fun j => sphereAmbientTangent y (v j))) := rfl

/-- Pullback by the actual inverse fixed boundary chart, on all three tangent slots. -/
def incomingFixedOrientation (i : IncomingChartIndex) (u : BoundaryCoord) :
    BoundaryCoord [⋀^Fin 3]→L[ℝ] ℝ :=
  (incomingBoundaryOrientation ((incomingFixedBoundaryChart i).symm u)).compContinuousLinearMap
    (incomingFixedBoundaryTangent i u)

def incomingFixedOrientationCoefficient (i : IncomingChartIndex) (u : BoundaryCoord) : ℝ :=
  incomingFixedOrientation i u (Pi.basisFun ℝ (Fin 3))

def incomingFixedNativeFrame (i : IncomingChartIndex) (u : BoundaryCoord) :
    Fin 3 → NativeBoundaryCoord :=
  fun j => incomingFixedBoundaryTangent i u ((Pi.basisFun ℝ (Fin 3)) j)

theorem incomingFixedOrientationCoefficient_eq (i : IncomingChartIndex) (u : BoundaryCoord) :
    incomingFixedOrientationCoefficient i u =
      incomingBoundaryOrientation ((incomingFixedBoundaryChart i).symm u)
        (incomingFixedNativeFrame i u) := rfl

private theorem physicalFourVolume_rows (V : Fin 4 → E4) :
    physicalFourVolume V = (tubeAmbientRows V).det := by
  rw [physicalFourVolume_apply]
  exact Matrix.det_transpose _

/-- The coefficient is nonzero because the three actual inverse-chart derivatives
are independent tangent vectors, orthogonal to the unit outward normal. -/
theorem incomingFixedOrientationCoefficient_ne_zero (i : IncomingChartIndex) (u : BoundaryCoord)
    (hu : u ∈ (incomingFixedBoundaryChart i).target) :
    incomingFixedOrientationCoefficient i u ≠ 0 := by
  let y := (incomingFixedBoundaryChart i).symm u
  let L : BoundaryCoord →L[ℝ] E4 :=
    (sphereAmbientTangent y).comp (incomingFixedBoundaryTangent i u)
  have hL : Function.Injective L :=
    (sphereAmbientTangent_injective y).comp (incomingFixedBoundaryTangent_injective i u hu)
  let A : BoundaryCoord →L[ℝ] BoundaryCoord →L[ℝ] ℝ :=
    (innerSL ℝ : E4 →L[ℝ] E4 →L[ℝ] ℝ).bilinearComp L L
  have hdet : 0 < (metricGram (Pi.basisFun ℝ (Fin 3)) A).det := by
    apply metricGram_det_pos
    · intro v w
      exact (real_inner_comm (L v) (L w)).symm
    · intro v hv
      change 0 < inner ℝ (L v) (L v)
      apply real_inner_self_pos.mpr
      intro he
      exact hv (hL (he.trans (map_zero L).symm))
  let V : Fin 4 → E4 := Fin.cons y.val (fun j => L ((Pi.basisFun ℝ (Fin 3)) j))
  have hunit : inner ℝ (V 0) (V 0) = 1 := by
    change inner ℝ y.val y.val = 1
    rw [real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp y.property]
    norm_num
  have horth : ∀ j : Fin 3, inner ℝ (V 0) (V j.succ) = 0 := by
    intro j
    exact sphereAmbientTangent_inner_position y _
  have hsquare : (incomingFixedOrientationCoefficient i u)^2 =
      (metricGram (Pi.basisFun ℝ (Fin 3)) A).det := by
    change (physicalFourVolume V)^2 = _
    rw [physicalFourVolume_rows,ambientRows_det_sq_eq_tangentGram V hunit horth]
    rfl
  intro hz
  rw [hz,zero_pow (by decide)] at hsquare
  linarith

theorem incomingBoundaryOrientation_ne_zero (y : UnitS3) : incomingBoundaryOrientation y ≠ 0 := by
  obtain ⟨i,hi⟩ := incomingFixedBoundaryChart_cover y
  have hu := (incomingFixedBoundaryChart i).map_source hi
  have h := incomingFixedOrientationCoefficient_ne_zero i ((incomingFixedBoundaryChart i) y) hu
  intro hz
  apply h
  rw [incomingFixedOrientationCoefficient_eq,(incomingFixedBoundaryChart i).left_inv hi,hz]
  rfl

def incomingFixedOrientationSign (i : IncomingChartIndex) (u : BoundaryCoord) : ℝ := by
  classical
  exact if 0 < incomingFixedOrientationCoefficient i u then 1 else -1

def incomingFixedPositiveFrame (i : IncomingChartIndex) (u : BoundaryCoord) :
    Fin 3 → NativeBoundaryCoord :=
  Function.update (incomingFixedNativeFrame i u) 0
    (incomingFixedOrientationSign i u • incomingFixedNativeFrame i u 0)

theorem incomingFixedPositiveFrame_volume (i : IncomingChartIndex) (u : BoundaryCoord) :
    incomingBoundaryOrientation ((incomingFixedBoundaryChart i).symm u)
      (incomingFixedPositiveFrame i u) =
        incomingFixedOrientationSign i u * incomingFixedOrientationCoefficient i u := by
  rw [incomingFixedPositiveFrame,ContinuousAlternatingMap.map_update_smul,Function.update_eq_self]
  rfl

/-- Every native fixed chart has an explicitly calibrated positive tangent frame. -/
theorem incomingFixedPositiveFrame_positive (i : IncomingChartIndex) (u : BoundaryCoord)
    (hu : u ∈ (incomingFixedBoundaryChart i).target) :
    0 < incomingBoundaryOrientation ((incomingFixedBoundaryChart i).symm u)
      (incomingFixedPositiveFrame i u) := by
  rw [incomingFixedPositiveFrame_volume,incomingFixedOrientationSign]
  split_ifs with h
  · simpa using h
  · have hc := incomingFixedOrientationCoefficient_ne_zero i u hu
    have hn : incomingFixedOrientationCoefficient i u < 0 := lt_of_le_of_ne (le_of_not_gt h) hc
    simpa using neg_pos.mpr hn

#print axioms incomingFixedOrientationCoefficient_ne_zero
#print axioms incomingBoundaryOrientation_ne_zero
#print axioms incomingFixedPositiveFrame_positive

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41
