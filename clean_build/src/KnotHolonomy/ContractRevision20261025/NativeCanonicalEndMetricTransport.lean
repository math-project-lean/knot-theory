import KnotHolonomy.ContractRevision20261025.NativeCanonicalEndTube
import KnotHolonomy.ContractRevision20261025.NativeNormalEndMetricCoefficients

/-!
The SAME original product-end metric evaluated on the ACTUAL derivative of
the original knot tube in the GIVEN completion.

All tangent conversions below are derivatives of the genuine open inclusions.
The selected native inverse-tube and metric arguments are extended from the
three source basis vectors to arbitrary genuine source tangent vectors. The
result is a full bilinear pullback identity, including the original knot speed,
on the actual inner punctured tube and both original ends beyond time one.

The original end-normal transition is also identified with the derivative of
the actual inverse normal chart after the actual original tube derivative.
It is not declared orthogonal, time independent, or connection preserving.
No curvature tail, infinite-end integral, Euler value, or global Raw supplier
is asserted. The two fresh imported suppliers remain unqualified until their
separate exact native qualification gates have actually passed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeCanonicalEndMetricTransport
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndTube
open KnotHolonomy.ContractRevision20261025.NativeNormalEndMetricCoefficients

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

/-- The true derivative of the actual open knot-complement inclusion is
invertible. Only its genuine immersion and equal finite dimensions are used. -/
theorem knotInclusion_mfderiv_isInvertible (L : Representative)
    (p : KnotHolonomy.Family.KnotComplement.Complement L) :
    (mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement L → UnitS3) p).IsInvertible := by
  let e : TangentSpace (𝓡 3) p ≃L[ℝ] TangentSpace (𝓡 3) p.val :=
    (LinearMap.linearEquivOfInjective
      (mfderiv (𝓡 3) (𝓡 3)
        (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement L → UnitS3) p).toLinearMap
      ((KnotHolonomy.Family.KnotComplement.inclusion L).isImmersion.mfderiv_injective
        (by simp) p) rfl).toContinuousLinearEquiv
  exact ⟨e, rfl⟩

/-- Arbitrary actual source velocity transported through the actual punctured
tube map. This uses the proved differential of the actual source inclusion. -/
def nativeTubeVector (L : Representative) (x : nativeTubeSourceOpen L)
    (v : TangentSpace sourceModel (x : Source)) :
    TangentSpace (𝓡 3) (nativeTubeParam L x) :=
  mfderiv sourceModel (𝓡 3) (nativeTubeParam L) x
    ((nativeTubeSourceDerivativeEquiv L x).symm v)

theorem nativeTubeVector_basis (L : Representative) (x : nativeTubeSourceOpen L)
    (i : Fin 3) :
    nativeTubeVector L x (tubeSourceBasis (x : Source) i) = nativeTubeTangent L x i := rfl

/-- The actual sphere-inclusion derivative of the transported vector is
exactly the derivative of the original sphere-valued tube map. -/
theorem nativeTubeVector_inclusion (L : Representative) (x : nativeTubeSourceOpen L)
    (v : TangentSpace sourceModel (x : Source)) :
    mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement L → UnitS3)
      (nativeTubeParam L x) (nativeTubeVector L x v) =
        mfderiv sourceModel (𝓡 3) (tubeMap L) (x : Source) v := by
  have hl := mfderiv_comp x
    ((contMDiff_subtype_val (I := 𝓡 3)
      (U := KnotHolonomy.Family.KnotComplement.complementOpen L) (n := ∞)
      (nativeTubeParam L x)).mdifferentiableAt (by simp))
    ((nativeTubeParam_contMDiff L x).mdifferentiableAt (by simp))
  have hr := mfderiv_comp x
    ((tubeMap_contMDiff L (x : Source)).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := sourceModel) (U := nativeTubeSourceOpen L)
      (n := ∞) x).mdifferentiableAt (by simp))
  have he : (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement L → UnitS3) ∘
      nativeTubeParam L = tubeMap L ∘ (fun y : nativeTubeSourceOpen L => (y : Source)) := rfl
  rw [he] at hl
  have hc := hl.symm.trans hr
  have ha := congrArg (fun A : TangentSpace sourceModel x →L[ℝ]
      TangentSpace (𝓡 3) (tubeMap L (x : Source)) =>
    A ((nativeTubeSourceDerivativeEquiv L x).symm v)) hc
  change mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement L → UnitS3)
      (nativeTubeParam L x) (nativeTubeVector L x v) =
    mfderiv sourceModel (𝓡 3) (tubeMap L) (x : Source)
      (nativeTubeSourceDerivativeEquiv L x ((nativeTubeSourceDerivativeEquiv L x).symm v)) at ha
  rw [ContinuousLinearEquiv.apply_symm_apply] at ha
  exact ha

/-- The genuine inverse tube recovers an arbitrary actual source velocity.
This is the selected NativeTubeDerivativeBridge argument without a basis restriction. -/
theorem nativeTubeVector_inverse (L : Representative) (x : nativeTubeSourceOpen L)
    (v : TangentSpace sourceModel (x : Source)) :
    mfderiv (𝓡 3) sourceModel (tubeInverse L) (nativeTubeParam L x)
      (nativeTubeVector L x v) = v := by
  have he : tubeInverse L ∘ nativeTubeParam L =
      (fun y : nativeTubeSourceOpen L => (y : Source)) :=
    funext (tubeInverse_nativeTubeParam L)
  have hc := mfderiv_comp x
    ((tubeInverse_contMDiffAt L (nativeTubeParam_mem_puncturedTube L x)).mdifferentiableAt
      (by simp))
    ((nativeTubeParam_contMDiff L x).mdifferentiableAt (by simp))
  rw [he] at hc
  have ha := congrArg (fun A : TangentSpace sourceModel x →L[ℝ]
      TangentSpace sourceModel (x : Source) =>
    A ((nativeTubeSourceDerivativeEquiv L x).symm v)) hc
  change nativeTubeSourceDerivativeEquiv L x ((nativeTubeSourceDerivativeEquiv L x).symm v) =
    mfderiv (𝓡 3) sourceModel (tubeInverse L) (nativeTubeParam L x)
      (nativeTubeVector L x v) at ha
  rw [ContinuousLinearEquiv.apply_symm_apply] at ha
  exact ha.symm

/-- The original patched spatial metric on the actual inner punctured tube,
for arbitrary transported velocities, is the same true-speed source tensor. -/
theorem nativeTubeVector_patched_inner (L : Representative) (n : ℝ)
    (x : nativeTubeSourceOpen L) (hx : ‖x.1.2‖ ≤ innerRadius L)
    (v w : TangentSpace sourceModel (x : Source)) :
    patchedConeInner L n (nativeTubeParam L x)
      (nativeTubeVector L x v) (nativeTubeVector L x w) =
        tubeProductConeTensor L n (x : Source) v w := by
  rw [patchedConeInner_near L n (nativeTubeParam_mem_puncturedTube L x)
    (by simpa only [tubeInverse_nativeTubeParam] using hx)]
  unfold nativeTubeConeInner
  rw [nativeTubeVector_inverse, nativeTubeVector_inverse, tubeInverse_nativeTubeParam]

/-- A point of the actual punctured end tube lies in the original four-dimensional
complement. This follows from the GIVEN end/surface preimage, not a new hypothesis. -/
theorem nativeEndTube_not_mem_surface (G : Completion.Geometry d) (side : Bool)
    (x : nativeTubeSourceOpen (endKnot (K := K) side)) (t : Completion.PositiveTime) :
    openEndMap (d := d) side (tubeMap (endKnot (K := K) side) (x : Source), t) ∉
      range (Completion.surfaceMap d) := by
  have hE : openEndMap (d := d) side ⁻¹' range (Completion.surfaceMap d) =
      {p : UnitS3 × Completion.PositiveTime | p.1 ∈ range (endKnot (K := K) side)} := by
    cases side
    · exact G.innerOpenEnd_surface_preimage
    · exact G.outerOpenEnd_surface_preimage
  intro h
  have hp : (tubeMap (endKnot (K := K) side) (x : Source), t) ∈
      openEndMap (d := d) side ⁻¹' range (Completion.surfaceMap d) := h
  rw [hE] at hp
  exact nativeTubeSource_not_mem_knot (endKnot (K := K) side) x hp

def nativeEndTubePoint (G : Completion.Geometry d) (side : Bool)
    (x : nativeTubeSourceOpen (endKnot (K := K) side)) (t : Completion.PositiveTime) :
    ASDGeometry.Complement G :=
  endPoint G side (tubeMap (endKnot (K := K) side) (x : Source), t)
    (nativeEndTube_not_mem_surface G side x t)

/-- This is the actual canonical end-tube derivative followed by the actual
inverse complement-inclusion derivative. No frame is assigned to the metric. -/
def nativeEndTubeVector (G : Completion.Geometry d) (side : Bool)
    (x : nativeTubeSourceOpen (endKnot (K := K) side)) (t : Completion.PositiveTime)
    (v : TangentSpace endTubeModel ((x : Source), t)) :
    TangentSpace (𝓡 4) (nativeEndTubePoint G side x t) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact inclusionDerivativeInverse G (nativeEndTubePoint G side x t)
    (mfderiv endTubeModel (𝓡 4) (endTube d side) ((x : Source), t) v)

/-- The actual canonical tube differential is the literal original endVector
of the actual spatial tube differential and the unchanged time velocity. -/
theorem nativeEndTubeVector_eq_endVector (G : Completion.Geometry d) (side : Bool)
    (x : nativeTubeSourceOpen (endKnot (K := K) side)) (t : Completion.PositiveTime)
    (v : TangentSpace endTubeModel ((x : Source), t)) :
    nativeEndTubeVector G side x t v =
      endVector G side (tubeMap (endKnot (K := K) side) (x : Source), t)
        (nativeEndTube_not_mem_surface G side x t)
        (mfderiv sourceModel (𝓡 3) (tubeMap (endKnot (K := K) side)) (x : Source) v.1, v.2) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  unfold nativeEndTubeVector
  rw [endTube_derivative G side ((x : Source), t) v]
  rfl

/-- The inverse used by the original end metric is the inverse of the same
actual knot-complement inclusion. It recovers the genuine tube velocity. -/
theorem original_endSpatialVector_tube (G : Completion.Geometry d) (side : Bool)
    (x : nativeTubeSourceOpen (endKnot (K := K) side)) (t : Completion.PositiveTime)
    (v : TangentSpace sourceModel (x : Source)) (a : ℝ) :
    endSpatialVector G side (tubeMap (endKnot (K := K) side) (x : Source), t)
      (nativeEndTube_not_mem_surface G side x t)
      (mfderiv sourceModel (𝓡 3) (tubeMap (endKnot (K := K) side)) (x : Source) v, a) =
        nativeTubeVector (endKnot (K := K) side) x v := by
  change (mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
        (endKnot (K := K) side) → UnitS3)
      (nativeTubeParam (endKnot (K := K) side) x)).inverse
        (mfderiv sourceModel (𝓡 3) (tubeMap (endKnot (K := K) side)) (x : Source) v) = _
  apply (knotInclusion_mfderiv_isInvertible (endKnot (K := K) side)
    (nativeTubeParam (endKnot (K := K) side) x)).inverse_apply_eq.mpr
  exact (nativeTubeVector_inclusion (endKnot (K := K) side) x v).symm

/-- Full bilinear identity on the SAME actual end tube. The only restrictions
are the original product-end threshold and original inner cone-radius region. -/
theorem original_metric_on_actual_endTube
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (side : Bool)
    (x : nativeTubeSourceOpen (endKnot (K := K) side)) (t : Completion.PositiveTime)
    (ht : 1 < t.val) (hx : ‖x.1.2‖ ≤ innerRadius (endKnot (K := K) side))
    (v w : TangentSpace endTubeModel ((x : Source), t)) :
    S.metricData.metric.tensor (nativeEndTubePoint S.completion side x t)
      (nativeEndTubeVector S.completion side x t v)
      (nativeEndTubeVector S.completion side x t w) =
        v.2 * w.2 + tubeProductConeTensor (endKnot (K := K) side) (nu : ℝ)
          (x : Source) v.1 w.1 := by
  rw [nativeEndTubeVector_eq_endVector, nativeEndTubeVector_eq_endVector]
  change S.metricData.metric.tensor
    (endPoint S.completion side (tubeMap (endKnot (K := K) side) (x : Source), t)
      (nativeEndTube_not_mem_surface S.completion side x t)) _ _ = _
  rw [hS.metric.2.2 side (tubeMap (endKnot (K := K) side) (x : Source), t)
    ht (nativeEndTube_not_mem_surface S.completion side x t)]
  change v.2 * w.2 + patchedConeInner (endKnot (K := K) side) (nu : ℝ)
    (nativeTubeParam (endKnot (K := K) side) x)
    (endSpatialVector S.completion side _ _
      (mfderiv sourceModel (𝓡 3) (tubeMap (endKnot (K := K) side)) (x : Source) v.1, v.2))
    (endSpatialVector S.completion side _ _
      (mfderiv sourceModel (𝓡 3) (tubeMap (endKnot (K := K) side)) (x : Source) w.1, w.2)) = _
  rw [original_endSpatialVector_tube, original_endSpatialVector_tube,
    nativeTubeVector_patched_inner (endKnot (K := K) side) (nu : ℝ) x hx]

/-- Actual time/spatial orthogonality for the canonical tube derivative.
The inner cone-radius restriction is unnecessary for this product identity. -/
theorem original_endTube_time_spatial_zero
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (side : Bool)
    (x : nativeTubeSourceOpen (endKnot (K := K) side)) (t : Completion.PositiveTime)
    (ht : 1 < t.val) (a : ℝ) (v : TangentSpace sourceModel (x : Source)) :
    S.metricData.metric.tensor (nativeEndTubePoint S.completion side x t)
      (nativeEndTubeVector S.completion side x t (0, a))
      (nativeEndTubeVector S.completion side x t (v, 0)) = 0 := by
  rw [nativeEndTubeVector_eq_endVector, nativeEndTubeVector_eq_endVector]
  simp only [map_zero]
  exact original_endMetric_time_spatial_zero S hS side _ ht
    (nativeEndTube_not_mem_surface S.completion side x t) a
    (mfderiv sourceModel (𝓡 3) (tubeMap (endKnot (K := K) side)) (x : Source) v)

theorem original_endTube_time_time
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (side : Bool)
    (x : nativeTubeSourceOpen (endKnot (K := K) side)) (t : Completion.PositiveTime)
    (ht : 1 < t.val) (a b : ℝ) :
    S.metricData.metric.tensor (nativeEndTubePoint S.completion side x t)
      (nativeEndTubeVector S.completion side x t (0, a))
      (nativeEndTubeVector S.completion side x t (0, b)) = a * b := by
  rw [nativeEndTubeVector_eq_endVector, nativeEndTubeVector_eq_endVector]
  simp only [map_zero]
  exact original_endMetric_time_time S hS side _ ht
    (nativeEndTube_not_mem_surface S.completion side x t) a b

/-- The complete actual angular/time/normal coefficient formula retains the
original positive normal cone and the actual (possibly nonunit) knot speed. -/
theorem original_endTube_angular_normal_metric
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (side : Bool)
    (x : nativeTubeSourceOpen (endKnot (K := K) side)) (t : Completion.PositiveTime)
    (ht : 1 < t.val) (hx : ‖x.1.2‖ ≤ innerRadius (endKnot (K := K) side))
    (a b c e : ℝ) (v w : Model 2) :
    S.metricData.metric.tensor (nativeEndTubePoint S.completion side x t)
      (nativeEndTubeVector S.completion side x t
        ((a • DiagramReparametrization.angularDirection x.1.1, v), b))
      (nativeEndTubeVector S.completion side x t
        ((c • DiagramReparametrization.angularDirection x.1.1, w), e)) =
      b * e + (tubeLongitudinalSpeed (endKnot (K := K) side) x.1.1 ^ 2 * a * c +
        NormalCone.metric (nu : ℝ) x.1.2 v w) := by
  rw [original_metric_on_actual_endTube S hS side x t ht hx,
    tubeProductConeTensor_angular]

/-- The original normal-fiber map is smooth on its actual positive-time end.
The original max(time,0) is removed only at the fixed strictly positive time. -/
theorem originalEndTube_fiber_contMDiff (G : Completion.Geometry d)
    (side : Bool) (z : Model 2) (hz : 0 < z 1) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff 𝓘(ℝ, Model 2) (𝓡 4) ∞ (originalEndTube (d := d) side z) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let t : Completion.PositiveTime := ⟨z 1, hz⟩
  have he : (fun v : Model 2 => endTube d side ((Circle.exp (z 0), v), t)) =
      originalEndTube (d := d) side z :=
    funext (fun v => endTube_eq_originalEndTube side z v hz)
  rw [← he]
  exact (endTube_smooth G side).comp
    ((contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const)

/-- Actual derivative equality for the original normal fiber, including zero.
This is a chain rule for the actual map, not an assumed normal-frame equality. -/
theorem originalEndTube_fiber_mfderiv (G : Completion.Geometry d)
    (side : Bool) (z : Model 2) (hz : 0 < z 1) (v : Model 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ w : TangentSpace 𝓘(ℝ, Model 2) v,
      mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (originalEndTube (d := d) side z) v w =
        mfderiv endTubeModel (𝓡 4) (endTube d side)
          ((Circle.exp (z 0), v), (⟨z 1, hz⟩ : Completion.PositiveTime)) ((0, w), 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro w
  let t : Completion.PositiveTime := ⟨z 1, hz⟩
  let f : Model 2 → EndTubeSource := fun y => ((Circle.exp (z 0), y), t)
  have hf : ContMDiff 𝓘(ℝ, Model 2) endTubeModel ∞ f :=
    (contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const
  have he : endTube d side ∘ f = originalEndTube (d := d) side z :=
    funext (fun y => endTube_eq_originalEndTube side z y hz)
  have hc := mfderiv_comp_apply v
    ((endTube_smooth G side (f v)).mdifferentiableAt (by simp))
    ((hf v).mdifferentiableAt (by simp)) w
  rw [he] at hc
  have hdf : HasMFDerivAt 𝓘(ℝ, Model 2) endTubeModel f v
      (((0 : TangentSpace 𝓘(ℝ, Model 2) v →L[ℝ]
          TangentSpace (𝓡 1) (Circle.exp (z 0))).prod
        (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Model 2) v))).prod
        (0 : TangentSpace 𝓘(ℝ, Model 2) v →L[ℝ]
          TangentSpace 𝓘(ℝ, ℝ) t)) :=
    ((hasMFDerivAt_const (Circle.exp (z 0)) v).prodMk
      (hasMFDerivAt_id v)).prodMk (hasMFDerivAt_const t v)
  have hd : mfderiv 𝓘(ℝ, Model 2) endTubeModel f v w = ((0, w), 0) := by
    exact congrArg (fun L : TangentSpace 𝓘(ℝ, Model 2) v →L[ℝ]
      TangentSpace endTubeModel (f v) => L w) hdf.mfderiv
  rw [hd] at hc
  exact hc

/-- The original end-normal transition is exactly the projected derivative
of the actual inverse normal chart after the actual original normal fiber.
This proves the differential expression, not PositiveOrthogonal or a rate identity. -/
theorem original_endNormalTransition_chain
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (side : Bool) (z : Model 2) (hz : 0 < z 1) (w : Model 2) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let C := S.metricData.normalCharts (surfaceEndPoint (d := d) side z)
    endNormalTransitionInFrame S.completion C (originalEndTube (d := d)) side z w =
      normalProjection
        (mvfderiv (𝓡 4) C.chart.symm (originalEndTube (d := d) side z 0)
          (mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (originalEndTube (d := d) side z) 0
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 2)).symm w))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let C := S.metricData.normalCharts (surfaceEndPoint (d := d) side z)
  have hp : originalEndTube (d := d) side z 0 ∈ C.chart.target := by
    rw [originalEndTube_zero]
    exact hS.metric.2.1.1 (surfaceEndPoint (d := d) side z)
  have hi := C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hp)
  have hf := originalEndTube_fiber_contMDiff S.completion side z hz
  have hc := mvfderiv_comp_apply (0 : Model 2)
    (hi.mdifferentiableAt (by simp)) ((hf 0).mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Model 2)).symm w)
  rw [mvfderiv_eq_fderiv] at hc
  change normalProjection
    (fderiv ℝ (C.chart.symm ∘ originalEndTube (d := d) side z) 0 w) = _
  exact congrArg normalProjection hc

end KnotHolonomy.ContractRevision20261025.NativeCanonicalEndMetricTransport
