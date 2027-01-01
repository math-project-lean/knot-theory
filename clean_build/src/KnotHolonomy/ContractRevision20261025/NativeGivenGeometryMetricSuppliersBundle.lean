import KnotHolonomy.ContractRevision20261025.NativeGivenGeometryEndMetricBundle
import KnotHolonomy.ContractRevision20261025.NativeCanonicalEndMetricTransport
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import KnotHolonomy.ContractRevision20261025.NativeGivenGeometryAdaptedCharts
import Mathlib.Geometry.Manifold.Immersion

/-!
Three exact-body actual given-geometry metric suppliers.
The original-vector whole-positive end metric bridge, the partial covered
MetricData supplier, and the single-chart actual local cone metric retain
their original namespaces, statements and all post-import source bytes.
Only the first and third leaf sources have prior SOURCE passes; the middle
covered-record source and this combined physical module remain unexecuted.
No global ConeNormalForm, compatible normal atlas/connection, joint Raw or
positive-normal construction is asserted. Full strict all-owned qualification
is still required before any new physical owner can be registered.
-/

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261025.NativeOriginalProductEndMetric.positiveTime_inclusion_mfderiv,
    `KnotHolonomy.ContractRevision20261025.NativeOriginalProductEndMetric.originalBoundaryCoordinates,
    `KnotHolonomy.ContractRevision20261025.NativeOriginalProductEndMetric.originalBoundaryCoordinates_contMDiff,
    `KnotHolonomy.ContractRevision20261025.NativeOriginalProductEndMetric.originalBoundaryCoordinates_mfderiv,
    `KnotHolonomy.ContractRevision20261025.NativeOriginalProductEndMetric.originalEndPoint_contMDiff,
    `KnotHolonomy.ContractRevision20261025.NativeOriginalProductEndMetric.originalEndPoint_mfderiv_originalEndVector,
    `KnotHolonomy.ContractRevision20261025.NativeOriginalProductEndMetric.positiveCylinderInclusion_mfderiv,
    `KnotHolonomy.ContractRevision20261025.NativeOriginalProductEndMetric.originalEndPairing_eq,
    `KnotHolonomy.ContractRevision20261025.NativeOriginalProductEndMetric.exists_originalWholePositiveEndMetricWithOriginalVectors,
    `KnotHolonomy.ContractRevision20261025.NativeOriginalProductEndMetric.exists_metric_originalProductEndNormalForm,
    `KnotHolonomy.ContractRevision20261025.NativeCoveredProductMetricData.exists_metricData_productEnd_and_cover,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric.originalChartConeOpen,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric.originalChartCoordinates,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric.originalChartCoordinates_mem_source,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric.originalChartCoordinates_off_axis,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric.originalChart_mdifferentiable,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric.originalChartCoordinates_contMDiffAt,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric.originalChartCoordinates_mfderiv_injective,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric.originalChartCoordinateDerivative,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric.originalChartCoordinateDerivative_injective,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric.normalChartPoint_mem_originalChartConeOpen,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric.originalChartCoordinates_normalChartPoint,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric.originalChartCoordinateDerivative_normalChartVector,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric.originalChartConeTensor,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric.originalChartConeTensor_apply,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric.originalChartConeTensor_normalChartVector,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric.originalChartLocalCoordinates,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric.originalChartLocalCoordinates_contMDiff,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric.originalChartLocalCoordinateDerivative,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric.originalChartLocalCoordinateDerivative_inclusion,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric.originalChartLocalCoordinateDerivative_injective,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric.originalChartLocalTensor,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric.originalChartLocalTensor_apply,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric.originalChartLocalTensor_symmetric,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric.originalChartLocalTensor_positive,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric.originalChartLocalTensor_quadratic_contMDiff,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric.originalChartLocalTensor_polarization,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric.originalChartLocalTensor_coefficients_smooth,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric.originalChartLocalMetric,
    `KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric.originalChartLocalMetric_inclusion_pullback] do
    if env.contains name then
      throwError "Metric supplier public declaration {name} already has an owner"

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeOriginalProductEndMetric -/
section

/-!
The actual global metric constructed on the same given completion satisfies
the literal original end-vector pairing. Every tangent conversion below is
the derivative or inverse derivative of the same original open inclusion.
The ordinary positive-time inclusion has its actual fixed chart derivative;
no assertion about a varying normal frame is used.

Both original ends and every positive time are retained. The final theorem
supplies ProductEndNormalForm for any MetricData using this constructed metric.
It does not construct compatible cone charts/connections, a joint Raw, eta or
the original positive-normal convention.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeOriginalProductEndMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndTube
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndMetricTransport
open KnotHolonomy.ContractRevision20261025.NativeNormalMeridianTangent
open KnotHolonomy.ContractRevision20261025.NativeOriginalOpenEndMetric
open KnotHolonomy.ContractRevision20261025.NativeGivenGeometryProductEndMetric

variable {K : Representative} {d : ImmersedDisk K}

/-- The fixed preferred chart of the actual open positive real ray is the
literal inclusion. Its manifold derivative at its own base point is the
identity in this same real tangent model. -/
theorem positiveTime_inclusion_mfderiv (t : Completion.PositiveTime)
    (a : TangentSpace 𝓘(ℝ, ℝ) t) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) t.val
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (Subtype.val : Completion.PositiveTime → ℝ) t a) = a := by
  have he : (extChartAt 𝓘(ℝ, ℝ) t : Completion.PositiveTime → ℝ) =
      (Subtype.val : Completion.PositiveTime → ℝ) := rfl
  have hd := mfderiv_extChartAt_self (I := 𝓘(ℝ, ℝ)) (x := t)
  rw [he] at hd
  exact DFunLike.congr_fun hd a

/-- The original sphere/time ordering of the same time-first source. -/
def originalBoundaryCoordinates (L : Representative) :
    OriginalEndSource L → UnitS3 × Completion.PositiveTime :=
  fun p => (p.2.val, p.1)

theorem originalBoundaryCoordinates_contMDiff (L : Representative) :
    ContMDiff coneCylinderModel Completion.ambientEndModel ∞
      (originalBoundaryCoordinates L) :=
  ((contMDiff_subtype_val (I := 𝓡 3)
    (U := KnotHolonomy.Family.KnotComplement.complementOpen L) (n := ∞)).comp
      contMDiff_snd).prodMk contMDiff_fst

/-- The source ordering is changed by the actual product derivative, and its
spatial component is the actual knot-complement inclusion derivative. -/
theorem originalBoundaryCoordinates_mfderiv (L : Representative)
    (p : OriginalEndSource L) (v : TangentSpace coneCylinderModel p) :
    mfderiv coneCylinderModel Completion.ambientEndModel
      (originalBoundaryCoordinates L) p v =
      (mfderiv (𝓡 3) (𝓡 3)
        (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement L → UnitS3)
        p.2 v.2, v.1) := by
  have hi : MDifferentiableAt (𝓡 3) (𝓡 3)
      (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement L → UnitS3) p.2 :=
    ((contMDiff_subtype_val (I := 𝓡 3)
      (U := KnotHolonomy.Family.KnotComplement.complementOpen L) (n := ∞))
      p.2).mdifferentiableAt (by simp)
  have hs : MDifferentiableAt coneCylinderModel (𝓡 3)
      (fun q : OriginalEndSource L => q.2.val) p :=
    hi.comp p mdifferentiableAt_snd
  have ht : MDifferentiableAt coneCylinderModel 𝓘(ℝ, ℝ)
      (Prod.fst : OriginalEndSource L → Completion.PositiveTime) p :=
    mdifferentiableAt_fst
  have hd : mfderiv coneCylinderModel Completion.ambientEndModel
      (originalBoundaryCoordinates L) p =
      (mfderiv coneCylinderModel (𝓡 3)
        (fun q : OriginalEndSource L => q.2.val) p).prod
      (mfderiv coneCylinderModel 𝓘(ℝ, ℝ)
        (Prod.fst : OriginalEndSource L → Completion.PositiveTime) p) :=
    mfderiv_prodMk hs ht
  rw [hd]
  change (mfderiv coneCylinderModel (𝓡 3)
      (fun q : OriginalEndSource L => q.2.val) p v,
    mfderiv coneCylinderModel 𝓘(ℝ, ℝ)
      (Prod.fst : OriginalEndSource L → Completion.PositiveTime) p v) = _
  apply Prod.ext
  · have hc := mfderiv_comp_apply p hi mdifferentiableAt_snd v
    rw [mfderiv_snd] at hc
    change mfderiv coneCylinderModel (𝓡 3)
      (fun q : OriginalEndSource L => q.2.val) p v =
      mfderiv (𝓡 3) (𝓡 3)
        (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement L → UnitS3)
        p.2 v.2 at hc
    exact hc
  · change mfderiv coneCylinderModel 𝓘(ℝ, ℝ)
      (Prod.fst : OriginalEndSource L → Completion.PositiveTime) p v =
      (ContinuousLinearMap.fst ℝ (TangentSpace 𝓘(ℝ, ℝ) p.1)
        (TangentSpace (𝓡 3) p.2)) v
    exact DFunLike.congr_fun mfderiv_fst v

/-- Smoothness of the same actual end map into the original complement. -/
theorem originalEndPoint_contMDiff (G : Completion.Geometry d) (side : Bool) :
    ContMDiff coneCylinderModel (𝓡 4) ∞ (originalEndPoint G side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have ha := (original_openEnd_immersion G side).contMDiff.comp
    (originalBoundaryCoordinates_contMDiff (endKnot (K := K) side))
  exact (ContMDiff.subtypeVal_comp_iff (I := coneCylinderModel) (I' := 𝓡 4)
    G.complementOpen (originalEndPoint G side)).mp ha

/-- The actual parametrized derivative on the lifted original velocity is
exactly the original endVector. The inverse derivatives are the already
proved invertible derivatives of the same two open inclusions. -/
theorem originalEndPoint_mfderiv_originalEndVector
    (G : Completion.Geometry d) (side : Bool) (p : UnitS3 × Completion.PositiveTime)
    (hp : openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (u : TangentSpace Completion.ambientEndModel p) :
    mfderiv coneCylinderModel (𝓡 4) (originalEndPoint G side)
      (p.2, endBoundaryPoint G side p hp) (u.2, endSpatialVector G side p hp u) =
      endVector G side p hp u := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let q : OriginalEndSource (endKnot (K := K) side) :=
    (p.2, endBoundaryPoint G side p hp)
  let w : TangentSpace coneCylinderModel q := (u.2, endSpatialVector G side p hp u)
  have hb : mfderiv coneCylinderModel Completion.ambientEndModel
      (originalBoundaryCoordinates (endKnot (K := K) side)) q w = u := by
    rw [originalBoundaryCoordinates_mfderiv]
    apply Prod.ext
    · have he : (mfderiv (𝓡 3) (𝓡 3)
          (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
            (endKnot (K := K) side) → UnitS3)
          (endBoundaryPoint G side p hp)).inverse u.1 =
          endSpatialVector G side p hp u := rfl
      exact ((knotInclusion_mfderiv_isInvertible (endKnot (K := K) side)
        (endBoundaryPoint G side p hp)).inverse_apply_eq.mp he).symm
    · rfl
  have he : (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) ∘
      originalEndPoint G side = openEndMap (d := d) side ∘
        originalBoundaryCoordinates (endKnot (K := K) side) := rfl
  have hi : MDifferentiableAt (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d)
      (originalEndPoint G side q) :=
    ((contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞))
      (originalEndPoint G side q)).mdifferentiableAt (by simp)
  have hq := ((originalEndPoint_contMDiff G side) q).mdifferentiableAt (by simp)
  have hB := ((originalBoundaryCoordinates_contMDiff (endKnot (K := K) side))
    q).mdifferentiableAt (by simp)
  have ho := ((original_openEnd_immersion G side).contMDiff
    (originalBoundaryCoordinates (endKnot (K := K) side) q)).mdifferentiableAt (by simp)
  symm
  change (mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d)
      (originalEndPoint G side q)).inverse
      (mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) side) p u) =
    mfderiv coneCylinderModel (𝓡 4) (originalEndPoint G side) q w
  apply (inclusion_mfderiv_invertible G (originalEndPoint G side q)).inverse_apply_eq.mpr
  have hc := mfderiv_comp_apply q hi hq w
  rw [he, mfderiv_comp_apply q ho hB, hb] at hc
  exact hc

/-- The cylinder inclusion has the actual positive-time derivative and the
unchanged spatial tangent component. -/
theorem positiveCylinderInclusion_mfderiv (L : Representative)
    (p : OriginalEndSource L) (v : TangentSpace coneCylinderModel p) :
    mfderiv coneCylinderModel coneCylinderModel (positiveCylinderInclusion L) p v =
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (Subtype.val : Completion.PositiveTime → ℝ) p.1 v.1, v.2) := by
  have ht : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (Subtype.val : Completion.PositiveTime → ℝ) p.1 :=
    ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (U := Completion.positiveTimeOpen)
      (n := ∞)) p.1).mdifferentiableAt (by simp)
  have hs : MDifferentiableAt (𝓡 3) (𝓡 3)
      (id : KnotHolonomy.Family.KnotComplement.Complement L →
        KnotHolonomy.Family.KnotComplement.Complement L) p.2 := mdifferentiableAt_id
  have hd := mfderiv_prodMap (p := p) ht hs
  have he := DFunLike.congr_fun hd v
  change mfderiv coneCylinderModel coneCylinderModel (positiveCylinderInclusion L) p v =
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (Subtype.val : Completion.PositiveTime → ℝ) p.1 v.1,
      mfderiv (𝓡 3) (𝓡 3)
        (id : KnotHolonomy.Family.KnotComplement.Complement L →
          KnotHolonomy.Family.KnotComplement.Complement L) p.2 v.2) at he
  rw [mfderiv_id] at he
  change mfderiv coneCylinderModel coneCylinderModel (positiveCylinderInclusion L) p v =
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (Subtype.val : Completion.PositiveTime → ℝ) p.1 v.1, v.2) at he
  exact he

/-- The same cylinder pairing is the literal dt² plus the original patched
cone pairing on the original endBoundaryPoint and endSpatialVector. -/
theorem originalEndPairing_eq (G : Completion.Geometry d) (side : Bool) (nu : ℕ)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (u v : TangentSpace Completion.ambientEndModel p) :
    patchedCylinderInner (endKnot (K := K) side) (nu : ℝ)
      (positiveCylinderInclusion (endKnot (K := K) side)
        (p.2, endBoundaryPoint G side p hp))
      (mfderiv coneCylinderModel coneCylinderModel
        (positiveCylinderInclusion (endKnot (K := K) side))
        (p.2, endBoundaryPoint G side p hp) (u.2, endSpatialVector G side p hp u))
      (mfderiv coneCylinderModel coneCylinderModel
        (positiveCylinderInclusion (endKnot (K := K) side))
        (p.2, endBoundaryPoint G side p hp) (v.2, endSpatialVector G side p hp v)) =
      u.2 * v.2 + patchedConeInner (endKnot (K := K) side) (nu : ℝ)
        (endBoundaryPoint G side p hp)
        (endSpatialVector G side p hp u) (endSpatialVector G side p hp v) := by
  rw [positiveCylinderInclusion_mfderiv, positiveCylinderInclusion_mfderiv]
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) p.2.val
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : Completion.PositiveTime → ℝ) p.2 u.2) *
    NormedSpace.fromTangentSpace (𝕜 := ℝ) p.2.val
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : Completion.PositiveTime → ℝ) p.2 v.2) +
    patchedConeInner (endKnot (K := K) side) (nu : ℝ)
      (endBoundaryPoint G side p hp)
      (endSpatialVector G side p hp u) (endSpatialVector G side p hp v) = _
  rw [positiveTime_inclusion_mfderiv, positiveTime_inclusion_mfderiv]

/-- The constructed actual global metric has the original end pairing at
every positive time. No pairing certificate is an input. -/
theorem exists_originalWholePositiveEndMetricWithOriginalVectors
    (G : Completion.Geometry d) (nu : ℕ) (hnu : 0 < nu) :
    ∃ g : ASDGeometry.Metric G,
      ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle (𝓡 4) (ASDGeometry.Complement G) =>
          g.tensor z.proj z.2 z.2) ∧
      ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime)
        (hp : openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
        (u v : TangentSpace Completion.ambientEndModel p),
        g.tensor (endPoint G side p hp) (endVector G side p hp u) (endVector G side p hp v) =
          u.2 * v.2 + patchedConeInner (endKnot (K := K) side) (nu : ℝ)
            (endBoundaryPoint G side p hp)
            (endSpatialVector G side p hp u) (endSpatialVector G side p hp v) := by
  obtain ⟨g,hquad,hg⟩ := exists_originalWholePositiveEndMetric G nu hnu
  refine ⟨g,hquad,?_⟩
  intro side p hp u v
  have h := hg side (p.2, endBoundaryPoint G side p hp)
    (u.2, endSpatialVector G side p hp u) (v.2, endSpatialVector G side p hp v)
  rw [originalEndPoint_mfderiv_originalEndVector,
    originalEndPoint_mfderiv_originalEndVector, originalEndPairing_eq] at h
  exact h

/-- The exact original ProductEndNormalForm field is supplied by this metric
whenever the same metric is used in MetricData. The remaining fields receive
no cone/connection compatibility assertion from this theorem. -/
theorem exists_metric_originalProductEndNormalForm
    (G : Completion.Geometry d) (nu : ℕ) (hnu : 0 < nu) :
    ∃ g : ASDGeometry.Metric G, ∀ D : MetricData G, D.metric = g →
      ProductEndNormalForm G nu D := by
  obtain ⟨g,hquad,hg⟩ := exists_originalWholePositiveEndMetricWithOriginalVectors G nu hnu
  refine ⟨g,?_⟩
  intro D he side p ht hp u v
  rw [he]
  exact hg side p hp u v

end KnotHolonomy.ContractRevision20261025.NativeOriginalProductEndMetric

end -- close original EOF noncomputable section
end -- close additional anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeOriginalProductEndMetric -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeCoveredProductMetricData -/
section

/-!
A genuine MetricData record on the same given completion, with the constructed
product-end metric and the constructed covering adapted charts. A smooth
background metric on the literal Euclidean base Model2 and the zero local
one-forms fill the other raw fields. No compatibility between these choices is
asserted: the actual ConeNormalForm tensor identity, normal transition and
normal connection law, joint Raw and positive-normal convention remain open.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeCoveredProductMetricData
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261025.NativeGivenGeometryBackgroundMetric
open KnotHolonomy.ContractRevision20261025.NativeGivenGeometryAdaptedCharts
open KnotHolonomy.ContractRevision20261025.NativeOriginalProductEndMetric

variable {K : Representative} {d : ImmersedDisk K}

/-- Actual record existence with just the two displayed original properties.
The original full MetricGoal also requires ConeNormalForm for this same record;
that omitted property is not replaced by a receiving hypothesis. -/
theorem exists_metricData_productEnd_and_cover
    (G : Completion.Geometry d) (nu : ℕ) (hnu : 0 < nu) :
    ∃ D : MetricData G,
      (∀ s : Completion.Surface d,
        Completion.surfaceMap d s ∈ (D.normalCharts s).chart.target) ∧
      ProductEndNormalForm G nu D := by
  classical
  obtain ⟨g,hg⟩ := exists_metric_originalProductEndNormalForm G nu hnu
  let b : SmoothMetric (n := 2) (Model 2) :=
    Classical.choice (exists_background_smoothMetric (n := 2) (M := Model 2))
  let D : MetricData G := {
    metric := g
    normalCharts := givenNormalCharts G
    surfaceMetrics := fun _ => b
    normalConnections := fun _ _ => 0
  }
  exact ⟨D, givenNormalCharts_cover G, hg D rfl⟩

end KnotHolonomy.ContractRevision20261025.NativeCoveredProductMetricData

end -- close original EOF noncomputable section
end -- close additional anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeCoveredProductMetricData -/

/- BEGIN EXACT BODY KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric -/
section

/-!
The literal original cone tensor transported through one ACTUAL adapted
normal chart of the SAME given completion. The inverse coordinate map is
literally C.chart.symm composed with the original complement inclusion.
Its derivative, and the actual inclusion derivative on the open target,
supply every tangent conversion below.

The local metric is constructed on the entire punctured target of this C.
Its positivity and smoothness use the already qualified literal coordinate
cone calculation. The ambient-complement tensor agrees with this local
metric under the actual open inclusion, and its pairing on the ORIGINAL
normalChartVector is exactly the original coneTensor formula.

No equality between different charts, fiber-linear transition, normal
orientation, prescribed end agreement, global ConeNormalForm, or joint Raw
is asserted. Those original compatibility and construction obligations
remain separate. This is an unqualified source candidate.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261025.NativeLiteralConePositiveTensor
open KnotHolonomy.ContractRevision20261025.NativeLiteralConeLocalMetric
open KnotHolonomy.ContractRevision20261025.NativeNormalMeridianTangent

variable {K : Representative} {d : ImmersedDisk K}

/-- The actual chart target inside the original completed complement. -/
def originalChartConeOpen (G : Completion.Geometry d) (C : AdaptedNormalChart G) :
    TopologicalSpace.Opens (Complement G) :=
  ⟨Subtype.val ⁻¹' C.chart.target, C.chart.open_target.preimage continuous_subtype_val⟩

/-- This globally defined auxiliary map is used smoothly only on its real
chart target. Its values elsewhere are not claimed to be coordinates. -/
def originalChartCoordinates (G : Completion.Geometry d) (C : AdaptedNormalChart G) :
    Complement G → Model 4 :=
  C.chart.symm ∘ Subtype.val

theorem originalChartCoordinates_mem_source
    (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (q : Complement G) (hq : q ∈ originalChartConeOpen G C) :
    originalChartCoordinates G C q ∈ C.chart.source :=
  C.chart.map_target hq

theorem originalChartCoordinates_off_axis
    (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (q : Complement G) (hq : q ∈ originalChartConeOpen G C) :
    ¬ ((originalChartCoordinates G C q) 2 = 0 ∧
      (originalChartCoordinates G C q) 3 = 0) := by
  intro hz
  apply q.property
  have hs := (C.surface_iff (originalChartCoordinates G C q)
    (originalChartCoordinates_mem_source G C q hq)).mpr hz
  have he : C.chart (originalChartCoordinates G C q) = q.val := C.chart.right_inv hq
  exact he ▸ hs

/-- The genuine two-sided chart differentiability comes from its original
fields, with the fixed given ambient atlas. -/
theorem originalChart_mdifferentiable
    (G : Completion.Geometry d) (C : AdaptedNormalChart G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    C.chart.MDifferentiable 𝓘(ℝ, Model 4) (𝓡 4) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ⟨C.smooth.mdifferentiableOn (by simp),
    C.smooth_inverse.mdifferentiableOn (by simp)⟩

theorem originalChartCoordinates_contMDiffAt
    (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (q : Complement G) (hq : q ∈ originalChartConeOpen G C) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4) ∞ (originalChartCoordinates G C) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hq)).comp q
    ((contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞)) q)

/-- Actual inverse-chart and original-complement derivatives are injective;
there is no assumed tangent identification. -/
theorem originalChartCoordinates_mfderiv_injective
    (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (q : Complement G) (hq : q ∈ originalChartConeOpen G C) :
    Injective (mfderiv (𝓡 4) 𝓘(ℝ, Model 4) (originalChartCoordinates G C) q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hC := originalChart_mdifferentiable G C
  have hi : MDifferentiableAt (𝓡 4) (𝓡 4)
      (Subtype.val : Complement G → Completion.Ambient d) q :=
    (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞)).mdifferentiableAt
      (by simp)
  rw [originalChartCoordinates, mfderiv_comp q (hC.mdifferentiableAt_symm hq) hi]
  exact (hC.symm.mfderiv_injective hq).comp (inclusion_mfderiv_invertible G q).injective

/-- Coordinate vectors are obtained from the actual inverse-coordinate
derivative and the canonical normed-space tangent equivalence. -/
def originalChartCoordinateDerivative
    (G : Completion.Geometry d) (C : AdaptedNormalChart G) (q : Complement G) :
    TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ)
    (originalChartCoordinates G C q)).toContinuousLinearMap.comp
    (mfderiv (𝓡 4) 𝓘(ℝ, Model 4) (originalChartCoordinates G C) q)

theorem originalChartCoordinateDerivative_injective
    (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (q : Complement G) (hq : q ∈ originalChartConeOpen G C) :
    Injective (originalChartCoordinateDerivative G C q) := by
  intro u v h
  apply originalChartCoordinates_mfderiv_injective G C q hq
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ)
    (originalChartCoordinates G C q)).injective
  exact h

/-- The same original normal-chart point lies in this actual target. -/
theorem normalChartPoint_mem_originalChartConeOpen
    (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    normalChartPoint G C z hz hn ∈ originalChartConeOpen G C :=
  C.chart.map_source hz

theorem originalChartCoordinates_normalChartPoint
    (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    originalChartCoordinates G C (normalChartPoint G C z hz hn) = z :=
  C.chart.left_inv hz

/-- The ORIGINAL normalChartVector is inverted by the derivative of this
same actual chart. Both inverse cancellations are genuine chain rules. -/
theorem originalChartCoordinateDerivative_normalChartVector
    (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
    (u : Model 4) :
    originalChartCoordinateDerivative G C (normalChartPoint G C z hz hn)
      (normalChartVector G C z hz hn u) = u := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let q := normalChartPoint G C z hz hn
  have hC := originalChart_mdifferentiable G C
  have hi : MDifferentiableAt (𝓡 4) (𝓡 4)
      (Subtype.val : Complement G → Completion.Ambient d) q :=
    (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞)).mdifferentiableAt
      (by simp)
  have hd := mfderiv_comp q
    (hC.mdifferentiableAt_symm (C.chart.map_source hz)) hi
  have hc := DFunLike.congr_fun (hC.symm_comp_deriv hz)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
  change mfderiv (𝓡 4) 𝓘(ℝ, Model 4) C.chart.symm (C.chart z)
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)) =
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u at hc
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) (C.chart.symm (C.chart z))
    (mfderiv (𝓡 4) 𝓘(ℝ, Model 4)
      (C.chart.symm ∘ (Subtype.val : Complement G → Completion.Ambient d)) q
      ((mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : Complement G → Completion.Ambient d) q).inverse
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)))) = u
  rw [hd]
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) (C.chart.symm (C.chart z))
    (mfderiv (𝓡 4) 𝓘(ℝ, Model 4) C.chart.symm (C.chart z)
      (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : Complement G → Completion.Ambient d) q
        ((mfderiv (𝓡 4) (𝓡 4)
          (Subtype.val : Complement G → Completion.Ambient d) q).inverse
          (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u))))) = u
  rw [(inclusion_mfderiv_invertible G q).self_apply_inverse, hc, C.chart.left_inv hz]
  exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).apply_symm_apply u

/-- A tensor on the original complement, used only on the actual chart
target. No regularity or metric claim is made at its other auxiliary values. -/
def originalChartConeTensor (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (q : Complement G) :
    TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
  finiteDimensionalBilinearPullback
    (literalConeTensorCLM nu b a (originalChartCoordinates G C q))
    (originalChartCoordinateDerivative G C q)

theorem originalChartConeTensor_apply
    (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (q : Complement G)
    (u v : TangentSpace (𝓡 4) q) :
    originalChartConeTensor G C nu b a q u v =
      coneTensor nu b a (originalChartCoordinates G C q)
        (originalChartCoordinateDerivative G C q u)
        (originalChartCoordinateDerivative G C q v) := by
  unfold originalChartConeTensor
  rw [finiteDimensionalBilinearPullback_apply]
  exact literalConeTensorCLM_apply nu b a (originalChartCoordinates G C q)
    (originalChartCoordinateDerivative G C q u)
    (originalChartCoordinateDerivative G C q v)

/-- Literal agreement on the original normalChartVector, with the same
base metric, connection, radius and integer angle. -/
theorem originalChartConeTensor_normalChartVector
    (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (z : Model 4) (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
    (u v : Model 4) :
    originalChartConeTensor G C nu b a (normalChartPoint G C z hz hn)
      (normalChartVector G C z hz hn u) (normalChartVector G C z hz hn v) =
      coneTensor nu b a z u v := by
  rw [originalChartConeTensor_apply,
    originalChartCoordinateDerivative_normalChartVector,
    originalChartCoordinateDerivative_normalChartVector,
    originalChartCoordinates_normalChartPoint]

/-- The inverse coordinates on the whole actual punctured target. -/
def originalChartLocalCoordinates (G : Completion.Geometry d) (C : AdaptedNormalChart G) :
    originalChartConeOpen G C → Model 4 :=
  originalChartCoordinates G C ∘ Subtype.val

theorem originalChartLocalCoordinates_contMDiff
    (G : Completion.Geometry d) (C : AdaptedNormalChart G) :
    ContMDiff (𝓡 4) 𝓘(ℝ, Model 4) ∞ (originalChartLocalCoordinates G C) := by
  intro q
  exact (originalChartCoordinates_contMDiffAt G C q.val q.property).comp q
    ((contMDiff_subtype_val (I := 𝓡 4) (U := originalChartConeOpen G C) (n := ∞)) q)

def originalChartLocalCoordinateDerivative
    (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (q : originalChartConeOpen G C) : TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ)
    (originalChartLocalCoordinates G C q)).toContinuousLinearMap.comp
    (mfderiv (𝓡 4) 𝓘(ℝ, Model 4) (originalChartLocalCoordinates G C) q)

/-- Compatibility uses the derivative of the real open inclusion. -/
theorem originalChartLocalCoordinateDerivative_inclusion
    (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (q : originalChartConeOpen G C) (v : TangentSpace (𝓡 4) q) :
    originalChartLocalCoordinateDerivative G C q v =
      originalChartCoordinateDerivative G C q.val
        (mfderiv (𝓡 4) (𝓡 4)
          (Subtype.val : originalChartConeOpen G C → Complement G) q v) := by
  have hc := (originalChartCoordinates_contMDiffAt G C q.val q.property).mdifferentiableAt
    (by simp)
  have hi : MDifferentiableAt (𝓡 4) (𝓡 4)
      (Subtype.val : originalChartConeOpen G C → Complement G) q :=
    (contMDiff_subtype_val (I := 𝓡 4) (U := originalChartConeOpen G C) (n := ∞)).mdifferentiableAt
      (by simp)
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) (originalChartCoordinates G C q.val)
    (mfderiv (𝓡 4) 𝓘(ℝ, Model 4)
      (originalChartCoordinates G C ∘
        (Subtype.val : originalChartConeOpen G C → Complement G)) q v) = _
  rw [mfderiv_comp_apply q hc hi v]
  rfl

theorem originalChartLocalCoordinateDerivative_injective
    (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (q : originalChartConeOpen G C) :
    Injective (originalChartLocalCoordinateDerivative G C q) := by
  have hi : IsImmersion (𝓡 4) (𝓡 4) ∞
      (Subtype.val : originalChartConeOpen G C → Complement G) :=
    IsImmersion.of_opens (originalChartConeOpen G C)
  intro u v h
  apply hi.mfderiv_injective (by simp) q
  apply originalChartCoordinateDerivative_injective G C q.val q.property
  rw [← originalChartLocalCoordinateDerivative_inclusion,
    ← originalChartLocalCoordinateDerivative_inclusion]
  exact h

def originalChartLocalTensor (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (q : originalChartConeOpen G C) :
    TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
  finiteDimensionalBilinearPullback
    (literalConeTensorCLM nu b a (originalChartLocalCoordinates G C q))
    (originalChartLocalCoordinateDerivative G C q)

theorem originalChartLocalTensor_apply
    (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (q : originalChartConeOpen G C)
    (u v : TangentSpace (𝓡 4) q) :
    originalChartLocalTensor G C nu b a q u v =
      coneTensor nu b a (originalChartLocalCoordinates G C q)
        (originalChartLocalCoordinateDerivative G C q u)
        (originalChartLocalCoordinateDerivative G C q v) := by
  unfold originalChartLocalTensor
  rw [finiteDimensionalBilinearPullback_apply]
  exact literalConeTensorCLM_apply nu b a (originalChartLocalCoordinates G C q)
    (originalChartLocalCoordinateDerivative G C q u)
    (originalChartLocalCoordinateDerivative G C q v)

theorem originalChartLocalTensor_symmetric
    (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (q : originalChartConeOpen G C)
    (u v : TangentSpace (𝓡 4) q) :
    originalChartLocalTensor G C nu b a q u v =
      originalChartLocalTensor G C nu b a q v u := by
  unfold originalChartLocalTensor
  rw [finiteDimensionalBilinearPullback_apply, finiteDimensionalBilinearPullback_apply]
  exact literalConeTensorCLM_symmetric nu b a (originalChartLocalCoordinates G C q)
    (originalChartLocalCoordinateDerivative G C q u)
    (originalChartLocalCoordinateDerivative G C q v)

theorem originalChartLocalTensor_positive
    (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (nu : ℕ) (hnu : 0 < nu) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (q : originalChartConeOpen G C)
    (v : TangentSpace (𝓡 4) q) (hv : v ≠ 0) :
    0 < originalChartLocalTensor G C nu b a q v v := by
  apply literalConeTensorCLM_positive nu hnu b a (originalChartLocalCoordinates G C q)
    (originalChartLocalCoordinateDerivative G C q v)
    (originalChartCoordinates_off_axis G C q.val q.property)
  intro hzero
  apply hv
  apply originalChartLocalCoordinateDerivative_injective G C q
  simpa only [map_zero] using hzero

/-- Smoothness follows by composition with the actual tangent map, using
the already qualified off-axis coordinate calculation. -/
theorem originalChartLocalTensor_quadratic_contMDiff
    (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a) :
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun q : TangentBundle (𝓡 4) (originalChartConeOpen G C) =>
        originalChartLocalTensor G C nu b a q.proj q.2 q.2) := by
  have hc := originalChartLocalCoordinates_contMDiff G C
  have hx : ContMDiff (𝓡 4).tangent 𝓘(ℝ, Model 4) ∞
      (fun q : TangentBundle (𝓡 4) (originalChartConeOpen G C) =>
        originalChartLocalCoordinates G C q.proj) :=
    hc.comp (contMDiff_proj _)
  have hv : ContMDiff (𝓡 4).tangent 𝓘(ℝ, Model 4) ∞
      (fun q : TangentBundle (𝓡 4) (originalChartConeOpen G C) =>
        originalChartLocalCoordinateDerivative G C q.proj q.2) :=
    (contMDiff_snd_tangentBundle_modelSpace (Model 4) 𝓘(ℝ, Model 4) (n := ∞)).comp
      (hc.contMDiff_tangentMap (by simp))
  have hp := hx.prodMk_space hv
  have h : ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun q : TangentBundle (𝓡 4) (originalChartConeOpen G C) =>
        coneTensor nu b a (originalChartLocalCoordinates G C q.proj)
          (originalChartLocalCoordinateDerivative G C q.proj q.2)
          (originalChartLocalCoordinateDerivative G C q.proj q.2)) := by
    intro q
    exact (literal_cone_quadratic_contDiffAt nu b a ha
      (originalChartLocalCoordinates G C q.proj)
      (originalChartLocalCoordinateDerivative G C q.proj q.2)
      (originalChartCoordinates_off_axis G C q.proj.val q.proj.property)).contMDiffAt.comp q (hp q)
  simpa only [originalChartLocalTensor_apply] using h

theorem originalChartLocalTensor_polarization
    (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (q : originalChartConeOpen G C)
    (u v : TangentSpace (𝓡 4) q) :
    originalChartLocalTensor G C nu b a q u v =
      (originalChartLocalTensor G C nu b a q (u + v) (u + v) -
        originalChartLocalTensor G C nu b a q u u -
        originalChartLocalTensor G C nu b a q v v) / 2 := by
  simp only [map_add, add_apply]
  rw [originalChartLocalTensor_symmetric G C nu b a q v u]
  ring

theorem originalChartLocalTensor_coefficients_smooth
    (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a)
    (q : originalChartConeOpen G C) (i j : Fin 4) :
    ContDiffOn ℝ ∞
      (fun x : Model 4 => originalChartLocalTensor G C nu b a
        ((extChartAt (𝓡 4) q).symm x) (chartFrame q x i) (chartFrame q x j))
      (extChartAt (𝓡 4) q).target := by
  have hc (w : Model 4) : ContDiffOn ℝ ∞
      (fun x : Model 4 => originalChartLocalTensor G C nu b a ((extChartAt (𝓡 4) q).symm x)
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) q).symm x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w))
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) q).symm x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)))
      (extChartAt (𝓡 4) q).target :=
    ((originalChartLocalTensor_quadratic_contMDiff G C nu b a ha).comp_contMDiffOn
      (BoundaryConeMetric.chartPushVector_contMDiffOn q w)).contDiffOn
  have h := (((hc (EuclideanSpace.basisFun (Fin 4) ℝ i +
      EuclideanSpace.basisFun (Fin 4) ℝ j)).sub
      (hc (EuclideanSpace.basisFun (Fin 4) ℝ i))).sub
      (hc (EuclideanSpace.basisFun (Fin 4) ℝ j))).div_const 2
  apply h.congr
  intro x _
  simpa only [chartFrame, map_add, add_apply] using
    (originalChartLocalTensor_polarization G C nu b a _ (chartFrame q x i) (chartFrame q x j))

/-- All four original SmoothMetric fields on this actual punctured chart
target are constructed. The connection smoothness is exactly the local
condition already required by ConeNormalForm. -/
def originalChartLocalMetric (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (nu : ℕ) (hnu : 0 < nu) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a) :
    SmoothMetric (n := 4) (originalChartConeOpen G C) where
  tensor := originalChartLocalTensor G C nu b a
  symmetric := originalChartLocalTensor_symmetric G C nu b a
  positive := originalChartLocalTensor_positive G C nu hnu b a
  coefficients_smooth := originalChartLocalTensor_coefficients_smooth G C nu b a ha

/-- The local metric is the actual inclusion pullback of the same
original-complement tensor evaluated above on normalChartVector. -/
theorem originalChartLocalMetric_inclusion_pullback
    (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (nu : ℕ) (hnu : 0 < nu) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a)
    (q : originalChartConeOpen G C) (u v : TangentSpace (𝓡 4) q) :
    (originalChartLocalMetric G C nu hnu b a ha).tensor q u v =
      originalChartConeTensor G C nu b a q.val
        (mfderiv (𝓡 4) (𝓡 4)
          (Subtype.val : originalChartConeOpen G C → Complement G) q u)
        (mfderiv (𝓡 4) (𝓡 4)
          (Subtype.val : originalChartConeOpen G C → Complement G) q v) := by
  change originalChartLocalTensor G C nu b a q u v = _
  rw [originalChartLocalTensor_apply, originalChartConeTensor_apply,
    originalChartLocalCoordinateDerivative_inclusion,
    originalChartLocalCoordinateDerivative_inclusion]
  rfl

end KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric

end -- close original EOF noncomputable section
end -- close additional anonymous isolation section
/- END EXACT BODY KnotHolonomy.ContractRevision20261025.NativeGivenGeometryChartConeMetric -/
