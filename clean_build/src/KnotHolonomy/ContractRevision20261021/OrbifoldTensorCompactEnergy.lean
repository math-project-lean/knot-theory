import KnotHolonomy.ContractRevision20261021.IntrinsicTensorPullbackBound
import KnotHolonomy.ContractRevision20261021.IntrinsicMetricNormContinuity
import KnotHolonomy.ContractRevision20261021.CoreGraphSequence
import KnotHolonomy.ContractRevision20261020.NativeReferenceCoverEnergy
import KnotHolonomy.ContractRevision20261020.NativeAmbientScalarIntegration

/-!
SOURCE ONLY. A genuine all-rank orbifold-smooth physical tensor has locally
bounded NEW intrinsic scalar energy along the entire actual ambient space,
including its deleted surface. The same smooth full-source lift and same
positive actual cover metric control every tangent slot. The actual metric
volume then gives finite energy on an ambient compact set; its punctured
complement is never declared compact.

IntrinsicTensorPullbackBound and IntrinsicMetricNormContinuity are currently
separate SOURCE ONLY suppliers. This module does not promote them to native
verification, transport old vector MemLp, assume a global tensor norm bound,
or prove a full Sobolev-domain density theorem.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.OrbifoldTensorCompactEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates
open KnotHolonomy.ContractRevision20261021.IntrinsicTensorPullbackBound
open KnotHolonomy.ContractRevision20261021.IntrinsicMetricNormContinuity
open KnotHolonomy.ContractRevision20261020.NativeReferenceCoverEnergy
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetric
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricRegularity
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricBounds
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverSections
open KnotHolonomy.ContractRevision20261020.NativeAmbientMetricVolume
open KnotHolonomy.ContractRevision20261020.NativeAmbientScalarIntegration

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- The NEW coefficient norm of this actual tensor, squared. -/
def actualOrbifoldTensorScalarEnergy {p : ℕ} (T : CovariantTensor S.bundle p)
    (q : ASDGeometry.Complement S.completion) : ℝ :=
  ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T q‖ ^ 2

theorem actualOrbifoldTensorScalarEnergy_nonneg {p : ℕ}
    (T : CovariantTensor S.bundle p) (q : ASDGeometry.Complement S.completion) :
    0 ≤ actualOrbifoldTensorScalarEnergy S T q := sq_nonneg _

theorem actualOrbifoldTensorScalarEnergy_continuous {p : ℕ}
    (T : CovariantTensor S.bundle p) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    CovariantSobolev.SmoothTensor AdjointModel T →
      Continuous (actualOrbifoldTensorScalarEnergy S T) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro hT
  exact (actualMetricTensor_norm_continuous AdjointModel S.metricData.metric
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (basisFiberGram KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis)
    (fixedAdjointFiberGram_constant S.bundle S.adjoint
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis) T hT).pow 2

include hS in
/-- One compact FULL cover and one actual lift bound the same physical
tensor through all sheets, at any finite rank. -/
theorem actualOrbifoldTensorScalarEnergy_cover_compact_bound {p : ℕ}
    (T : CovariantTensor S.bundle p)
    (hT : OrbifoldSmoothTensor S.bundle S.atlas p T)
    (s : Completion.Surface d) (P : Set (Model 4)) (hP : IsCompact P)
    (hPsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
        z.val ∈ P → actualOrbifoldTensorScalarEnergy S T
          (coverPoint nu (S.atlas.charts s).chart z) ≤ B := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  obtain ⟨f,hf,heq,_hdeck⟩ := hT s
  obtain ⟨c,hc,hlower⟩ := actualCoverMetricTensor_compact_lower_bound nu
    (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s)
    (hS.metric.2.1.2.1 s) P hP
  letI : SeminormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.seminormedAddCommGroup
  obtain ⟨M,hM⟩ := hP.exists_bound_of_continuousOn
    (f := f) (hf.continuousOn.mono hPsub)
  let B : ℝ := ((4 : ℝ)^p+1) * (max 0 M * (1+c⁻¹)^p)
  have hBn : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B^2,sq_nonneg B,?_⟩
  intro z hz
  have hL (v : Model 4) : c * ‖v‖^2 ≤
      S.metricData.metric.tensor (coverPoint nu (S.atlas.charts s).chart z)
        (coverTangent nu (S.atlas.charts s).chart z v)
        (coverTangent nu (S.atlas.charts s).chart z v) := by
    rw [actualAtlasCover_metric S hS]
    exact hlower z.val hz v
  have hbound := actualTensor_norm_bound_of_pullback AdjointModel
    S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    T (coverPoint nu (S.atlas.charts s).chart z)
    (coverTangent nu (S.atlas.charts s).chart z).toLinearMap
    ((S.atlas.charts s).fiberIsometry z) (f z.val) (heq z)
    c hc hL (max 0 M) ((hM z.val hz).trans (le_max_right _ _))
  exact (sq_le_sq₀ (norm_nonneg _) hBn).mpr hbound

include hS in
/-- The compact full preimage gives a genuine ambient neighborhood bound;
no preferred chart is chosen as a discontinuous function of the point. -/
theorem actualOrbifoldTensorScalarEnergy_normal_neighborhood_bound {p : ℕ}
    (T : CovariantTensor S.bundle p)
    (hT : OrbifoldSmoothTensor S.bundle S.atlas p T)
    (s : Completion.Surface d) (x : Completion.Ambient d)
    (hx : x ∈ (S.atlas.charts s).chart.chart.target) :
    ∃ (V : Set (Completion.Ambient d)) (B : ℝ), IsOpen V ∧ x ∈ V ∧ 0 ≤ B ∧
      ∀ q : ASDGeometry.Complement S.completion, q.val ∈ V →
        actualOrbifoldTensorScalarEnergy S T q ≤ B := by
  let C := (S.atlas.charts s).chart
  obtain ⟨Q,hQ,hcenter,hQsource⟩ := exists_compact_subset C.chart.open_source (C.chart.map_target hx)
  let P := ASDGeometry.normalUniformizingCoordinates nu ⁻¹' Q
  have hP : IsCompact P := actualNormalUniformizingCoordinates_preimage_isCompact nu Q hQ
  have hPsource : P ⊆ ASDGeometry.uniformizingSource S.completion nu C := fun _ hz => hQsource hz
  obtain ⟨B,hBn,hbound⟩ := actualOrbifoldTensorScalarEnergy_cover_compact_bound
    S hS T hT s P hP hPsource
  let V := C.chart '' interior Q
  have hVo : IsOpen V := C.chart.isOpen_image_of_subset_source isOpen_interior
    (interior_subset.trans hQsource)
  refine ⟨V,B,hVo,⟨C.chart.symm x,hcenter,C.chart.right_inv hx⟩,hBn,?_⟩
  intro q hq
  obtain ⟨y,hyQ,hyq⟩ := hq
  have hy : y ∈ C.chart.source := hQsource (interior_subset hyQ)
  have hn : ¬ (y 2 = 0 ∧ y 3 = 0) := by
    intro hn
    have hsurf := (C.surface_iff y hy).mpr hn
    rw [hyq] at hsurf
    exact q.property hsurf
  obtain ⟨z,hzpoint,_⟩ := actualNormalChartPoint_has_coverPoint S.completion nu
    hS.metric.1 C y hy hn
  have hzcoord : ASDGeometry.normalUniformizingCoordinates nu z.val = y :=
    C.chart.injOn z.property.1 hy (congrArg Subtype.val hzpoint)
  have hzP : z.val ∈ P := by
    change ASDGeometry.normalUniformizingCoordinates nu z.val ∈ Q
    rw [hzcoord]
    exact interior_subset hyQ
  have hzq : coverPoint nu C z = q := hzpoint.trans (Subtype.ext hyq)
  have h := hbound z hzP
  rw [hzq] at h
  exact h

include hS in
theorem actualOrbifoldTensorScalarEnergy_locallyBoundedAlongComplement {p : ℕ}
    (T : CovariantTensor S.bundle p)
    (hOrb : OrbifoldSmoothTensor S.bundle S.atlas p T) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    CovariantSobolev.SmoothTensor AdjointModel T →
      LocallyBoundedAlongComplement S.completion (actualOrbifoldTensorScalarEnergy S T) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro hT
  apply locallyBoundedAlongComplement_of_surface_bounds S.completion _
    (actualOrbifoldTensorScalarEnergy_continuous S T hT)
  intro s
  obtain ⟨V,B,hVo,hsV,_hBn,hbound⟩ :=
    actualOrbifoldTensorScalarEnergy_normal_neighborhood_bound S hS T hOrb s
      (Completion.surfaceMap d s) (S.atlas.covers_surface s)
  exact ⟨V,B,hVo,hsV,hbound⟩

include hS in
/-- Finite scalar energy of this SAME all-rank physical tensor on an
ambient compact set, including all of its full normal neighborhoods. -/
theorem actualOrbifoldTensorScalarEnergy_integrableOn_ambient_compact {p : ℕ}
    (T : CovariantTensor S.bundle p)
    (hOrb : OrbifoldSmoothTensor S.bundle S.atlas p T)
    (C : Set (Completion.Ambient d)) (hC : IsCompact C) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    CovariantSobolev.SmoothTensor AdjointModel T →
      IntegrableOn (actualOrbifoldTensorScalarEnergy S T)
        ((Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ⁻¹' C)
        S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro hT
  have hvol := actualAmbientMetricVolume_isLocallyFiniteMeasure S.completion nu hS.metric.1
    S.metricData hS.metric.2.1 S.measure hS.volume
  exact actualScalar_integrableOn_ambient_compact S.completion S.measure hvol
    (actualOrbifoldTensorScalarEnergy S T)
    (actualOrbifoldTensorScalarEnergy_continuous S T hT).aestronglyMeasurable
    (actualOrbifoldTensorScalarEnergy_nonneg S T)
    (actualOrbifoldTensorScalarEnergy_locallyBoundedAlongComplement S hS T hOrb hT) C hC

#print axioms actualOrbifoldTensorScalarEnergy_nonneg
#print axioms actualOrbifoldTensorScalarEnergy_continuous
#print axioms actualOrbifoldTensorScalarEnergy_cover_compact_bound
#print axioms actualOrbifoldTensorScalarEnergy_normal_neighborhood_bound
#print axioms actualOrbifoldTensorScalarEnergy_locallyBoundedAlongComplement
#print axioms actualOrbifoldTensorScalarEnergy_integrableOn_ambient_compact
end KnotHolonomy.ContractRevision20261021.OrbifoldTensorCompactEnergy
