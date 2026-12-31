import Pro002V004.OriginalActualBodyHigherAssembly

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 178000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open OriginalASDSelectedSourceUsesItsActualFrames
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
open OriginalASDRegularSourcePRO002HigherFullAxisAffineTensorSlots
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDMeasuredPRO002CompactSmoothNativeReturn
open OriginalASDMeasuredPRO002AxisHigherNativeWeakReads
open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead

namespace KnotHolonomy.ProofExecution20261113.OriginalTheLiteralZeroSlotHasItsTwelveSquareIntegrableAxisCoordinates

universe u

/-- At rank one the complete ordered read has one tangent index. Its
permutation to color first is the given body map on the nose. -/
private theorem read_body (b : CoverOneTensor) :
    oneReadTwelve color_dimension (fullTensorCoefficients 1 b) = tensorBodyRead b := by
  apply PiLp.ext
  rintro ⟨c, i⟩
  rw [tensorBodyRead_has_all_twelve_literal_coordinates]
  change oneReadTwelve color_dimension (fullTensorCoefficients 1 b) (c, i) = _
  rw [oneReadTwelve_value]
  simp only [fullTensorCoefficients, EuclideanSpace.basisFun_apply, WithLp.ofLp_toLp]

/-- This step uses an almost-everywhere equality only for integrability.
In particular the representative of the Lp class does not determine the
pointwise values claimed below. -/
private theorem body_memLp (ρ : Measure V) (b : V → CoverOneTensor)
    (f : Lp (FullRead 1) 2 ρ)
    (h : (fun z => f z) =ᵐ[ρ] fun z => fullTensorCoefficients 1 (b z)) :
    MemLp (fun z => tensorBodyRead (b z)) 2 ρ := by
  let σ := (oneReadTwelve color_dimension).toContinuousLinearEquiv.toContinuousLinearMap
  refine (memLp_congr_ae ?_).mp (Lp.memLp (σ.compLpL 2 ρ f))
  filter_upwards [σ.coeFn_compLpL f, h] with z hz hf
  change σ.compLpL 2 ρ f z = tensorBodyRead (b z)
  rw [hz, hf]
  exact read_body (b z)

/-- The full tensor is evaluated at the affine point and the tangent
argument is changed by the linear part. Both operations are pointwise
on the entire inverse image of the off-axis source. -/
private theorem body_smooth (Off : Set V) (θ : V → CoverOneTensor)
    (hθ : ContDiffOn ℝ ∞ θ Off) (center : V) (L : V ≃L[ℝ] V) :
    let coord := fun z : V => center + L z
    ContDiffOn ℝ ∞ (fun z : V => tensorBodyRead
      ((θ (coord z)).compContinuousLinearMap (fun _ : Fin 1 => L.toContinuousLinearMap)))
      (coord ⁻¹' Off) := by
  intro coord
  let D := coord ⁻¹' Off
  let σ := (oneReadTwelve color_dimension).toContinuousLinearEquiv.toContinuousLinearMap
  let slot := affineTensorSlotRead 1 L.toContinuousLinearMap
  have hc : ContDiff ℝ ∞ coord := contDiff_const.add L.contDiff
  have hp : ContDiffOn ℝ ∞ (θ ∘ coord) D :=
    hθ.comp hc.contDiffOn (fun _ hz => hz)
  have hr : ContDiffOn ℝ ∞ ((literalFullTensorCoordinate 1) ∘ (θ ∘ coord)) D :=
    (literalFullTensorCoordinate 1).contDiff.comp_contDiffOn hp
  apply (σ.contDiff.comp_contDiffOn (slot.contDiff.comp_contDiffOn hr)).congr
  intro z _hz
  change tensorBodyRead _ = oneReadTwelve color_dimension
    (affineTensorSlotRead 1 L.toContinuousLinearMap (fullTensorCoefficients 1 (θ (coord z))))
  rw [same_affine_tensor_read_is_the_literal_change_in_every_slot, read_body]

/-- Only the native zero slot is supplied. The bounded full-axis read
provides square integrability on the window, while smoothness comes
from the physical tensor and is asserted only away from the axis. -/
theorem the_literal_zero_slot_has_its_twelve_square_integrable_axis_coordinates :
∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let g := S.metricData.metric
    let A := S.reference.val.val
    let D := S.nativeAdjoint
    0 < ν → S.GeometryConditions →
    ∀ (s : Completion.Surface disk) (_q0 : P) (center : V) (L : V ≃L[ℝ] V)
      (W : Set V),
      let C := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource G ν C.chart
      let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart
      let coord := fun z : V => center + L z
      let What := coord ⁻¹' W
      let flatHat := (volume : Measure V).restrict What
      IsOpen W → IsCompact (closure W) → closure W ⊆ U →
      ∀ T : ASDAdjoint.CovariantTensor E 1,
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ x : ASDDomains.Sobolev E J S.atlas g μ A D 1 0,
      ((fun q : P => x.val 0 q) =ᵐ[μ] fun q =>
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
          ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q)) →
      let θ := actualOriginalNativeTensorRawCoverRead E C 1 T
      let u := fun z : V => tensorBodyRead
        ((θ (coord z)).compContinuousLinearMap (fun _ : Fin 1 => L.toContinuousLinearMap))
      MemLp u 2 flatHat ∧
      ContDiffOn ℝ ∞ u (coord ⁻¹' Off) ∧
      ∀ (z : V) (r : Fin 3 × Fin 4), u z r =
        (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr
          (θ (coord z) (fun _ => L (EuclideanSpace.basisFun (Fin 4) ℝ r.2)))
          (Fin.cast color_dimension.symm r.1) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ : MeasurableSpace P := borel _
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ g A D hν hGeom s q0 center L W C U Off coord What flatHat
    hW hCompact hWU T hT x hx θ u
  have hTarget (z : Off) (_hz : z.val ∈ closure W) :
      ASDAdjoint.coverPoint ν C.chart z ∈ (originalComplementAdaptedChart G C.chart q0).target := by
    rw [original_complement_adapted_chart_target]
    change ASDGeometry.uniformizingMap G ν C.chart z.val ∈ C.chart.chart.target
    exact C.chart.chart.map_source z.property.1
  let X := originalNativeSobolevSubmodule S 1 0
  have hX := originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 0
  let xv : X := ⟨x.val, by
    change x.val ∈ (originalNativeSobolevSubmodule S 1 0 : Set _)
    exact Eq.mpr (congrArg (fun B : Set (ASDDomains.JetSpace S.measure 1 0) =>
      x.val ∈ B) hX) x.property⟩
  obtain ⟨read, _hWeak, hPhysical, _hCore⟩ :=
    same_original_native_tensor_has_its_bounded_affine_full_axis_weak_reads
      S hν hGeom s q0 center L 1 0 W hW hCompact hWU hTarget X hX
  refine ⟨?_, ?_, ?_⟩
  · exact body_memLp flatHat
      (fun z => (θ (coord z)).compContinuousLinearMap
        (fun _ : Fin 1 => L.toContinuousLinearMap))
      (read [] xv) (hPhysical xv T hx)
  · exact body_smooth Off θ
      (same_smooth_native_tensor_has_its_smooth_original_raw_cover_read S hν.ne' s 1 T hT)
      center L
  · intro z r
    exact tensorBodyRead_has_all_twelve_literal_coordinates
      ((θ (coord z)).compContinuousLinearMap (fun _ : Fin 1 => L.toContinuousLinearMap)) r

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let g := S.metricData.metric
    let A := S.reference.val.val
    let D := S.nativeAdjoint
    0 < ν → S.GeometryConditions →
    ∀ (s : Completion.Surface disk) (_q0 : P) (center : V) (L : V ≃L[ℝ] V)
      (W : Set V),
      let C := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource G ν C.chart
      let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart
      let coord := fun z : V => center + L z
      let What := coord ⁻¹' W
      let flatHat := (volume : Measure V).restrict What
      IsOpen W → IsCompact (closure W) → closure W ⊆ U →
      ∀ T : ASDAdjoint.CovariantTensor E 1,
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ x : ASDDomains.Sobolev E J S.atlas g μ A D 1 0,
      ((fun q : P => x.val 0 q) =ᵐ[μ] fun q =>
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
          ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q)) →
      let θ := actualOriginalNativeTensorRawCoverRead E C 1 T
      let u := fun z : V => tensorBodyRead
        ((θ (coord z)).compContinuousLinearMap (fun _ : Fin 1 => L.toContinuousLinearMap))
      MemLp u 2 flatHat ∧
      ContDiffOn ℝ ∞ u (coord ⁻¹' Off) ∧
      ∀ (z : V) (r : Fin 3 × Fin 4), u z r =
        (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr
          (θ (coord z) (fun _ => L (EuclideanSpace.basisFun (Fin 4) ℝ r.2)))
          (Fin.cast color_dimension.symm r.1) := the_literal_zero_slot_has_its_twelve_square_integrable_axis_coordinates.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheLiteralZeroSlotHasItsTwelveSquareIntegrableAxisCoordinates
