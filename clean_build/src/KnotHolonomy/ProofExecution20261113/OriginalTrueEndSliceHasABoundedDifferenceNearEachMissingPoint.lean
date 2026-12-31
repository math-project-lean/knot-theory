import KnotHolonomy.ProofExecution20261113.OriginalActualConnectionCoreIsLocallyBoundedUpToTheWholeAxis
import KnotHolonomy.ProofExecution20261113.OriginalSignedEndFrameReadsThePhysicalHeightExactly
import KnotHolonomy.ProofExecution20261113.OriginalEndMatrixPreservesBothTheBracketAndTheRealThreeRowPairing
import KnotHolonomy.ProofExecution20261113.OriginalEndRestrictionAndCartanHaveTheSameActualSpatialMatrices

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalFullPerturbedBodyHasItsActualEnergyControl
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
open scoped Matrix Matrix.Norms.Elementwise
attribute [local instance] LieRing.ofAssociativeRing
set_option maxHeartbeats 9500000
open OriginalActualConnectionCoreIsLocallyBoundedUpToTheWholeAxis
open OriginalSignedEndFrameReadsThePhysicalHeightExactly
open OriginalEndMatrixPreservesBothTheBracketAndTheRealThreeRowPairing
open OriginalEndRestrictionAndCartanHaveTheSameActualSpatialMatrices
open private sliceParameter slice_off_axis endSlice endMatrix from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
open private openEndImmersion from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents
set_option maxHeartbeats 14500000
set_option synthInstance.maxHeartbeats 800000

namespace KnotHolonomy.ProofExecution20261113.OriginalTrueEndSliceHasABoundedDifferenceNearEachMissingPoint

universe u

private theorem trace_difference (X Y : Fin 3 → Matrix2) :
    traceRows X - traceRows Y = traceRows (fun i => X i - Y i) := by
  ext i : 1
  change (Real.sqrt 2)⁻¹ • X i.1 i.2.1 i.2.2 - (Real.sqrt 2)⁻¹ • Y i.1 i.2.1 i.2.2 =
    (Real.sqrt 2)⁻¹ • (X i.1 - Y i.1) i.2.1 i.2.2
  rw [Matrix.sub_apply, smul_sub]

theorem each_actual_boundary_knot_point_has_an_open_sphere_neighborhood_controlling_the_original_core_restriction :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    S.GeometryConditions →
    ∀ (a : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection E)
      (H : ASDClosedGraph.TwoForm E), sameNativeSmoothPrototype S a A H →
    ∀ (R : EndRestrictionOutput S (coreConnection S a))
      (side : Bool) (r : Completion.PositiveTime) (hr : 1 < r.val),
      let k := ASDGeometry.endKnot (K := K) side
      let Z := R.connection side r hr
      let b := S.boundary side
      let α := fun p => formRows ν Z p - formRows ν b p
      ∀ z : UnitS3, z ∈ Set.range k →
        ∃ (O : Set UnitS3) (C : ℝ), IsOpen O ∧ z ∈ O ∧ 0 ≤ C ∧
          ∀ p : EndBase K side, p.val ∈ O → ‖α p‖ ≤ C := by
  intro K disk ν omega S G E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro hS a A H hA R side r hr k Z b α z hz
  let ι := fun y : UnitS3 => ASDGeometry.openEndMap (d := disk) side (y,r)
  have hι : Continuous ι :=
    (openEndImmersion G side).contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  have haxis : ι z ∈ range (Completion.surfaceMap disk) := by
    by_contra hoff
    exact (ASDGeometry.endBoundaryPoint G side (z,r) hoff).property hz
  obtain ⟨s,hs⟩ := haxis
  obtain ⟨O,M,hO,hsO,hM,hbound⟩ :=
    the_same_smooth_cover_lifts_bound_all_actual_unit_tangent_slots_in_an_ambient_axis_neighborhood
      S hS a s
  have h2M : 0 ≤ 2 * M := mul_nonneg (by norm_num) hM
  refine ⟨ι ⁻¹' O,2 * M,hO.preimage hι,?_,h2M,?_⟩
  · change ι z ∈ O
    rwa [← hs]
  intro y hy
  let p := sliceParameter side r y
  let hp := slice_off_axis G side r y
  let q := endSlice G side r y
  let cone := patchedConeFrame k (ν : ℝ) 1 y
  let v := fun i : Fin 3 => ASDGeometry.endVector G side p hp
    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K side → UnitS3) y (cone i),0)
  let u := fun i : Fin 3 => a.val.val q ![v i]
  obtain ⟨_,e,he,hgram,_⟩ :=
    the_actual_height_derivative_has_the_original_incoming_and_outgoing_time_signs S hS side p hr hp
  have hu (i : Fin 3) : ‖u i‖ ≤ M := by
    apply hbound q hy (v i)
    have hv : e (EuclideanSpace.single i.succ (1 : ℝ)) = v i := he i.succ
    rw [← hv]
    exact ((hgram i.succ i.succ).trans (ite_eq_left rfl)).le
  let L := endMatrix E side p hp
  have hread (i : Fin 3) : L (u i) = Z.val y (cone i) - b.val y (cone i) :=
    (the_same_actual_restriction_reads_both_the_affine_difference_and_the_true_spatial_cartan_rows
      S hS a A H hA R side r hr y).1 i
  have hrows : α y = traceRows (fun i => L (u i)) := by
    change traceRows (fun i => Z.val y (cone i)) - traceRows (fun i => b.val y (cone i)) = _
    rw [trace_difference]
    exact congrArg traceRows (funext (fun i => (hread i).symm))
  have hpair : inner ℝ (α y) (α y) = ∑ i, inner ℝ (u i) (u i) := by
    rw [hrows]
    exact (the_original_unitary_end_matrix_reads_commutators_and_the_actual_real_triple_pairing
      S side p hp).2 u u
  simp only [real_inner_self_eq_norm_sq] at hpair
  apply (sq_le_sq₀ (norm_nonneg _) h2M).mp
  calc
    _ = ∑ i, ‖u i‖ ^ 2 := hpair
    _ ≤ ∑ _i : Fin 3, M ^ 2 :=
      Finset.sum_le_sum (fun i _ => (sq_le_sq₀ (norm_nonneg _) hM).mpr (hu i))
    _ = 3 * M ^ 2 := by simp
    _ ≤ (2 * M) ^ 2 := by nlinarith [sq_nonneg M]

end KnotHolonomy.ProofExecution20261113.OriginalTrueEndSliceHasABoundedDifferenceNearEachMissingPoint
