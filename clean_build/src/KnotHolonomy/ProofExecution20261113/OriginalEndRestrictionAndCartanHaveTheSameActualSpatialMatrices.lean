import KnotHolonomy.ProofExecution20261113.OriginalSignedSliceNormReadsTheActualSpatialAndTemporalRows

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
open OriginalSignedSliceNormReadsTheActualSpatialAndTemporalRows
open private sliceParameter slice_off_axis endSlice endMatrix endUnitary endUnitary_apply endMatrix_entry from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions

namespace KnotHolonomy.ProofExecution20261113.OriginalEndRestrictionAndCartanHaveTheSameActualSpatialMatrices

universe u

open private end_boundary_inclusion_has_inverse from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndSelfDualEquationReadsItsActualSignedRows

theorem the_same_actual_restriction_reads_both_the_affine_difference_and_the_true_spatial_cartan_rows :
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
      (side : Bool) (r : Completion.PositiveTime) (hr : 1 < r.val)
      (y : EndBase K side),
      let p := sliceParameter side r y
      let hp := slice_off_axis G side r y
      let q := endSlice G side r y
      let M := endMatrix E side p hp
      let Z := R.connection side r hr
      let u := a.val.val
      let k := ASDGeometry.endKnot (K := K) side
      let cone := patchedConeFrame k (ν : ℝ) 1 y
      let B := S.boundary side
      let v := fun i : Fin 3 => ASDGeometry.endVector G side p hp
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K side → UnitS3) y (cone i),0)
      (∀ i : Fin 3, M (u q ![v i]) = Z.val y (cone i) - B.val y (cone i)) ∧
      (∀ i j : Fin 3, M (H q ![v i,v j]) =
        complementCurvature k Z.val y (cone i) (cone j)) := by
  intro K disk ν omega S G E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro hS a A H hA R side r hr y p hp q M Z u k cone B v
  have hR : EndRestrictionRelation S A.val.val side r Z := by
    rw [hA.1]
    exact R.equation side r hr
  refine ⟨?_, fun i j => originalFullSliceCartan S A H hA.2.1 side r Z hR y (cone i) (cone j)⟩
  obtain ⟨R₀, h₀⟩ :=
    OriginalASDPerturbedCoreHasItsActualEndRestrictions.the_original_perturbed_core_has_its_actual_end_restrictions
      S hS a
  have hZ : R₀.connection side r hr = Z :=
    R.unique side r hr _ (R₀.equation side r hr)
  intro i
  let w : TangentSpace Completion.ambientEndModel p :=
    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K side → UnitS3) y (cone i), 0)
  have hw : ASDGeometry.endSpatialVector G side p hp w = cone i :=
    (end_boundary_inclusion_has_inverse y).inverse_apply_self (cone i)
  let U := endUnitary E side p hp
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  apply Matrix.ext
  intro l m
  have he := congrArg (fun z : SU2Model => z l)
    (h₀ side r hr p rfl hp w rfl (U.symm (b m)))
  change (∑ j : Fin 2,
      ((R₀.connection side r hr).val y (ASDGeometry.endSpatialVector G side p hp w) -
        B.val y (ASDGeometry.endSpatialVector G side p hp w)) l j *
        ASDReference.endCoefficient E side q (U.symm (b m)) j) =
    ASDReference.endCoefficient E side q
      (ASDAdjoint.AdjointFiber.toEnd _ (u q ![v i]) (U.symm (b m))) l at he
  have hc : ASDReference.endCoefficient E side q (U.symm (b m)) = b m :=
    (endUnitary_apply E side p hp _).trans (U.apply_symm_apply _)
  rw [hZ, hw, hc] at he
  change endMatrix E side p hp (u q ![v i]) l m = _
  rw [endMatrix_entry E side p hp]
  exact he.symm.trans (by simp [b, EuclideanSpace.basisFun_apply, PiLp.single_apply, mul_ite])

end KnotHolonomy.ProofExecution20261113.OriginalEndRestrictionAndCartanHaveTheSameActualSpatialMatrices
