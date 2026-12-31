import KnotHolonomy.ProofExecution20261113.OriginalFiniteConeEnergySelectsSmallMeridianAverages
import KnotHolonomy.ProofExecution20261113.OriginalNormalizedThreeRowCubicHasTheExactMixedTransgression
import KnotHolonomy.ProofExecution20261113.OriginalDifferenceOfActualConnectionsReadsTheNativeLinearizedCurvature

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
open KnotHolonomy.Family.KnotComplement
open SingularAnalysis SU2HilbertTrace SU2OneForm GaugeGeometry FixedConeBridge
open KnotHolonomy.Handoff20261011.BirthOriginalCompactPhysicalCore
open KnotHolonomy.Handoff20261011.BirthOriginalPhysicalClosedness
attribute [local instance] nativeSU2Module
set_option maxHeartbeats 11500000
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Unknotting.DiagramEquivalence
open OriginalFiniteConeEnergySelectsSmallMeridianAverages
open OriginalNormalizedThreeRowCubicHasTheExactMixedTransgression
open OriginalDifferenceOfActualConnectionsReadsTheNativeLinearizedCurvature
open private suForm su_read from
  KnotHolonomy.ProofExecution20261113.OriginalDifferenceOfActualConnectionsReadsTheNativeLinearizedCurvature
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 12500000

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalL2DifferencesHaveTheSameSmallNativeMeridians

theorem the_actual_l2_matrix_difference_has_the_full_native_field_and_arbitrarily_small_scaled_averages :
  ∀ (K : Representative) (ν : ℕ) (A D : SmoothConnection K), 0 < (ν : ℝ) →
    MemLp (fun p => formRows ν A p - formRows ν D p) 2 (patchedConeMeasure K (ν : ℝ)) →
    ∃ B : ComplementOriginalSmoothOneForms K,
    (∀ (p : Complement K) (v : TangentSpace (𝓡 3) p),
      (B p v : Matrix2) = A.val p v - D.val p v) ∧
    NativeMemL2 K (ν : ℝ) 1 (smoothNativeField K (originalPhysicalExtended K B)) ∧
    ∀ R : ℝ, 0 < R → R ≤ collarBaseRadius K →
    ∃ s : Circle, ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℝ) (hr : 0 < r) (hle : r ≤ collarBaseRadius K), r < R ∧
        r ^ 2 * (∫ z : TubeAngle, ‖fieldCoordinates K (ν : ℝ) 1
         (smoothNativeField K (originalPhysicalExtended K B))
         (radialMeridianCircleMap K r hr (hle.trans_lt (collarBaseRadius_lt_tube K)) s
           (AddCircle.homeomorphCircle' z))‖ ^ 2 ∂AddCircle.haarAddCircle) < ε := by
  intro K ν A D hν hL
  obtain ⟨a, ha, hrows, _hcurl⟩ :=
    the_native_hilbert_difference_and_its_curl_give_the_exact_two_physical_rows K D ν hν A
  let B : ComplementOriginalSmoothOneForms K := suForm a
  let u := originalPhysicalExtended K B
  let f := fieldCoordinates K (ν : ℝ) 1 (smoothNativeField K u)
  have hu : u.2 = a := su_read a
  have hsquare (p : Complement K) :
      ‖f p‖^2 = ‖formRows ν A p - formRows ν D p‖^2 := by
    let c := fun i : Fin 3 => a p (patchedConeFrame K (ν : ℝ) 1 p i)
    let M := fun i => SU2HilbertTrace.toMatrix (c i)
    have hm (i : Fin 3) : M i ∈ su2 := (SU2HilbertTrace.toActual (c i)).property
    have hz : f p 0 = 0 := (originalPhysicalExtended_apply K B p 0).1
    have hsucc (i : Fin 3) : f p i.succ = c i := by
      change f p i.succ = a p (patchedConeFrame K (ν : ℝ) 1 p i)
      rw [← hu]
      fin_cases i <;> rfl
    have hM : traceRows M = formRows ν A p - formRows ν D p := hrows p
    have ht :=
      the_original_three_row_inner_product_and_the_flat_triangle_have_the_exact_trace_coefficients
        M M 0 hm hm
    rw [← hM, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    refine Eq.trans ?_ (ht.1 M).symm
    rw [PiLp.inner_apply, Fin.sum_univ_succ, hz, inner_zero_left, zero_add]
    apply Finset.sum_congr rfl
    intro i _
    rw [hsucc]
    exact SU2HilbertTrace.inner_eq_neg_half_trace (c i) (c i)
  have hf : NativeMemL2 K (ν : ℝ) 1 (smoothNativeField K u) := by
    have hc : Continuous f := smoothNativeField_coordinates_continuous K hν.ne' 1 u
    apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    exact ((memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).mp hL).congr
      (Eventually.of_forall fun p => (hsquare p).symm)
  exact ⟨B, ha, hf,
    finite_cone_energy_selects_a_fixed_longitude_with_arbitrarily_small_scaled_angular_energy
      K (ν : ℝ) 1 B hν hf⟩

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalL2DifferencesHaveTheSameSmallNativeMeridians
