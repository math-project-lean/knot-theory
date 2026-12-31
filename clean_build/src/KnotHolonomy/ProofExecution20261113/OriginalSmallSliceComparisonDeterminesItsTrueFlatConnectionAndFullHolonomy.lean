import KnotHolonomy.ProofExecution20261113.OriginalVanishingConeRowsAreLiteralFlatnessAndZeroOneForms
import KnotHolonomy.ProofExecution20261113.OriginalSmoothFlatHolonomyClassifiesGaugesWithAnyPrescribedBaseValue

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
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open OriginalVanishingConeRowsAreLiteralFlatnessAndZeroOneForms
open OriginalSmoothFlatHolonomyClassifiesGaugesWithAnyPrescribedBaseValue

namespace KnotHolonomy.ProofExecution20261113.OriginalSmallSliceComparisonDeterminesItsTrueFlatConnectionAndFullHolonomy

theorem the_original_zero_rows_give_the_exact_flat_carrier_zero_gradient_and_unique_prescribed_gauge_test :
  ∀ {K : Representative} {ν : ℕ}, 0 < ν →
    ∀ {P₀ : WeightedFamily K} (V : SmoothGradientOutput ν P₀)
      (π₀ : Perturbation) (A₀ : SmoothConnection K),
      (∀ y, spatialRows ν A₀ y = 0) →
      (∀ y, formRows ν (V.gradient π₀ A₀) y = 0) →
      ∃! D : FlatConnection K, D.val = A₀ ∧
        (∀ y, (V.gradient π₀ D.val).val y = 0) ∧
        ∀ (F : FlatConnection K) (b : Complement K) (u : SU2),
        (∀ γ : FundamentalGroup (Complement K) b,
          holonomy D b γ = u * holonomy F b γ * u⁻¹) ↔
        ∃! g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge K,
          g.val b = u ∧ KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g F.val = A₀ := by
  intro K ν hν P₀ V π₀ A₀ hcurv hgrad
  obtain ⟨_, hform, _, hspatial, _⟩ :=
    the_original_cone_frame_detects_every_matrix_entry_and_both_full_native_curvature_slots K ν hν
  let D : FlatConnection K := ⟨A₀, fun p => (hspatial A₀ p).mp (hcurv p)⟩
  refine ⟨D, ⟨rfl, ?_, ?_⟩, ?_⟩
  · intro y
    exact (hform (V.gradient π₀ A₀) y).mp (hgrad y)
  · intro F b u
    exact the_two_actual_flat_connections_have_a_unique_intertwining_gauge_at_the_prescribed_base_value_exactly_for_holonomy_conjugacy
      K F D b u
  · intro D' hD'
    exact Subtype.ext hD'.1

end KnotHolonomy.ProofExecution20261113.OriginalSmallSliceComparisonDeterminesItsTrueFlatConnectionAndFullHolonomy
