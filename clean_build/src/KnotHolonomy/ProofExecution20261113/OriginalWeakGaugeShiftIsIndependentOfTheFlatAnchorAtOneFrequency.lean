import KnotHolonomy.ProofExecution20261113.OriginalSimultaneousSmoothGaugePreservesThePhysicalNormAndRelativeCubic
import KnotHolonomy.ProofExecution20261113.OriginalFlatPhysicalCubicsTransferAcrossAnyBoundedChangeOfAnchor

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
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood


open GaugeGeometry
open OriginalVanishingConeRowsAreLiteralFlatnessAndZeroOneForms
open OriginalNormalizedThreeRowCubicHasTheExactMixedTransgression
open OriginalLocalAxisBoundsGiveGlobalBoundsOnTheVerySamePhysicalRows
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
set_option maxHeartbeats 17100000
set_option maxRecDepth 12300
open OriginalSimultaneousSmoothGaugePreservesThePhysicalNormAndRelativeCubic
open OriginalFlatPhysicalCubicsTransferAcrossAnyBoundedChangeOfAnchor
open HolonomyPerturbation ReferenceConnection
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeShiftIsIndependentOfTheFlatAnchorAtOneFrequency

theorem the_actual_finite_gauge_shift_can_be_computed_on_a_different_flat_anchor_with_the_same_meridian_frequency :
  ∀ (K : Representative) (ν : ℕ), 0 < (ν : ℝ) →
    let μ := patchedConeMeasure K (ν : ℝ)
    let a := fun (A B : SmoothConnection K) p => formRows ν A p - formRows ν B p
    let L := fun (A B : SmoothConnection K) =>
      MemLp (a A B) 2 μ ∧ MemLp (quadraticRows ν A B) 2 μ
    let M := fun (A B : SmoothConnection K) =>
      MemLp (a A B) 2 μ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖a A B p‖ ≤ C
    let D := fun (A B : SmoothConnection K) =>
      -(1/3 : ℝ) * ∫ p, inner ℝ (a A B p) (quadraticRows ν A B p) ∂μ
    let flat := fun (A : SmoothConnection K) => ∀ p, spatialRows ν A p = 0
    (∀ (A B : SmoothConnection K) (g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge K),
      flat A → flat B → M A B → L (act g A) A →
      L (act g B) B ∧ D (act g A) A = D (act g B) B) ∧
    ∀ (A B : SmoothConnection K) (freq : ℝ) (α β : CircleForm) (r s : ℝ),
      0 < r → r ≤ innerRadius K → 0 < s → s ≤ innerRadius K →
      BetaSmooth α → BetaSmooth β →
      NativeCollarNormalForm K A.val freq α r →
      NativeCollarNormalForm K B.val freq β s → M A B := by
  intro K ν hν μ a L M D flat
  obtain ⟨hsymm, htransfer, hcollar⟩ :=
    the_same_flat_physical_cubic_and_both_square_integrability_conditions_transfer_to_every_bounded_anchor_including_the_equal_frequency_case
      K ν hν
  constructor
  · intro A B g hA hB hM hL
    obtain ⟨hflat, hsim⟩ :=
      the_same_smooth_gauge_preserves_flatness_bounded_differences_and_the_entire_physical_cubic
        K ν hν g
    have hTA : flat (act g A) := (hflat A).mpr hA
    have hTB : flat (act g B) := (hflat B).mpr hB
    have hTM : M (act g A) (act g B) := (hsim A B).2.1 hM
    have hBA : D (act g B) (act g A) = D B A := (hsim B A).2.2.2
    obtain ⟨h₁, e₁⟩ := htransfer A B (act g A) hA hB hTA hM hL
    obtain ⟨h₂, e₂⟩ := htransfer (act g A) (act g B) B hTA hTB hB hTM
      ((hsymm (act g A) B).1 h₁)
    refine ⟨(hsymm B (act g B)).1 h₂, ?_⟩
    have he₁ : D (act g A) A = D (act g A) B + D B A := e₁
    have he₂ : D B (act g A) = D B (act g B) + D (act g B) (act g A) := e₂
    have hx : D (act g A) B = -D B (act g A) := (hsymm (act g A) B).2
    have hy : D B (act g B) = -D (act g B) B := (hsymm B (act g B)).2
    rw [he₁, hx, he₂, hy, hBA]
    ring
  · intro A B freq α β r s hr hri hs _ hα hβ hA hB
    exact hcollar A B freq α β (min r s) (lt_min hr hs) ((min_le_left r s).trans hri) hα hβ
      (fun x hx => hA x (hx.trans_le (min_le_left r s)))
      (fun x hx => hB x (hx.trans_le (min_le_right r s)))

end KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeShiftIsIndependentOfTheFlatAnchorAtOneFrequency
