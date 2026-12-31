import KnotHolonomy.ProofExecution20261113.OriginalFourActualFlatConnectionsGiveTheExactTwoTimeRectangle
import KnotHolonomy.ProofExecution20261113.OriginalSameFamilyFlatCubicsHaveZeroDerivativeInBothOrders
import KnotHolonomy.ProofExecution20261113.OriginalTwoTimeCubicIdentitySufficesForTheActualIntegralActionOnAllResidues

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open scoped _root_.Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 8192
open KnotHolonomy.Family
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Family.DoubleTwistPresentationComparison
open KnotHolonomy.ProofExecution20261021
open KnotHolonomy.ProofExecution20261021.SourceCanonicalHolonomyReadback
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison

open KnotHolonomy.FullContracts20261013
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16600000


open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open SourceOriginalCollarGaugeNormalization
set_option maxHeartbeats 22300000
set_option maxRecDepth 14900
open KnotHolonomy.Dots.Interface
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SmoothTorusDescent
open MeasureTheory
open KnotHolonomy.ProofExecution20261021.SourceNativeNormalAngle
set_option maxHeartbeats 23500000

open KnotHolonomy.ProofExecution20261021.SourceNFScalarReadbackV2
open Filter
set_option maxHeartbeats 26500000
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalFourActualFlatConnectionsGiveTheExactTwoTimeRectangle
open OriginalSameFamilyFlatCubicsHaveZeroDerivativeInBothOrders
open OriginalTwoTimeCubicIdentitySufficesForTheActualIntegralActionOnAllResidues

namespace KnotHolonomy.ProofExecution20261113.OriginalAnchoredPhysicalFamiliesWithTheActualPeriodsHaveTheIntegralAction

theorem the_actual_common_collar_families_and_their_two_row_bounds_realize_the_integral_action_at_all_original_parameters :
  ∀ (m : ℕ) (hm : 2 ≤ m),
    let U := birthTargetTerminalParameter m hm
    let Ω : ℝ → ℝ := fun u => birthPhaseAngle m u / (2 * Real.pi)
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    let βR := fun x : ParameterInterval m =>
      sourceBeta m hm x.val (targetReferenceBeta m hm x.val)
    let βF := fun x : ParameterInterval m =>
      sourceBeta m hm x.val (targetFullNativeBeta m hm (targetFullResidueParameter m hm (oldResidue m x)))
    let J := Icc (0 : ℝ) U
    ∀ (ν : ℕ), 0 < (ν : ℝ) →
    let μ := patchedConeMeasure K (ν : ℝ)
    let D := fun (X Y : SmoothConnection K) p =>
      -(1/3 : ℝ) * inner ℝ (formRows ν X p - formRows ν Y p) (quadraticRows ν X Y p)
    let Icharge := fun (X Y : SmoothConnection K) => ∫ p, D X Y p ∂μ
    let ctrl := fun (A : ℝ → SmoothConnection K) =>
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ J, ∀ t ∈ J, ∀ p,
        (quadraticRows ν (A t) (A s) p = 0 ∧ quadraticRows ν (A s) (A t) p = 0) ∨
        ‖formRows ν (A t) p - formRows ν (A s) p‖ ≤ C * |t - s|
    ∀ (ψ : ℝ → ParameterInterval m) (R F : ℝ → SmoothConnection K) (r : ℝ),
      0 < r → r ≤ innerRadius K → R 0 = F 0 → ctrl R → ctrl F →
      (∀ u ∈ J, (ψ u).val = Ω u ∧
        (∀ p, spatialRows ν (R u) p = 0) ∧ (∀ p, spatialRows ν (F u) p = 0) ∧
        BetaSmooth (βR (ψ u)) ∧ BetaSmooth (βF (ψ u)) ∧
        NativeCollarNormalForm K (R u).val (Ω u) (βR (ψ u)) r ∧
        NativeCollarNormalForm K (F u).val (Ω u) (βF (ψ u)) r) →
      ∀ x : ParameterInterval m, let t := birthTargetParameter m hm x.val
      Icharge (F t) (R t) =
        2 * Real.pi ^ 2 * (KnotHolonomy.concretePhaseModel m hm).action x.val := by
  intro m hm U Ω K βR βF J ν hν μ D Icharge ctrl ψ R F r hr hinner hzero hR hF hdata
  let S := fun t => Icharge (F t) (R t)
  have hS : S 0 = 0 := by
    simp only [S, Icharge, D, hzero, sub_self, inner_zero_left, mul_zero, integral_zero]
  have hrt : r ≤ tubeRadius K :=
    hinner.trans ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le
  have hrect :=
    the_actual_two_time_cubic_rectangle_has_both_same_family_terms_and_the_sum_of_the_two_signed_period_differences
      K ν hν J R F Ω (fun u => βR (ψ u)) (fun u => βF (ψ u)) r hr hinner
        (fun u hu => (hdata u hu).2)
  refine the_actual_longitude_rectangle_and_same_family_zero_derivatives_determine_the_whole_original_action
    m hm S hS ?_
  intro s hs
  have hderiv (A : ℝ → SmoothConnection K) (β : ℝ → CircleForm) (hctrl : ctrl A)
      (hcollar : ∀ t ∈ J, NativeCollarNormalForm K (A t).val (Ω t) (β t) r) :
      HasDerivWithinAt (fun t => Icharge (A t) (A s)) 0 J s ∧
      HasDerivWithinAt (fun t => Icharge (A s) (A t)) 0 J s := by
    obtain ⟨C,hC,hbound⟩ := hctrl
    refine the_actual_two_orders_of_the_cubic_have_zero_derivative_from_commuting_or_uniformly_small_differences
      K ν hν J A s hs (fun t ht => ⟨Ω t,β t,r,hr,hrt,hcollar t ht⟩) ⟨C,hC,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hbound s hs t ht
  have hdF := (hderiv F (fun u => βF (ψ u)) hF
    (fun t ht => (hdata t ht).2.2.2.2.2.2)).1
  have hdR := (hderiv R (fun u => βR (ψ u)) hR
    (fun t ht => (hdata t ht).2.2.2.2.2.1)).2
  refine ⟨fun t => Icharge (F t) (F s) + Icharge (R s) (R t), ?_, ?_⟩
  · have h := hdF.add hdR
    rw [add_zero] at h
    exact h
  · intro t ht x y hx hy
    have ex : x = ψ s := Subtype.ext (hx.trans (hdata s hs).1.symm)
    have ey : y = ψ t := Subtype.ext (hy.trans (hdata t ht).1.symm)
    rw [ex, ey]
    exact hrect s hs t ht

end KnotHolonomy.ProofExecution20261113.OriginalAnchoredPhysicalFamiliesWithTheActualPeriodsHaveTheIntegralAction
