import KnotHolonomy.ProofExecution20261113.OriginalSourceNormalizationsPreserveBothPhysicalHolonomiesAndLongitudes
import KnotHolonomy.ProofExecution20261113.OriginalNormalizedSourceFamiliesAgreeAtBirthAndUseExactlyTheNativeParameter
import KnotHolonomy.ProofExecution20261113.OriginalVanishingConeRowsAreLiteralFlatnessAndZeroOneForms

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
open OriginalSourceNormalizationsPreserveBothPhysicalHolonomiesAndLongitudes
open OriginalNormalizedSourceFamiliesAgreeAtBirthAndUseExactlyTheNativeParameter
open OriginalVanishingConeRowsAreLiteralFlatnessAndZeroOneForms

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoPhysicalFamiliesAreSimultaneouslyFlatAnchoredAndHaveOneCollar

theorem the_actual_two_collar_families_lift_the_entire_closed_interval_with_the_same_physical_rows_and_exact_birth_value :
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
    ∃ (ψ : ℝ → ParameterInterval m) (R F : ℝ → SmoothConnection K) (r : ℝ),
      0 < r ∧ r ≤ innerRadius K ∧ R 0 = F 0 ∧
      (∀ u ∈ J,
        (ψ u).val = Ω u ∧ (targetFullResidueParameter m hm (oldResidue m (ψ u))).val = u ∧
        (R u).val = (referenceB m hm (Ω u)).form ∧
        (F u).val = (fullNativeB m hm (targetFullResidueParameter m hm (oldResidue m (ψ u)))).form ∧
        (∀ p, spatialRows ν (R u) p = 0) ∧ (∀ p, spatialRows ν (F u) p = 0) ∧
        BetaSmooth (βR (ψ u)) ∧ BetaSmooth (βF (ψ u)) ∧
        NativeCollarNormalForm K (R u).val (Ω u) (βR (ψ u)) r ∧
        NativeCollarNormalForm K (F u).val (Ω u) (βF (ψ u)) r) ∧
      (∀ x : ParameterInterval m,
        let u := birthTargetParameter m hm x.val
        u ∈ J ∧ ψ u = x ∧ (R u).val = (referenceB m hm x.val).form ∧
        (F u).val = (residueB m hm (oldResidue m x)).form) := by
  classical
  intro m hm U Ω K βR βF J ν hν
  obtain ⟨hparam, hinv⟩ :=
    the_original_normalized_forms_use_the_actual_native_parameter_and_the_full_and_reference_values_are_equal_at_birth
      m hm
  have h0 : (0 : ℝ) ∈ J := ⟨le_rfl, (birthTargetTerminalParameter_mem m hm).1.le⟩
  let ψ : ℝ → ParameterInterval m := fun u =>
    if hu : u ∈ J then (hinv u hu).choose else (hinv 0 h0).choose
  have hψ (u : ℝ) (hu : u ∈ J) :
      (ψ u).val = Ω u ∧ (targetFullResidueParameter m hm (oldResidue m (ψ u))).val = u := by
    unfold ψ
    rw [dite_eq_left hu]
    exact ⟨(hinv u hu).choose_spec.1, (hinv u hu).choose_spec.2.1⟩
  let r := min (r0 m hm) (innerRadius K)
  have hfamily (x : ParameterInterval m) : ∃ R F : FlatConnection K,
      R.val.val = (referenceB m hm x.val).form ∧
      F.val.val = (residueB m hm (oldResidue m x)).form ∧
      BetaSmooth (βR x) ∧ BetaSmooth (βF x) ∧
      NativeCollarNormalForm K R.val.val x.val (βR x) r ∧
      NativeCollarNormalForm K F.val.val x.val (βF x) r := by
    obtain ⟨R, F, hR, hF, _holR, _holF, hβR, hβF, _hr, hcolR, hcolF, _⟩ :=
      the_two_actual_based_collar_gauges_supply_flat_source_normal_forms_with_the_original_holonomies_and_longitudes
        m hm (oldResidue m x)
    exact ⟨R, F, hR, hF, hβR, hβF,
      fun y hy => hcolR y (hy.trans_le (min_le_left _ _)),
      fun y hy => hcolF y (hy.trans_le (min_le_left _ _))⟩
  choose R F hRF using hfamily
  have hflat (D : FlatConnection K) (p : Complement K) : spatialRows ν D.val p = 0 := by
    have hν' : 0 < ν := Nat.cast_pos.mp hν
    have hs :=
      the_original_cone_frame_detects_every_matrix_entry_and_both_full_native_curvature_slots K ν hν'
    exact (hs.2.2.2.1 D.val p).mpr (D.property p)
  have hr : 0 < r := lt_min (SourceOriginalCollarGaugeNormalization.radius_spec m hm).1
    (innerRadius_pos K)
  refine ⟨ψ, fun u => (R (ψ u)).val, fun u => (F (ψ u)).val, r, hr,
    min_le_right _ _, ?_, ?_, ?_⟩
  · have hbirth : (ψ 0).val = birthTargetLowerResidue m :=
      (hψ 0 h0).1.trans (birthTargetLowerResidue_eq_phase m hm).symm
    have he := (hparam (ψ 0)).2.2.2 hbirth
    apply Subtype.ext
    rw [(hRF (ψ 0)).1, (hRF (ψ 0)).2.1, he]
  · intro u hu
    obtain ⟨hω, ht⟩ := hψ u hu
    obtain ⟨hR, hF, hβR, hβF, hcolR, hcolF⟩ := hRF (ψ u)
    refine ⟨hω, ht, ?_, ?_, hflat (R (ψ u)), hflat (F (ψ u)), hβR, hβF, ?_, ?_⟩
    · rw [← hω]
      exact hR
    · rw [hF, (hparam (ψ u)).2.2.1]
    · rw [← hω]
      exact hcolR
    · rw [← hω]
      exact hcolF
  · intro x u
    have hu : u ∈ J := (hparam x).1
    have hx : ψ u = x := Subtype.ext ((hψ u hu).1.trans (hparam x).2.1)
    refine ⟨hu, hx, ?_, ?_⟩
    · exact (congrArg (fun y => (R y).val.val) hx).trans (hRF x).1
    · exact (congrArg (fun y => (F y).val.val) hx).trans (hRF x).2.1

end KnotHolonomy.ProofExecution20261113.OriginalTwoPhysicalFamiliesAreSimultaneouslyFlatAnchoredAndHaveOneCollar
