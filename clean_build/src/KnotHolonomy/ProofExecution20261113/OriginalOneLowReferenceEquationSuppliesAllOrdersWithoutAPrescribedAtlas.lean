import KnotHolonomy.ProofExecution20261113.OriginalAllHigherOrdersUseTheSameLowUnknownAndReferenceEquation
import Pro002V004.OriginalActualBodyLowAssembly

noncomputable section

open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002OrdinaryAxisRetainedGeometry
open OriginalASDRegularSourcePRO002HigherFullAxisAffineOrderedRead
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDMeasuredPRO002ActualBodyHigherFamily
open Pro002V004.OriginalEndHigherNativeGain
open scoped Topology ContDiff Manifold ENNReal BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 65536
set_option maxHeartbeats 150000000
set_option synthInstance.maxHeartbeats 3000000

open OriginalAllHigherOrdersUseTheSameLowUnknownAndReferenceEquation
open OriginalASDMeasuredPRO002ActualOrdinaryRetainedBallCells
open OriginalASDMeasuredPRO002ActualRetainedRefinedBodyGeometryWithEndProfile

namespace KnotHolonomy.ProofExecution20261113.OriginalOneLowReferenceEquationSuppliesAllOrdersWithoutAPrescribedAtlas

universe u

theorem one_low_reference_equation_supplies_all_orders_without_a_prescribed_atlas :
    ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk nu omega) (_hFrame : ActualSourceFrameReads S)
      (_hNu : 0 < nu) (_hGeom : S.GeometryConditions),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
      (∀ e,IsOpen (endRegion e)) →
      (∀ e p,p ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
      (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    let X := fun l : ℕ => ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 l
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (_hSX : (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (_hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (Pref : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
    ∀ (k₀ : ℕ) (hk₀ : 1 ≤ k₀) (z₀ : X k₀),
    ∃ x : SX, x.val = actualOriginalJetRestriction S 1 1 k₀ hk₀ z₀.val ∧
      ((∀ k : ℕ, k₀ ≤ k → ∀ (hk : 1 ≤ k) (old : X k),
        x.val = actualOriginalJetRestriction S 1 1 k hk old.val →
        old.val 0 = z₀.val 0 →
        ∃ (f0 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 0 k)
          (f2 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 2 k),
          (Pref x).val = WithLp.toLp 2
            (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) f0.val,
             actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) f2.val)) →
      ∀ l : ℕ, k₀ ≤ l → ∀ hl : 1 ≤ l, ∃ z : X l,
        z.val 0 = z₀.val 0 ∧ x.val = actualOriginalJetRestriction S 1 1 l hl z.val) := by
  classical
  intro K disk nu omega S hFrame hNu hGeom G P
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  intro isR hRegular endRegion r hOpen hRegion hR X SX TY hSX hTY Pref hPref k₀ hk₀ z₀
  let x : SX := ⟨actualOriginalJetRestriction S 1 1 k₀ hk₀ z₀.val, by
    change actualOriginalJetRestriction S 1 1 k₀ hk₀ z₀.val ∈
      (SX : Set (ASDLinearization.SourceSpace S.measure 1))
    rw [hSX]
    exact actual_original_jet_restriction_maps_sobolev_set S 1 1 k₀ hk₀ z₀.val z₀.property⟩
  refine ⟨x, rfl, ?_⟩
  intro hTargets
  obtain ⟨axis, hAxis, _, hSmall, hSetup⟩ :=
    all_higher_orders_use_the_same_low_unknown_and_reference_equation.{u} (1/32) (by norm_num)
  obtain ⟨ordinary, hOrdinary, _, hGain⟩ :=
    hSetup S hFrame hNu hGeom isR hRegular endRegion r hOpen hRegion hR
  let delta := min axis ordinary
  have hDelta : 0 < delta := lt_min hAxis hOrdinary
  have hAxisBound : delta ≤ axis := min_le_left _ _
  have hOrdinaryBound : delta ≤ ordinary := min_le_right _ _
  have h16 : delta < 1/16 := lt_of_le_of_lt hAxisBound hSmall
  have hCellsExist := fun anchor : P =>
    same_original_ordinary_point_supplies_its_retained_inverse_small_ball
      S hGeom anchor delta hDelta
  choose L _hCenter _hGramZero radius hRadius hCellOpen hCellZero hCellCompact
    hCellChart hCellBox _hCellSmooth hCellTarget hCellMetric using hCellsExist
  let Uhat := fun a : P => Metric.ball (0 : Model 4) (radius a)
  obtain ⟨q, _V, chi, _, _, hChi, hSquare, _, hEndSupport, _, _, hKinds, _, hEndProfile⟩ :=
    same_retained_axis_and_given_ordinary_cells_preserve_the_same_original_end_profile
      S hGeom delta hDelta h16 L Uhat
      (fun a => ⟨hCellOpen a, hCellZero a, hCellTarget a⟩) endRegion r hRegion hR
  refine hGain delta hDelta hAxisBound hOrdinaryBound L radius ?_ q chi
    (fun i => (hChi i).1) hKinds hSquare hEndSupport hEndProfile
    SX TY hSX hTY Pref hPref x k₀ hk₀ z₀ rfl ?_
  · intro a
    refine ⟨hRadius a, hCellCompact a, hCellChart a, hCellBox a, ?_⟩
    intro z hz
    have h := hCellMetric a z (Metric.closure_ball_subset_closedBall hz)
    exact ⟨h.1, (fun i j => (h.2.2.1 i j).le), h.2.2.2⟩
  · intro k hkk hk old hLow
    refine hTargets k hkk hk old hLow ?_
    have hOld : x.val 0 = old.val 0 := by
      rw [hLow, actual_original_jet_restriction_value]
      rfl
    have hStart : x.val 0 = z₀.val 0 := by
      change actualOriginalJetRestriction S 1 1 k₀ hk₀ z₀.val 0 = z₀.val 0
      rw [actual_original_jet_restriction_value]
      rfl
    exact hOld.symm.trans hStart

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk nu omega) (_hFrame : ActualSourceFrameReads S)
      (_hNu : 0 < nu) (_hGeom : S.GeometryConditions),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
      (∀ e,IsOpen (endRegion e)) →
      (∀ e p,p ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
      (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    let X := fun l : ℕ => ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 l
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (_hSX : (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (_hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (Pref : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
    ∀ (k₀ : ℕ) (hk₀ : 1 ≤ k₀) (z₀ : X k₀),
    ∃ x : SX, x.val = actualOriginalJetRestriction S 1 1 k₀ hk₀ z₀.val ∧
      ((∀ k : ℕ, k₀ ≤ k → ∀ (hk : 1 ≤ k) (old : X k),
        x.val = actualOriginalJetRestriction S 1 1 k hk old.val →
        old.val 0 = z₀.val 0 →
        ∃ (f0 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 0 k)
          (f2 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 2 k),
          (Pref x).val = WithLp.toLp 2
            (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) f0.val,
             actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) f2.val)) →
      ∀ l : ℕ, k₀ ≤ l → ∀ hl : 1 ≤ l, ∃ z : X l,
        z.val 0 = z₀.val 0 ∧ x.val = actualOriginalJetRestriction S 1 1 l hl z.val) := one_low_reference_equation_supplies_all_orders_without_a_prescribed_atlas.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneLowReferenceEquationSuppliesAllOrdersWithoutAPrescribedAtlas
