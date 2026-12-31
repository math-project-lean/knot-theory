import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCommutation

noncomputable section
open Set Function MeasureTheory Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherSameSolutionLift
universe u v

/-- The same original high native vector, identified by its literal zero
slot with a given low source vector, lifts that vector through the given iX.
The construction uses the given IXm inverse; iX is not reconstructed. -/
theorem same_original_native_high_zero_slot_lifts_through_the_given_iX
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (m : ℕ) (hm : 1 ≤ m)
      (X Xm : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Xm] [NormedSpace ℝ Xm],
      let XT := fun k : ℕ => ASDLinearization.SourceSpace S.measure k
      ∀ (SX₁ : Submodule ℝ (XT 1)) (SXm : Submodule ℝ (XT m))
        (IX : X ≃L[ℝ] SX₁) (IXm : Xm ≃L[ℝ] SXm),
        (SX₁ : Set (XT 1)) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
          S.metricData.metric S.measure S.reference S.nativeAdjoint 1 →
        (SXm : Set (XT m)) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
          S.metricData.metric S.measure S.reference S.nativeAdjoint m →
        ∀ (iX : Xm →L[ℝ] X),
          (∀ v : Xm, (IX (iX v) : XT 1) =
            actualOriginalJetRestriction S 1 1 m hm (IXm v : XT m)) →
          ∀ (x : X)
            (z : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference.val.val S.nativeAdjoint 1 m),
            (z : XT m) (0 : Fin (m+1)) = (IX x : XT 1) (0 : Fin (1+1)) →
            ∃ xm : Xm, (IXm xm : XT m) = (z : XT m) ∧ iX xm = x := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro m hm X Xm _ _ _ _ XT SX₁ SXm IX IXm hSX₁ hSXm iX hIX x z hZero
  let low := actualOriginalJetRestriction S 1 1 m hm
  have hzLow : low (z : XT m) ∈
      ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 1 :=
    actual_original_jet_restriction_maps_sobolev_set S 1 1 m hm z.val z.property
  have hxNative : (IX x : XT 1) ∈
      ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 1 := by
    change (IX x : XT 1) ∈ ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint 1
    rw [← hSX₁]
    exact (IX x).property
  let zl : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 1 1 := ⟨low z.val,hzLow⟩
  let xl : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 1 1 := ⟨IX x,hxNative⟩
  have hz0 : ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 1 zl =
      ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 1 xl := hZero
  have hLow : low (z : XT m) = (IX x : XT 1) :=
    congrArg Subtype.val (AdjointZeroJetFaithfulness.zeroJet_injective S.bundle S.adjoint
      S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 1
      hGeom.volume hz0)
  have hzHigh : (z : XT m) ∈ SXm := by
    change (z : XT m) ∈ (SXm : Set (XT m))
    rw [hSXm]
    exact z.property
  let zm : SXm := ⟨z.val,hzHigh⟩
  let xm : Xm := IXm.symm zm
  have hSame : (IXm xm : XT m) = (z : XT m) := by
    exact congrArg Subtype.val (IXm.apply_symm_apply zm)
  refine ⟨xm,hSame,?_⟩
  apply IX.injective
  apply Subtype.ext
  calc
    (IX (iX xm) : XT 1) = low (IXm xm : XT m) := hIX xm
    _ = low (z : XT m) := congrArg low hSame
    _ = (IX x : XT 1) := hLow

/-- Once the same iX lift is known, the already retained exact commutation
and injectivity of the same iY give the higher equation for the same Qm. -/
theorem same_given_iX_lift_solves_the_given_commuting_Qm
    {X Xm Y Ym : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Xm] [NormedSpace ℝ Xm]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Ym] [NormedSpace ℝ Ym]
    (Q : X →L[ℝ] Y) (Qm : Xm →L[ℝ] Ym)
    (iX : Xm →L[ℝ] X) (iY : Ym →L[ℝ] Y)
    (hiY : Function.Injective iY) (hComm : iY.comp Qm = Q.comp iX)
    (x : X) (y : Ym) (hEquation : Q x = iY y)
    (xm : Xm) (hLift : iX xm = x) : Qm xm = y := by
  apply hiY
  calc
    iY (Qm xm) = Q (iX xm) := congrArg (fun L : Xm →L[ℝ] Y => L xm) hComm
    _ = Q x := congrArg Q hLift
    _ = iY y := hEquation

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherSameSolutionLift
