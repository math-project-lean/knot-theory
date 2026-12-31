import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisTensorL2Assembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualBodyTargetAlgebra
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualNativeTargetProjection
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAffineTargetRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisCompletedEquivariance
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualTargetFiberInverse


open scoped Matrix Matrix.Norms.Elementwise

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualNativeTensorDeckReads.lean -/
section
noncomputable section
open Set Function Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualNativeTensorDeckReads
universe u

private theorem same_dependent_value_in_two_identical_base_fibers
    {P W A : Type*} (F : P → Type*) (q r : P) (hBase : r = q)
    (read0 : F q → A) (read1 : F r → A) (rho : A → A)
    (hRead : ∀ a : F q, read1 (hBase.symm ▸ a) = rho (read0 a))
    (T : ∀ p : P, W → F p) (w : W) :
    read1 (T r w) = rho (read0 (T q w)) := by
  subst r
  exact hRead (T q w)

/-- Every original physical tensor has its literal deck-covariant raw read
off the axis. No smoothness, native membership, chosen measurable frame,
or extra deck-compatible representative is required for this pointwise fact. -/
theorem same_original_physical_tensor_has_its_literal_raw_cover_deck_read
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk) (p : ℕ)
      (T : ASDAdjoint.CovariantTensor S.bundle p) (j : ℤ)
      (z w : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (hDeck : w.val = ASDAdjoint.deckCoordinates nu j z.val)
      (hBase : ASDAdjoint.coverPoint nu (S.atlas.charts s).chart w =
        ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)
      (v : Fin p → Model 4),
      actualOriginalNativeTensorRawCoverRead S.bundle (S.atlas.charts s) p T w.val
          (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z.val (v i)) =
        (S.atlas.charts s).isotropy j
          (actualOriginalNativeTensorRawCoverRead S.bundle (S.atlas.charts s) p T z.val v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s p T j z w hDeck hBase v
  let C := S.atlas.charts s
  rw [actual_original_native_tensor_raw_cover_read_apply,
    actual_original_native_tensor_raw_cover_read_apply]
  have hArgs : (fun i => ASDAdjoint.coverTangent nu C.chart w
      (fderiv ℝ (ASDAdjoint.deckCoordinates nu j) z.val (v i))) =
      (fun i => ASDAdjoint.coverTangent nu C.chart z (v i)) := by
    funext i
    exact original_cover_tangent_deck S.bundle C j z w hDeck hBase (v i)
  rw [hArgs]
  exact same_dependent_value_in_two_identical_base_fibers
    (ASDAdjoint.Fiber S.bundle)
    (ASDAdjoint.coverPoint nu C.chart z) (ASDAdjoint.coverPoint nu C.chart w) hBase
    (C.fiberIsometry z) (C.fiberIsometry w) (C.isotropy j)
    (C.deck_fibers j z w hDeck hBase) (fun q args => T q args)
    (fun i => ASDAdjoint.coverTangent nu C.chart z (v i))

/-- Returning a full cover tensor and reading it back at the same point
recovers that very tensor, with all covariant slots unchanged. -/
theorem same_pointwise_full_tensor_return_has_its_actual_cover_inverse
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk) (p : ℕ)
      (T : ASDAdjoint.CovariantTensor S.bundle p)
      (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (theta : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel),
      T (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z) =
        actualOriginalCoverTensorReturnAt S hGeom s z p theta →
      actualOriginalNativeTensorRawCoverRead S.bundle (S.atlas.charts s) p T z.val = theta := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s p T z theta hT
  let C := S.atlas.charts s
  let e := actualOriginalCoverNativeFrameEquiv S hGeom s z
  apply ContinuousMultilinearMap.ext
  intro v
  rw [actual_original_native_tensor_raw_cover_read_apply,hT]
  change C.fiberIsometry z ((C.fiberIsometry z).symm
    (theta (fun i => e.symm (e (v i))))) = theta v
  simp only [e.symm_apply_apply,LinearIsometryEquiv.apply_symm_apply]

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualNativeTensorDeckReads

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualNativeTensorDeckReads.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualNativeDeckProjection.lean -/
section
noncomputable section
open Set Function Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDMeasuredPRO002ActualNativeTensorDeckReads
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualNativeDeckProjection
universe u

/-- The literal source and fiber deck action returns the identical original
native zero value. A physical tensor supported at the one base point is used
only to compare the two pointwise inverse trivializations; no smoothness or
Sobolev admission of that auxiliary tensor is asserted. -/
theorem same_literal_tensor_deck_action_returns_the_identical_native_zero_value
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk) (p : ℕ) (j : ℤ)
      (z w : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (hDeck : w.val = ASDAdjoint.deckCoordinates nu j z.val)
      (hBase : ASDAdjoint.coverPoint nu (S.atlas.charts s).chart w =
        ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)
      (D : Model 4 ≃ₗᵢ[ℝ] Model 4)
      (hD : ∀ x : Model 4, D x = ASDAdjoint.deckCoordinates nu j x)
      (theta : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel),
      let C := S.atlas.charts s
      let transformed := (C.isotropy j).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
        (theta.compContinuousLinearMap (fun _ => D.symm.toContinuousLinearEquiv.toContinuousLinearMap))
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (ASDAdjoint.coverPoint nu C.chart w) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s w p transformed) =
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (ASDAdjoint.coverPoint nu C.chart z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z p theta) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s p j z w hDeck hBase D hD theta C transformed
  let q := ASDAdjoint.coverPoint nu C.chart z
  let T : ASDAdjoint.CovariantTensor S.bundle p := Function.update
    (fun _ => 0) q (actualOriginalCoverTensorReturnAt S hGeom s z p theta)
  have hT : T q = actualOriginalCoverTensorReturnAt S hGeom s z p theta := by
    simp only [T,Function.update_self]
  have hAtZ := same_pointwise_full_tensor_return_has_its_actual_cover_inverse
    S hGeom s p T z theta hT
  have hDeckFun : ASDAdjoint.deckCoordinates nu j =
      (D.toContinuousLinearEquiv.toContinuousLinearMap : Model 4 → Model 4) :=
    funext fun x => (hD x).symm
  have hAtW : actualOriginalNativeTensorRawCoverRead S.bundle C p T w.val = transformed := by
    apply ContinuousMultilinearMap.ext
    intro v
    have h := same_original_physical_tensor_has_its_literal_raw_cover_deck_read
      S s p T j z w hDeck hBase (fun i => D.symm (v i))
    rw [hDeckFun,D.toContinuousLinearEquiv.toContinuousLinearMap.fderiv,hAtZ] at h
    change actualOriginalNativeTensorRawCoverRead S.bundle C p T w.val
      (fun i => D (D.symm (v i))) = C.isotropy j (theta (fun i => D.symm (v i))) at h
    change actualOriginalNativeTensorRawCoverRead S.bundle C p T w.val v =
      C.isotropy j (theta (fun i => D.symm (v i)))
    simpa only [D.apply_symm_apply] using h
  have hReturn := same_literal_full_cover_read_returns_the_original_tensor_at_its_point
    S hGeom s p T (actualOriginalNativeTensorRawCoverRead S.bundle C p T)
    (by intro x v; rw [actual_original_native_tensor_raw_cover_read_apply]) w
  rw [hAtW] at hReturn
  rw [hReturn]
  have hSame := congrArg (fun x : ASDGeometry.Complement S.completion =>
    CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
      x ASDDomains.coefficientBasis (T x)) hBase
  exact hSame.trans (congrArg (fun A =>
    CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
      q ASDDomains.coefficientBasis A) hT)

/-- The same native trace and self-dual projection therefore also agree
after the actual tensor deck action. Both sides use the original physical
base point and its original orientation sign. -/
theorem same_literal_deck_action_retains_the_original_native_first_rows
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk) (j : ℤ)
      (z w : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (hDeck : w.val = ASDAdjoint.deckCoordinates nu j z.val)
      (hBase : ASDAdjoint.coverPoint nu (S.atlas.charts s).chart w =
        ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)
      (D : Model 4 ≃ₗᵢ[ℝ] Model 4)
      (hD : ∀ x : Model 4, D x = ASDAdjoint.deckCoordinates nu j x)
      (theta : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) ASDAdjoint.AdjointModel),
      let C := S.atlas.charts s
      let transformed := (C.isotropy j).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
        (theta.compContinuousLinearMap (fun _ => D.symm.toContinuousLinearEquiv.toContinuousLinearMap))
      nativeFirstRows (preferredOrientationSign S.completion (ASDAdjoint.coverPoint nu C.chart w))
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (ASDAdjoint.coverPoint nu C.chart w) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s w 2 transformed)) =
      nativeFirstRows (preferredOrientationSign S.completion (ASDAdjoint.coverPoint nu C.chart z))
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (ASDAdjoint.coverPoint nu C.chart z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 2 theta)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s j z w hDeck hBase D hD theta C transformed
  have hZero := same_literal_tensor_deck_action_returns_the_identical_native_zero_value
    S hGeom s 2 j z w hDeck hBase D hD theta
  change CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
      (ASDAdjoint.coverPoint nu C.chart w) ASDDomains.coefficientBasis
      (actualOriginalCoverTensorReturnAt S hGeom s w 2 transformed) =
    CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
      (ASDAdjoint.coverPoint nu C.chart z) ASDDomains.coefficientBasis
      (actualOriginalCoverTensorReturnAt S hGeom s z 2 theta) at hZero
  have hSign := congrArg (preferredOrientationSign S.completion) hBase
  exact congrArg₂ (fun eps row => nativeFirstRows eps row) hSign hZero

/-- Finite averaging of literal tensor coordinates returns the finite sum
of the same original physical values at the deck-related lifts. The native
metric-frame readout is applied only at the original physical base points. -/
theorem same_actual_tensor_deck_average_has_its_literal_native_point_sum
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk) (p : ℕ),
      let C := S.atlas.charts s
      let V := Model 4
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
      let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin p => V) ASDAdjoint.AdjointModel
      let A := EuclideanSpace ℝ
        (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p)
      ∀ (G : Subgroup ((V ≃ₗᵢ[ℝ] V) ×
          (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) [Fintype G],
        (∀ g : G, ∃ j : ℤ,
          (∀ z : V, g.val.1 z = ASDAdjoint.deckCoordinates nu j z) ∧
          (∀ a : ASDAdjoint.AdjointModel, g.val.2 a = C.isotropy j a)) →
      ∀ (hMaps : ∀ g : G, MapsTo (g.val.1.symm : V → V) Z Z),
      ∀ (coord : Fc ≃L[ℝ] A) (R : G →* (A ≃ₗᵢ[ℝ] A)),
        (∀ (g : G) (T : Fc), R g (coord T) = coord
          (g.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
            (T.compContinuousLinearMap (fun _ =>
              g.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
        ∀ (values : V → A) (x : Z),
          let before := fun g : G => (⟨g.val.1.symm x.val,hMaps g x.property⟩ : Z)
          CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
            (ASDAdjoint.coverPoint nu C.chart x) ASDDomains.coefficientBasis
            (actualOriginalCoverTensorReturnAt S hGeom s x p
              (coord.symm ((Fintype.card G : ℝ)⁻¹ •
                ∑ g : G, R g (values (g.val.1.symm x.val))))) =
            (Fintype.card G : ℝ)⁻¹ • ∑ g : G,
              CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
                (ASDAdjoint.coverPoint nu C.chart (before g)) ASDDomains.coefficientBasis
                (actualOriginalCoverTensorReturnAt S hGeom s (before g) p
                  (coord.symm (values (g.val.1.symm x.val)))) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s p C V Z Fc A G _ hActual hMaps coord R hAction values x before
  obtain ⟨ret,hRet⟩ := same_cover_coordinates_have_the_actual_pointwise_native_zero_return
    S hGeom s p coord
  have hPoint (g : G) : ret x (R g (values (g.val.1.symm x.val))) =
      ret (before g) (values (g.val.1.symm x.val)) := by
    obtain ⟨j,hD,hR⟩ := hActual g
    have hDeck : x.val = ASDAdjoint.deckCoordinates nu j (before g).val := by
      rw [←hD]
      exact (g.val.1.apply_symm_apply x.val).symm
    have hBase : ASDAdjoint.coverPoint nu C.chart x =
        ASDAdjoint.coverPoint nu C.chart (before g) := by
      apply Subtype.ext
      change ASDGeometry.uniformizingMap S.completion nu C.chart x.val =
        ASDGeometry.uniformizingMap S.completion nu C.chart (before g).val
      rw [hDeck,C.deck_base j (before g).val (before g).property.1]
    have hFiber : g.val.2 = C.isotropy j := LinearIsometryEquiv.ext hR
    have hInput : coord.symm (R g (values (g.val.1.symm x.val))) =
        (C.isotropy j).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          ((coord.symm (values (g.val.1.symm x.val))).compContinuousLinearMap
            (fun _ => g.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)) := by
      apply coord.injective
      rw [coord.apply_symm_apply,←hFiber,←hAction,coord.apply_symm_apply]
    rw [hRet,hRet,hInput]
    exact same_literal_tensor_deck_action_returns_the_identical_native_zero_value
      S hGeom s p j (before g) x hDeck hBase g.val.1 hD
      (coord.symm (values (g.val.1.symm x.val)))
  rw [←hRet x]
  rw [map_smul,map_sum]
  apply congrArg ((Fintype.card G : ℝ)⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro g _
  exact (hPoint g).trans (hRet (before g) _)

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualNativeDeckProjection

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualNativeDeckProjection.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualAxisTargetReturns.lean -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open OriginalASDMeasuredPRO002ActualSignedTargetTensors
open OriginalASDMeasuredPRO002ActualAxisTensorL2Return
open OriginalASDMeasuredPRO002ActualNativeTargetProjection
open OriginalASDMeasuredPRO002FiniteDeckFirstReads
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 160000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisTargetReturns
universe u
abbrev V := Model 4

/-- The actual signed target restoration is returned at ranks zero and two
through the same finite deck group, then through the already supplied IY.
The original native tensors, literal averages and frame coefficient return
are all retained. Their admission uses the actual V004 measured source frame. -/
theorem actual_measured_axis_target_rows_return_through_the_same_original_IY
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let P := ASDGeometry.Complement S.completion
    let H := EuclideanSpace ℝ (Fin 12)
    let Y := Lp H 2 S.measure
    let J0Value := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
    let J2Value := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0
    let NV := WithLp 2 (J0Value × J2Value)
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (IY : Y ≃L[ℝ] TY) (targetFrame : P → H →ₗᵢ[ℝ] NV),
      (∀ y : Y,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY y : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY y : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (y q)) →
    ∀ (s : Completion.Surface disk) (L : V ≃L[ℝ] V) (radius : ℝ), 0 < radius →
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource S.completion ν C.chart
    let x0 := C.chart.chart.symm (Completion.surfaceMap disk s)
    let Q := Metric.closedBall x0 radius
    let back := fun x : V => L.symm (x-x0)
    let Z := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
    let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z
    let phi := ASDGeometry.uniformizingMap S.completion ν C.chart
    let flat := (volume : Measure V).restrict Q
    let rho := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s)
    let cover := (Measure.comap (Subtype.val : Z → V)
      ((volume : Measure V).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
        (Subtype.val ⁻¹' Q)
    let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
    let g := fun x : V => affineCoverGram (CovariantSobolev.metricGram gc x) L
    let A0 := EuclideanSpace ℝ
      (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 0)
    let A2 := EuclideanSpace ℝ
      (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 2)
    ∀ (W : Set V), Q ⊆ U → IsOpen W → Q ⊆ W →
      Q ⊆ (fun x : V => x0+L x) ''
        {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi} →
    ∀ (epsilon : ℝ), ContDiffOn ℝ ∞ g W → (∀ x ∈ W, (g x).PosDef) →
      (∀ x ∈ W, (actualSignedTargetCrossBlock (g x) epsilon).det ≠ 0) →
    ∀ (eta : V → ℝ), ContDiff ℝ ∞ eta → tsupport eta ⊆ Q →
    ∃ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) ×
      (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) (_ : Fintype Gamma),
    let D := (MonoidHom.fst (V ≃ₗᵢ[ℝ] V)
      (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)).comp Gamma.subtype
    (∀ g0 : Gamma, ∃ j : ℤ,
      (∀ z : V, g0.val.1 z = ASDAdjoint.deckCoordinates ν j z) ∧
      (∀ a : ASDAdjoint.AdjointModel, g0.val.2 a = C.isotropy j a)) ∧
    (∀ j : ℤ, ∃ g0 : Gamma,
      (∀ z : V, g0.val.1 z = ASDAdjoint.deckCoordinates ν j z) ∧
      (∀ a : ASDAdjoint.AdjointModel, g0.val.2 a = C.isotropy j a)) ∧
    ∃ (coord0 : ScalarTensor ≃L[ℝ] A0) (coord2 : TwoTensor ≃L[ℝ] A2)
      (rho0 : Gamma →* (A0 ≃ₗᵢ[ℝ] A0)) (rho2 : Gamma →* (A2 ≃ₗᵢ[ℝ] A2)),
      (∀ (h : Gamma) (T : ScalarTensor), rho0 h (coord0 T) = coord0
        (h.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (T.compContinuousLinearMap (fun _ =>
            h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) ∧
      (∀ (h : Gamma) (T : TwoTensor), rho2 h (coord2 T) = coord2
        (h.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (T.compContinuousLinearMap (fun _ =>
            h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) ∧
    let matrix0 := fun x : V => eta x •
      ((coord0.toContinuousLinearMap.comp (actualTargetAffineScalar L)).comp
        (actualSignedTargetRestore (g x) epsilon))
    let matrix2 := fun x : V => eta x •
      ((coord2.toContinuousLinearMap.comp (actualTargetAffineTwo L)).comp
        (actualSignedTargetRestore (g x) epsilon))
    ∃ (J0 : PeriodicBodyL2 →L[ℝ] Lp A0 2 flat)
      (J2 : PeriodicBodyL2 →L[ℝ] Lp A2 2 flat)
      (R0 : PeriodicBodyL2 →L[ℝ] originalNativeSobolevSubmodule S 0 0)
      (R2 : PeriodicBodyL2 →L[ℝ] originalNativeSobolevSubmodule S 2 0)
      (N : PeriodicBodyL2 →L[ℝ] Y),
      (∀ u, (fun x => J0 u x) =ᵐ[flat]
        deckSmoothAverage D rho0 (fun x => matrix0 x (u (physicalToTorus (back x))))) ∧
      (∀ u, (fun x => J2 u x) =ᵐ[flat]
        deckSmoothAverage D rho2 (fun x => matrix2 x (u (physicalToTorus (back x))))) ∧
      (∀ u, ∀ᵐ q ∂S.measure, q.val ∉ phi '' Q →
        (R0 u : ASDDomains.JetSpace S.measure 0 0) 0 q = 0) ∧
      (∀ u, ∀ᵐ q ∂S.measure, q.val ∉ phi '' Q →
        (R2 u : ASDDomains.JetSpace S.measure 2 0) 0 q = 0) ∧
      (∀ u,
        (fun z : Z => (R0 u : ASDDomains.JetSpace S.measure 0 0) 0 (pc z)) =ᵐ[cover]
          fun z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric (pc z) ASDDomains.coefficientBasis
            (actualOriginalCoverTensorReturnAt S hGeom s z 0 (coord0.symm (J0 u z.val)))) ∧
      (∀ u,
        (fun z : Z => (R2 u : ASDDomains.JetSpace S.measure 2 0) 0 (pc z)) =ᵐ[cover]
          fun z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric (pc z) ASDDomains.coefficientBasis
            (actualOriginalCoverTensorReturnAt S hGeom s z 2 (coord2.symm (J2 u z.val)))) ∧
      let literal := fun u q => WithLp.toLp 2
        ((R0 u : ASDDomains.JetSpace S.measure 0 0) 0 q,
          (R2 u : ASDDomains.JetSpace S.measure 2 0) 0 q)
      (∀ u, (fun q => N u q) =ᵐ[S.measure] fun q => ∑ i : Fin 12,
        inner ℝ (targetFrame q (EuclideanSpace.basisFun (Fin 12) ℝ i)) (literal u q) •
          EuclideanSpace.basisFun (Fin 12) ℝ i) ∧
      (∀ u, (fun q => WithLp.toLp 2
        ((WithLp.ofLp (IY (N u) : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
          (WithLp.ofLp (IY (N u) : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (N u q)) ∧
      (∀ u, (∀ᵐ q ∂S.measure, literal u q ∈ Set.range (targetFrame q)) →
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY (N u) : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY (N u) : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] literal u) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro P H Y J0Value J2Value NV TY IY targetFrame hIY s L radius hRadius
    C U x0 Q back Z pc phi flat rho cover gc g A0 A2
    W hQU hW hQW hBox epsilon hG hPos hDet eta hEta hEtaQ
  obtain ⟨Gamma,hFinite,hActual,hIntegers,hRanks⟩ :=
    actual_frames_return_the_same_affine_tensor_L2_rows_to_the_native_space
      S hFrame hGeom hP s
  letI : Fintype Gamma := hFinite
  let D := (MonoidHom.fst (V ≃ₗᵢ[ℝ] V)
    (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)).comp Gamma.subtype
  obtain ⟨coord0,lift0,_hCoord0,hLift0,hReturn0⟩ := hRanks 0
  obtain ⟨coord2,lift2,_hCoord2,hLift2,hReturn2⟩ := hRanks 2
  let rho0 := lift0.comp Gamma.subtype
  let rho2 := lift2.comp Gamma.subtype
  let matrix0 : V → BodyValue →L[ℝ] A0 := fun x => eta x •
    ((coord0.toContinuousLinearMap.comp (actualTargetAffineScalar L)).comp
      (actualSignedTargetRestore (g x) epsilon))
  let matrix2 : V → BodyValue →L[ℝ] A2 := fun x => eta x •
    ((coord2.toContinuousLinearMap.comp (actualTargetAffineTwo L)).comp
      (actualSignedTargetRestore (g x) epsilon))
  have hQ : IsCompact Q := isCompact_closedBall x0 radius
  obtain ⟨hM0,hM0Compact,hM0Support,_hM0Value⟩ :=
    same_signed_target_cutoff_has_its_smooth_compact_matrix
      W Q g epsilon hW hG hPos hDet hQ hQW eta hEta hEtaQ
      (coord0.toContinuousLinearMap.comp (actualTargetAffineScalar L))
  obtain ⟨hM2,hM2Compact,hM2Support,_hM2Value⟩ :=
    same_signed_target_cutoff_has_its_smooth_compact_matrix
      W Q g epsilon hW hG hPos hDet hQ hQW eta hEta hEtaQ
      (coord2.toContinuousLinearMap.comp (actualTargetAffineTwo L))
  have hJac : 0 < |LinearMap.det L.toLinearEquiv.toLinearMap| :=
    abs_pos.mpr L.toLinearEquiv.isUnit_det'.ne_zero
  have hMap : Measure.map (fun x : V => x0+L x) (volume : Measure V) =
      ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹ • volume :=
    same_affine_coordinate_pushes_volume_by_its_original_determinant x0 L
  obtain ⟨J0,R0,_hDense0,hJ0,hSupport0,hR0⟩ :=
    hReturn0 radius hRadius L hJac hMap hQU hBox matrix0 hM0 hM0Compact hM0Support
  obtain ⟨J2,R2,_hDense2,hJ2,hSupport2,hR2⟩ :=
    hReturn2 radius hRadius L hJac hMap hQU hBox matrix2 hM2 hM2Compact hM2Support
  obtain ⟨N,hN,hNRows,hNLiteral⟩ :=
    same_native_zero_rows_return_through_the_same_published_target_frame
      S hGeom TY IY targetFrame hIY PeriodicBodyL2 R0 R2
  exact ⟨Gamma,hFinite,hActual,hIntegers,coord0,coord2,rho0,rho2,
    (fun h T => hLift0 h.val T),(fun h T => hLift2 h.val T),J0,J2,R0,R2,N,
    hJ0,hJ2,(fun u => hSupport0 u 0),(fun u => hSupport2 u 0),hR0,hR2,
    hN,hNRows,hNLiteral⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisTargetReturns

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualAxisTargetReturns.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualAxisTargetFiber.lean -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn
open OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
open OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open OriginalASDRegularSourcePRO002HigherNativeTarget
open OriginalASDRegularSourcePRO002HigherNativeFrame
open OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open OriginalASDMeasuredPRO002ActualSignedTargetTensors
open OriginalASDMeasuredPRO002ActualSignedTargetNativeFiber
open OriginalASDMeasuredPRO002ActualNativeDeckProjection
open OriginalASDMeasuredPRO002ActualAxisTargetReturns
open OriginalASDMeasuredPRO002FiniteDeckFirstReads
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open scoped Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 160000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisTargetFiber
universe u
abbrev V := Model 4

/-- The same actual signed restoration, including its physical cutoff, is
in the original native self-dual fiber after the actual finite deck average.
The original orientation is required only where that very cutoff is nonzero. -/
theorem same_actual_signed_target_deck_average_is_in_the_original_native_fiber
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk) (L : V ≃L[ℝ] V),
      let C := S.atlas.charts s
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint nu C.chart z
      let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
      let g := fun x : V => affineCoverGram (CovariantSobolev.metricGram gc x) L
      let A2 := EuclideanSpace ℝ
        (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 2)
      ∀ (epsilon : ℝ) (eta : V → ℝ),
        (∀ z : Z, eta z.val ≠ 0 → (g z.val).PosDef) →
        (∀ z : Z, eta z.val ≠ 0 →
          (actualSignedTargetCrossBlock (g z.val) epsilon).det ≠ 0) →
        (∀ z : Z, eta z.val ≠ 0 →
          (if 0 < ASDGeometry.orientationForm S.completion (pc z)
            (fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z
              (L (EuclideanSpace.single i (1 : ℝ)))) then (1 : ℝ) else -1) = epsilon) →
      ∀ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) ×
          (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) [Fintype Gamma],
        (∀ h : Gamma, ∃ j : ℤ,
          (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates nu j x) ∧
          (∀ a : ASDAdjoint.AdjointModel, h.val.2 a = C.isotropy j a)) →
      ∀ (coord2 : TwoTensor ≃L[ℝ] A2) (rho2 : Gamma →* (A2 ≃ₗᵢ[ℝ] A2)),
        (∀ (h : Gamma) (T : TwoTensor), rho2 h (coord2 T) = coord2
          (h.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
            (T.compContinuousLinearMap (fun _ =>
              h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
      let D := (MonoidHom.fst (V ≃ₗᵢ[ℝ] V)
        (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)).comp Gamma.subtype
      let matrix2 := fun x : V => eta x •
        ((coord2.toContinuousLinearMap.comp (actualTargetAffineTwo L)).comp
          (actualSignedTargetRestore (g x) epsilon))
      ∀ (values : V → TargetTwelve) (z : Z),
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
          (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 2
            (coord2.symm (deckSmoothAverage D rho2 (fun x => matrix2 x (values x)) z.val))) ∈
              nativeSelfDualValues S (pc z) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s L C Z pc gc g A2 epsilon eta hPos hDet hOrientation
    Gamma _ hActual coord2 rho2 hAction D matrix2 values z
  have hMaps (h : Gamma) : MapsTo (h.val.1.symm : V → V) Z Z := by
    obtain ⟨j,hD,_⟩ := hActual (h⁻¹)
    intro x hx
    change h.val.1.symm x ∈ Z
    have heq : h.val.1.symm x = ASDAdjoint.deckCoordinates nu j x := hD x
    rw [heq]
    refine ⟨C.deck_source j x hx.1,?_⟩
    rw [C.deck_base j x hx.1]
    exact hx.2
  let before := fun h : Gamma => (⟨h.val.1.symm z.val,hMaps h z.property⟩ : Z)
  have hBase (h : Gamma) : pc (before h) = pc z := by
    obtain ⟨j,hD,_⟩ := hActual (h⁻¹)
    apply Subtype.ext
    change ASDGeometry.uniformizingMap S.completion nu C.chart (h.val.1.symm z.val) =
      ASDGeometry.uniformizingMap S.completion nu C.chart z.val
    rw [show h.val.1.symm z.val = ASDAdjoint.deckCoordinates nu j z.val from hD z.val,
      C.deck_base j z.val z.property.1]
  obtain ⟨ret,hRet⟩ := same_cover_coordinates_have_the_actual_pointwise_native_zero_return
    S hGeom s 2 coord2
  have hEach (w : Z) :
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
        (pc w) ASDDomains.coefficientBasis
        (actualOriginalCoverTensorReturnAt S hGeom s w 2
          (coord2.symm (matrix2 w.val (values w.val)))) ∈ nativeSelfDualValues S (pc w) := by
    have hMatrix : matrix2 w.val (values w.val) = eta w.val •
        coord2 (actualTargetAffineTwo L
          (actualSignedTargetRestore (g w.val) epsilon (values w.val))) := rfl
    rw [hMatrix,←hRet w,map_smul,hRet w,coord2.symm_apply_apply]
    by_cases hEta : eta w.val = 0
    · rw [hEta,zero_smul]
      exact (nativeSelfDualValues S (pc w)).zero_mem
    · apply (nativeSelfDualValues S (pc w)).smul_mem
      have hSquare := same_actual_affine_cover_signed_hodge_is_an_involution S hGeom s w L
      change actualSignedHodge (g w.val)
        (if 0 < ASDGeometry.orientationForm S.completion (pc w)
          (fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart w
            (L (EuclideanSpace.single i (1 : ℝ)))) then (1 : ℝ) else -1) *
        actualSignedHodge (g w.val)
        (if 0 < ASDGeometry.orientationForm S.completion (pc w)
          (fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart w
            (L (EuclideanSpace.single i (1 : ℝ)))) then (1 : ℝ) else -1) = 1 at hSquare
      rw [hOrientation w hEta] at hSquare
      have hRestore := (same_signed_target_has_its_exact_smooth_twelve_encode_restore
        (Set.univ : Set V) {w.val} (fun _ : V => g w.val) epsilon
        contDiffOn_const (fun _ _ => hPos w hEta) (fun _ _ => hDet w hEta)
        (isCompact_singleton) (Set.subset_univ _)).2.2.2 w.val (Set.mem_univ _) hSquare
      have hSelf : ActualSignedSelfDual (g w.val) epsilon
          (actualSignedTargetRestore (g w.val) epsilon (values w.val)) :=
        (hRestore.1 (values w.val)).1
      have hNative := same_actual_signed_target_row_returns_to_the_original_native_fiber
        S hGeom s w L (actualSignedTargetRestore (g w.val) epsilon (values w.val))
      apply hNative
      change ActualSignedSelfDual (g w.val)
        (if 0 < ASDGeometry.orientationForm S.completion (pc w)
          (fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart w
            (L (EuclideanSpace.single i (1 : ℝ)))) then (1 : ℝ) else -1)
        (actualSignedTargetRestore (g w.val) epsilon (values w.val))
      rw [hOrientation w hEta]
      exact hSelf
  have hSum := same_actual_tensor_deck_average_has_its_literal_native_point_sum
    S hGeom s 2 Gamma hActual hMaps coord2 rho2 hAction
      (fun x => matrix2 x (values x)) z
  change CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
    (pc z) ASDDomains.coefficientBasis
    (actualOriginalCoverTensorReturnAt S hGeom s z 2
      (coord2.symm ((Fintype.card Gamma : ℝ)⁻¹ •
        ∑ h : Gamma, rho2 h (matrix2 (h.val.1.symm z.val)
          (values (h.val.1.symm z.val)))))) ∈ nativeSelfDualValues S (pc z)
  rw [hSum]
  apply (nativeSelfDualValues S (pc z)).smul_mem
  apply (nativeSelfDualValues S (pc z)).sum_mem
  intro h _
  have hm := hEach (before h)
  have hSpace : nativeSelfDualValues S (pc (before h)) = nativeSelfDualValues S (pc z) :=
    congrArg (nativeSelfDualValues S) (hBase h)
  rw [hSpace] at hm
  exact hm

/-- Exact self-duality on the retained original cover suffices to identify
the already chosen IY projection globally. The two sides are the original
Lp zero rows, so the cover-to-complement step uses their actual measurability. -/
theorem same_original_cover_selfdual_rows_identify_the_given_IY_return
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let P := ASDGeometry.Complement S.completion
    let H := EuclideanSpace ℝ (Fin 12)
    let Y := Lp H 2 S.measure
    let V0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
    let V2 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0
    let NV := WithLp 2 (V0 × V2)
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
      (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1 →
    ∀ (IY : Y ≃L[ℝ] TY) (targetFrame : P → H →ₗᵢ[ℝ] NV),
      (∀ y : Y, (fun q => WithLp.toLp 2
        ((WithLp.ofLp (IY y : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
          (WithLp.ofLp (IY y : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (y q)) →
    ∀ (s : Completion.Surface disk) (Q : Set V), IsCompact Q →
      Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart →
      (∀ (j : ℤ) (z : V), z ∈ Q → ASDAdjoint.deckCoordinates nu j z ∈ Q) →
      let C := S.atlas.charts s
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint nu C.chart z
      let phi := ASDGeometry.uniformizingMap S.completion nu C.chart
      let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s)
      let cover := (Measure.comap (Subtype.val : Z → V)
        ((volume : Measure V).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
          (Subtype.val ⁻¹' Q)
    ∀ (x0 : Lp V0 2 S.measure) (x2 : Lp V2 2 S.measure) (y : Y),
      (∀ᵐ q ∂S.measure, q.val ∉ phi '' Q → x0 q = 0) →
      (∀ᵐ q ∂S.measure, q.val ∉ phi '' Q → x2 q = 0) →
      (∀ᵐ z ∂cover, x2 (pc z) ∈ nativeSelfDualValues S (pc z)) →
      ((fun q => y q) =ᵐ[S.measure] fun q => ∑ i : Fin 12,
        inner ℝ (targetFrame q (EuclideanSpace.basisFun (Fin 12) ℝ i))
          (WithLp.toLp 2 (x0 q,x2 q)) • EuclideanSpace.basisFun (Fin 12) ℝ i) →
      (fun q => WithLp.toLp 2
        ((WithLp.ofLp (IY y : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
          (WithLp.ofLp (IY y : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
        =ᵐ[S.measure] fun q => WithLp.toLp 2 (x0 q,x2 q) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro P H Y V0 V2 NV TY hTY IY targetFrame hIY s Q hQ hQU hInv
    C Z pc phi rho cover x0 x2 y hOutside0 hOutside2 hSelf hProjection
  let Phys : Set P := Subtype.val ⁻¹' (phi '' Q)
  let y0 := (WithLp.ofLp (IY y : ASDLinearization.TargetSpace S.measure 1)).1 0
  let y2 := (WithLp.ofLp (IY y : ASDLinearization.TargetSpace S.measure 1)).2 0
  let basis := EuclideanSpace.basisFun (Fin 12) ℝ
  have hSat := same_actual_deck_invariant_cover_support_is_saturated S s Q hQU hInv
  obtain ⟨_hMP,hCover,_hSub⟩ :=
    same_saturated_actual_cover_support_supplies_the_exact_restricted_measure_maps
      S hGeom hP s Q hQ hQU hSat
  have hFiber := original_target_frame_range_is_in_same_selfdual_fiber_ae S targetFrame
    (original_target_frame_columns_have_same_selfdual_two_row S hGeom TY hTY IY targetFrame hIY)
  have hInside : (fun z : Z => WithLp.toLp 2 (y0 (pc z),y2 (pc z))) =ᵐ[cover]
      fun z => WithLp.toLp 2 (x0 (pc z),x2 (pc z)) := by
    filter_upwards [hCover.ae (hIY y),hCover.ae hProjection,hCover.ae hFiber,hSelf]
      with z hRead hProj hFiberz hSD
    change WithLp.toLp 2 (y0 (pc z),y2 (pc z)) = _ at hRead
    rw [hRead,hProj]
    have hRange : WithLp.toLp 2 (x0 (pc z),x2 (pc z)) ∈ Set.range (targetFrame (pc z)) := by
      rw [same_twelve_frame_range_is_the_native_target_fiber S (pc z) (targetFrame (pc z)) hFiberz]
      exact hSD
    obtain ⟨a,ha⟩ := hRange
    rw [←ha]
    change targetFrame (pc z)
      (∑ i : Fin 12, inner ℝ (targetFrame (pc z) (basis i))
        (targetFrame (pc z) a) • basis i) = targetFrame (pc z) a
    apply congrArg (targetFrame (pc z))
    calc
      (∑ i : Fin 12, inner ℝ (targetFrame (pc z) (basis i))
          (targetFrame (pc z) a) • basis i) =
          ∑ i : Fin 12, inner ℝ (basis i) a • basis i := by
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg (fun r : ℝ => r • basis i)
          ((targetFrame (pc z)).inner_map_map (basis i) a)
      _ = a := basis.sum_repr' a
  have hOutside : ∀ᵐ q ∂S.measure, q ∉ Phys →
      WithLp.toLp 2 (y0 q,y2 q) = WithLp.toLp 2 (x0 q,x2 q) := by
    filter_upwards [hIY y,hProjection,hOutside0,hOutside2] with q hRead hProj h0 h2
    intro hq
    have hx0 := h0 hq
    have hx2 := h2 hq
    change WithLp.toLp 2 (y0 q,y2 q) = _ at hRead
    rw [hRead,hProj,hx0,hx2]
    change targetFrame q (∑ i : Fin 12,
      inner ℝ (targetFrame q (basis i)) (0 : NV) • basis i) = 0
    simp only [inner_zero_right,zero_smul,Finset.sum_const_zero,map_zero]
  have hZero : y0 = x0 :=
    same_original_zero_reads_on_saturated_cover_and_complement_are_equal
      S hGeom hP s Q hQ hQU hSat 0 y0 x0
      (hInside.mono fun z hz => congrArg (fun v => (WithLp.ofLp v).1) hz)
      (hOutside.mono fun q hq h => congrArg (fun v => (WithLp.ofLp v).1) (hq h))
  have hTwo : y2 = x2 :=
    same_original_zero_reads_on_saturated_cover_and_complement_are_equal
      S hGeom hP s Q hQ hQU hSat 2 y2 x2
      (hInside.mono fun z hz => congrArg (fun v => (WithLp.ofLp v).2) hz)
      (hOutside.mono fun q hq h => congrArg (fun v => (WithLp.ofLp v).2) (hq h))
  change (fun q => WithLp.toLp 2 (y0 q,y2 q)) =ᵐ[S.measure]
    fun q => WithLp.toLp 2 (x0 q,x2 q)
  rw [hZero,hTwo]

/-- The retained sign and actual frame discharge the native target-range
obligation for the very maps already returned by the original axis construction.
Both zero rows and the published IY value are literal, with no additional range
assumption on the periodic input. -/
theorem actual_measured_signed_axis_targets_have_their_literal_original_IY_return
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let P := ASDGeometry.Complement S.completion
    let H := EuclideanSpace ℝ (Fin 12)
    let Y := Lp H 2 S.measure
    let J0Value := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
    let J2Value := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0
    let NV := WithLp 2 (J0Value × J2Value)
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
      (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1 →
    ∀ (IY : Y ≃L[ℝ] TY) (targetFrame : P → H →ₗᵢ[ℝ] NV),
      (∀ y : Y,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY y : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY y : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (y q)) →
    ∀ (s : Completion.Surface disk) (L : V ≃L[ℝ] V) (radius : ℝ), 0 < radius →
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource S.completion ν C.chart
    let x0 := C.chart.chart.symm (Completion.surfaceMap disk s)
    let Q := Metric.closedBall x0 radius
    let back := fun x : V => L.symm (x-x0)
    let Z := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
    let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z
    let phi := ASDGeometry.uniformizingMap S.completion ν C.chart
    let flat := (volume : Measure V).restrict Q
    let rho := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s)
    let cover := (Measure.comap (Subtype.val : Z → V)
      ((volume : Measure V).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
        (Subtype.val ⁻¹' Q)
    let gc := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
    let g := fun x : V => affineCoverGram (CovariantSobolev.metricGram gc x) L
    let A0 := EuclideanSpace ℝ
      (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 0)
    let A2 := EuclideanSpace ℝ
      (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 2)
    ∀ (W : Set V), Q ⊆ U → IsOpen W → Q ⊆ W →
      Q ⊆ (fun x : V => x0+L x) ''
        {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi} →
    ∀ (epsilon : ℝ), ContDiffOn ℝ ∞ g W → (∀ x ∈ W, (g x).PosDef) →
      (∀ x ∈ W, (actualSignedTargetCrossBlock (g x) epsilon).det ≠ 0) →
    ∀ (eta : V → ℝ), ContDiff ℝ ∞ eta → tsupport eta ⊆ Q →
      (∀ z : Z, eta z.val ≠ 0 →
        (if 0 < ASDGeometry.orientationForm S.completion (pc z)
          (fun i : Fin 4 => ASDAdjoint.coverTangent ν C.chart z
            (L (EuclideanSpace.single i (1 : ℝ)))) then (1 : ℝ) else -1) = epsilon) →
    ∃ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) ×
      (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) (_ : Fintype Gamma),
    let D := (MonoidHom.fst (V ≃ₗᵢ[ℝ] V)
      (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)).comp Gamma.subtype
    (∀ g0 : Gamma, ∃ j : ℤ,
      (∀ z : V, g0.val.1 z = ASDAdjoint.deckCoordinates ν j z) ∧
      (∀ a : ASDAdjoint.AdjointModel, g0.val.2 a = C.isotropy j a)) ∧
    (∀ j : ℤ, ∃ g0 : Gamma,
      (∀ z : V, g0.val.1 z = ASDAdjoint.deckCoordinates ν j z) ∧
      (∀ a : ASDAdjoint.AdjointModel, g0.val.2 a = C.isotropy j a)) ∧
    ∃ (coord0 : ScalarTensor ≃L[ℝ] A0) (coord2 : TwoTensor ≃L[ℝ] A2)
      (rho0 : Gamma →* (A0 ≃ₗᵢ[ℝ] A0)) (rho2 : Gamma →* (A2 ≃ₗᵢ[ℝ] A2)),
      (∀ (h : Gamma) (T : ScalarTensor), rho0 h (coord0 T) = coord0
        (h.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (T.compContinuousLinearMap (fun _ =>
            h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) ∧
      (∀ (h : Gamma) (T : TwoTensor), rho2 h (coord2 T) = coord2
        (h.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (T.compContinuousLinearMap (fun _ =>
            h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) ∧
    let matrix0 := fun x : V => eta x •
      ((coord0.toContinuousLinearMap.comp (actualTargetAffineScalar L)).comp
        (actualSignedTargetRestore (g x) epsilon))
    let matrix2 := fun x : V => eta x •
      ((coord2.toContinuousLinearMap.comp (actualTargetAffineTwo L)).comp
        (actualSignedTargetRestore (g x) epsilon))
    ∃ (J0 : PeriodicBodyL2 →L[ℝ] Lp A0 2 flat)
      (J2 : PeriodicBodyL2 →L[ℝ] Lp A2 2 flat)
      (R0 : PeriodicBodyL2 →L[ℝ] originalNativeSobolevSubmodule S 0 0)
      (R2 : PeriodicBodyL2 →L[ℝ] originalNativeSobolevSubmodule S 2 0)
      (N : PeriodicBodyL2 →L[ℝ] Y),
      (∀ u, (fun x => J0 u x) =ᵐ[flat]
        deckSmoothAverage D rho0 (fun x => matrix0 x (u (physicalToTorus (back x))))) ∧
      (∀ u, (fun x => J2 u x) =ᵐ[flat]
        deckSmoothAverage D rho2 (fun x => matrix2 x (u (physicalToTorus (back x))))) ∧
      (∀ u, ∀ᵐ q ∂S.measure, q.val ∉ phi '' Q →
        (R0 u : ASDDomains.JetSpace S.measure 0 0) 0 q = 0) ∧
      (∀ u, ∀ᵐ q ∂S.measure, q.val ∉ phi '' Q →
        (R2 u : ASDDomains.JetSpace S.measure 2 0) 0 q = 0) ∧
      (∀ u,
        (fun z : Z => (R0 u : ASDDomains.JetSpace S.measure 0 0) 0 (pc z)) =ᵐ[cover]
          fun z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric (pc z) ASDDomains.coefficientBasis
            (actualOriginalCoverTensorReturnAt S hGeom s z 0 (coord0.symm (J0 u z.val)))) ∧
      (∀ u,
        (fun z : Z => (R2 u : ASDDomains.JetSpace S.measure 2 0) 0 (pc z)) =ᵐ[cover]
          fun z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric (pc z) ASDDomains.coefficientBasis
            (actualOriginalCoverTensorReturnAt S hGeom s z 2 (coord2.symm (J2 u z.val)))) ∧
      let literal := fun u q => WithLp.toLp 2
        ((R0 u : ASDDomains.JetSpace S.measure 0 0) 0 q,
          (R2 u : ASDDomains.JetSpace S.measure 2 0) 0 q)
      (∀ u, (fun q => N u q) =ᵐ[S.measure] fun q => ∑ i : Fin 12,
        inner ℝ (targetFrame q (EuclideanSpace.basisFun (Fin 12) ℝ i)) (literal u q) •
          EuclideanSpace.basisFun (Fin 12) ℝ i) ∧
      (∀ u, (fun q => WithLp.toLp 2
        ((WithLp.ofLp (IY (N u) : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
          (WithLp.ofLp (IY (N u) : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (N u q)) ∧
      (∀ u,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY (N u) : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY (N u) : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] literal u) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro P H Y J0Value J2Value NV TY hTY IY targetFrame hIY s L radius hRadius
    C U x0 Q back Z pc phi flat rho cover gc g A0 A2
    W hQU hW hQW hBox epsilon hG hPos hDet eta hEta hEtaQ hOrientation
  obtain ⟨Gamma,hFinite,hActual,hIntegers,coord0,coord2,rho0,rho2,hLift0,hLift2,
      J0,J2,R0,R2,N,hJ0,hJ2,hSupport0,hSupport2,hR0,hR2,hN,hNRows,_hNRange⟩ :=
    actual_measured_axis_target_rows_return_through_the_same_original_IY
      S hFrame hGeom hP TY IY targetFrame hIY s L radius hRadius
      W hQU hW hQW hBox epsilon hG hPos hDet eta hEta hEtaQ
  letI : Fintype Gamma := hFinite
  let D := (MonoidHom.fst (V ≃ₗᵢ[ℝ] V)
    (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)).comp Gamma.subtype
  let matrix0 := fun x : V => eta x •
    ((coord0.toContinuousLinearMap.comp (actualTargetAffineScalar L)).comp
      (actualSignedTargetRestore (g x) epsilon))
  let matrix2 := fun x : V => eta x •
    ((coord2.toContinuousLinearMap.comp (actualTargetAffineTwo L)).comp
      (actualSignedTargetRestore (g x) epsilon))
  obtain ⟨_hx0,_hAxis,_hPhi,G0,hFinite0,_hActual0,hAll0,_hCenter0,_hFree0,hBalls0⟩ :=
    OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck S s
  obtain ⟨hQ,hGroup0⟩ := hBalls0 radius hRadius
  have hInv (j : ℤ) (z : V) (hz : z ∈ Q) : ASDAdjoint.deckCoordinates ν j z ∈ Q := by
    obtain ⟨g0,hD0,_⟩ := hAll0 j
    rw [←hD0]
    exact (hGroup0 g0).1 hz
  have hSat := same_actual_deck_invariant_cover_support_is_saturated S s Q hQU hInv
  obtain ⟨_hMP,_hCover,hSub⟩ :=
    same_saturated_actual_cover_support_supplies_the_exact_restricted_measure_maps
      S hGeom hP s Q hQ hQU hSat
  have hEtaW (z : Z) (hz : eta z.val ≠ 0) : z.val ∈ W :=
    hQW (hEtaQ (subset_tsupport eta hz))
  have hGlobal (u : PeriodicBodyL2) :
      (fun q => WithLp.toLp 2
        ((WithLp.ofLp (IY (N u) : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
          (WithLp.ofLp (IY (N u) : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
        =ᵐ[S.measure] fun q => WithLp.toLp 2
          ((R0 u : ASDDomains.JetSpace S.measure 0 0) 0 q,
            (R2 u : ASDDomains.JetSpace S.measure 2 0) 0 q) := by
    apply same_original_cover_selfdual_rows_identify_the_given_IY_return
      S hGeom hP TY hTY IY targetFrame hIY s Q hQ hQU hInv
      ((R0 u : ASDDomains.JetSpace S.measure 0 0) 0)
      ((R2 u : ASDDomains.JetSpace S.measure 2 0) 0)
      (N u) (hSupport0 u) (hSupport2 u) ?_ (hN u)
    filter_upwards [hR2 u,hSub.ae (hJ2 u)] with z hr hj
    rw [hr,hj]
    exact same_actual_signed_target_deck_average_is_in_the_original_native_fiber
      S hGeom s L epsilon eta (fun z hz => hPos z.val (hEtaW z hz))
      (fun z hz => hDet z.val (hEtaW z hz)) hOrientation
      Gamma hActual coord2 rho2 hLift2
      (fun x => u (physicalToTorus (back x))) z
  exact ⟨Gamma,hFinite,hActual,hIntegers,coord0,coord2,rho0,rho2,hLift0,hLift2,
    J0,J2,R0,R2,N,hJ0,hJ2,hSupport0,hSupport2,hR0,hR2,hN,hNRows,hGlobal⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisTargetFiber

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualAxisTargetFiber.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualAffineTargetDeckRead.lean -/
section
noncomputable section
open Set Function Filter MeasureTheory ContinuousLinearMap Manifold Bundle
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDMeasuredPRO002AffineBodyFirstReads
open OriginalASDMeasuredPRO002NativeTensorZeroRead
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open OriginalASDMeasuredPRO002ActualSignedTargetTensors
open scoped Topology ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 180000

open private encode_coordinate from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyHasItsExactTwelveSelfDualCoordinates
open private euclidean_sum_apply from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualBodySuppliesItsPeriodicMatrixCoefficients

open OriginalASDMeasuredPRO002ActualAffineTargetRead
open OriginalASDRegularSourcePRO002HigherFullAxisCompletedEquivariance

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAffineTargetDeckRead
universe u

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
abbrev V := Model 4
abbrev Tensor (p : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin p => V) ASDAdjoint.AdjointModel
abbrev Coordinates (p : ℕ) := EuclideanSpace ℝ
  (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p)
local instance (p : ℕ) : NormedAddCommGroup (Tensor p) := ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ (Tensor p) := ContinuousMultilinearMap.normedSpace

/-- The same actual order-one target has a bounded cutoff read into the
whole original periodic twelve-coordinate target. Both rank-zero native
components are read at order zero. The conclusion keeps their exact native
zero slots and the retained affine Haar chart and scalar cutoff. -/
theorem same_original_target_has_its_actual_equivariant_affine_periodic_cutoff_read
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
      (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1 →
    ∀ (s : Completion.Surface disk) (x0 : V) (L : V ≃L[ℝ] V),
      0 < |LinearMap.det L.toLinearEquiv.toLinearMap| →
      Measure.map (fun x : V => x0+L x) (volume : Measure V) =
        ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹ • volume →
    ∀ (Q : Set V), IsCompact Q →
      Q ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
      (∀ (j : ℤ) (z : V), z ∈ Q → ASDAdjoint.deckCoordinates ν j z ∈ Q) →
      Q ⊆ (fun x : V => x0+L x) '' {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi} →
    ∀ (chi : V → ℝ), ContDiff ℝ ∞ chi → tsupport chi ⊆ Q →
    ∀ (coord0 : Tensor 0 ≃L[ℝ] Coordinates 0) (coord2 : Tensor 2 ≃L[ℝ] Coordinates 2),
      let C := S.atlas.charts s
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z
      let flat := (volume : Measure V).restrict Q
      let rho := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s)
      let cover := (Measure.comap (Subtype.val : Z → V)
        ((volume : Measure V).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
          (Subtype.val ⁻¹' Q)
      let chart := fun z : PeriodicBodyTorus => x0+L (physicalBoxRead z)
      let back := fun x : V => physicalToTorus (L.symm (x-x0))
      ∃ (J0 : TY →L[ℝ] Lp (Coordinates 0) 2 flat)
        (J2 : TY →L[ℝ] Lp (Coordinates 2) 2 flat)
        (tIn : TY →L[ℝ] PeriodicBodyL2),
        (∀ y : TY,
          (fun z : Z => (WithLp.ofLp y.val).1 0 (pc z)) =ᵐ[cover]
            fun z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
              S.metricData.metric (pc z) ASDDomains.coefficientBasis
              (actualOriginalCoverTensorReturnAt S hGeom s z 0 (coord0.symm (J0 y z.val)))) ∧
        (∀ y : TY,
          (fun z : Z => (WithLp.ofLp y.val).2 0 (pc z)) =ᵐ[cover]
            fun z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
              S.metricData.metric (pc z) ASDDomains.coefficientBasis
              (actualOriginalCoverTensorReturnAt S hGeom s z 2 (coord2.symm (J2 y z.val)))) ∧
        (∀ y : TY, (fun x => tIn y (back x)) =ᵐ[flat]
          fun x => chi x •
            (actualScalarTargetEncode (coord0.symm (J0 y x)) +
              actualAffineTwoTargetEncode L (coord2.symm (J2 y x)))) ∧
        (∀ y : TY, ∀ᵐ z ∂(volume : Measure PeriodicBodyTorus),
          chart z ∉ Q → tIn y z = 0) ∧
        ∀ (j : ℤ) (D : V ≃ₗᵢ[ℝ] V)
          (rho : ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)
          (rho0 : Coordinates 0 ≃ₗᵢ[ℝ] Coordinates 0)
          (rho2 : Coordinates 2 ≃ₗᵢ[ℝ] Coordinates 2),
          (∀ x, D x = ASDAdjoint.deckCoordinates ν j x) →
          (∀ a, rho a = C.isotropy j a) →
          (∀ T : Tensor 0, rho0 (coord0 T) = coord0
            (rho.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
              (T.compContinuousLinearMap (fun _ =>
                D.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
          (∀ T : Tensor 2, rho2 (coord2 T) = coord2
            (rho.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
              (T.compContinuousLinearMap (fun _ =>
                D.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
          MeasurePreserving (D.symm : V → V) flat flat →
          ∀ y : TY,
            ((fun x => rho0 (J0 y (D.symm x))) =ᵐ[flat] fun x => J0 y x) ∧
            ((fun x => rho2 (J2 y (D.symm x))) =ᵐ[flat] fun x => J2 y x) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro TY hTY s x0 L hJac hMap Q hQ hQU hInv hBox chi hChi hChiSupport coord0 coord2
  intro C Z pc flat rho cover chart back
  let X0 := originalNativeSobolevSubmodule S 0 0
  let X2 := originalNativeSobolevSubmodule S 2 0
  have hX0 := originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 0 0
  have hX2 := originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 2 0
  let Y0 : TY →L[ℝ] X0 :=
    ((actualOriginalTargetScalarJetProjection S 1).comp TY.subtypeL).codRestrict X0 (fun y => by
      change (WithLp.ofLp y.val).1 ∈ (X0 : Set _)
      rw [hX0]
      apply actual_original_target_scalar_jet_mem_sobolev_set S 1 y.val
      rw [←hTY]
      exact y.property)
  let Y2 : TY →L[ℝ] X2 :=
    ((actualOriginalTargetTwoFormJetProjection S 1).comp TY.subtypeL).codRestrict X2 (fun y => by
      change (WithLp.ofLp y.val).2 ∈ (X2 : Set _)
      rw [hX2]
      apply actual_original_target_two_form_jet_mem_sobolev_set S 1 y.val
      rw [←hTY]
      exact y.property)
  obtain ⟨R0,hCore0,hZero0⟩ := same_native_tensor_has_the_actual_flat_full_cover_zero_read
    S hGeom hP s 0 0 Q hQ hQU hInv coord0
  obtain ⟨R2,hCore2,hZero2⟩ := same_native_tensor_has_the_actual_flat_full_cover_zero_read
    S hGeom hP s 2 0 Q hQ hQU hInv coord2
  let J0 := R0.comp Y0
  let J2 := R2.comp Y2
  let E0 := actualScalarTargetEncode.comp coord0.symm.toContinuousLinearMap
  let E2 := (actualAffineTwoTargetEncode L).comp coord2.symm.toContinuousLinearMap
  let F : TY →L[ℝ] Lp BodyValue 2 flat :=
    (E0.compLpL 2 flat).comp J0 + (E2.compLpL 2 flat).comp J2
  have hF (y : TY) : (fun x => F y x) =ᵐ[flat]
      fun x => actualScalarTargetEncode (coord0.symm (J0 y x)) +
        actualAffineTwoTargetEncode L (coord2.symm (J2 y x)) := by
    filter_upwards [Lp.coeFn_add (E0.compLpL 2 flat (J0 y)) (E2.compLpL 2 flat (J2 y)),
      E0.coeFn_compLpL (J0 y),E2.coeFn_compLpL (J2 y)] with x hs h0 h2
    change (E0.compLpL 2 flat (J0 y) + E2.compLpL 2 flat (J2 y)) x = _
    rw [hs]
    simp only [Pi.add_apply]
    rw [h0,h2]
    rfl
  have hChiCompact : HasCompactSupport chi := hQ.of_isClosed_subset (isClosed_tsupport chi) hChiSupport
  let M := compactScalarL2 (F := BodyValue) flat chi hChi.continuous hChiCompact
  obtain ⟨hEmb,hMP,hLeft,hRight,read,ret,hRead,hRet,hRetNorm,hReadNorm,hReadRet,hRetRead⟩ :=
    OriginalASDScalarSameAffineHaarChartReadsAndReturnsItsPhysicalL2.the_same_affine_physical_Haar_chart_has_its_exact_measured_read_and_return
      BodyValue x0 L hJac hMap Q hQ hBox
  let tIn := ret.comp (M.comp F)
  refine ⟨J0,J2,tIn,?_,?_,?_,?_,?_⟩
  · intro y
    exact hZero0 (Y0 y)
  · intro y
    exact hZero2 (Y2 y)
  · intro y
    have hBack : read (tIn y) = M (F y) :=
      congrArg (fun A : Lp BodyValue 2 flat →L[ℝ] Lp BodyValue 2 flat => A (M (F y))) hReadRet
    filter_upwards [hRead (tIn y),compactScalarL2_value flat chi hChi.continuous hChiCompact (F y),hF y]
      with x hr hm hf
    calc
      tIn y (back x) = read (tIn y) x := hr.symm
      _ = M (F y) x := congrArg (fun f : Lp BodyValue 2 flat => f x) hBack
      _ = _ := by rw [hm,hf]
  · intro y
    have hr : (fun z => tIn y z) =ᵐ[(volume : Measure PeriodicBodyTorus)]
        (chart ⁻¹' Q).indicator (fun z => M (F y) (chart z)) := hRet (M (F y))
    filter_upwards [hr] with z hz
    intro hq
    rw [hz]
    exact Set.indicator_of_notMem hq _
  · intro j D rho rho0 rho2 hD hRho hAction0 hAction2 hMP y
    constructor
    · exact same_original_completed_full_axis_read_retains_its_actual_tensor_deck_equivariance
        S s 0 0 Q hQ.measurableSet hQU X0 hX0 coord0 R0
        (fun a x hx => by
          have heq : x = (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference.val.val S.nativeAdjoint 0 0 a : X0) := Subtype.ext hx
          rw [heq]
          exact hCore0 a)
        j D rho rho0 hD hRho hAction0 hMP (Y0 y)
    · exact same_original_completed_full_axis_read_retains_its_actual_tensor_deck_equivariance
        S s 2 0 Q hQ.measurableSet hQU X2 hX2 coord2 R2
        (fun a x hx => by
          have heq : x = (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference.val.val S.nativeAdjoint 2 0 a : X2) := Subtype.ext hx
          rw [heq]
          exact hCore2 a)
        j D rho rho2 hD hRho hAction2 hMP (Y2 y)

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAffineTargetDeckRead

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualAffineTargetDeckRead.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualAxisTargetRoundtrip.lean -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn
open OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
open OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open OriginalASDRegularSourcePRO002HigherNativeTarget
open OriginalASDRegularSourcePRO002HigherNativeFrame
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open OriginalASDMeasuredPRO002ActualSignedTargetTensors
open OriginalASDMeasuredPRO002ActualSignedTargetNativeFiber
open OriginalASDMeasuredPRO002ActualNativeDeckProjection
open OriginalASDMeasuredPRO002ActualAffineTargetRead
open OriginalASDMeasuredPRO002ActualAffineTargetDeckRead
open OriginalASDMeasuredPRO002ActualTargetFiberInverse
open OriginalASDMeasuredPRO002ActualAxisTargetFiber
open OriginalASDMeasuredPRO002FiniteDeckFirstReads
open scoped Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 160000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisTargetRoundtrip
universe u
abbrev V := Model 4

/-- Actual completed coordinate equivariance identifies the original native
value at each lift of the same physical point. No equivalence of the weighted
cover measure with flat measure is used. -/
theorem same_actual_equivariant_cover_coordinate_returns_the_identical_orbit_value
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk) (p : ℕ),
      let C := S.atlas.charts s
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint nu C.chart z
      let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin p => V) ASDAdjoint.AdjointModel
      let A := EuclideanSpace ℝ
        (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p)
      ∀ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) ×
          (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))),
        (∀ h : Gamma, ∃ j : ℤ,
          (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates nu j x) ∧
          (∀ a : ASDAdjoint.AdjointModel, h.val.2 a = C.isotropy j a)) →
      ∀ (hMaps : ∀ h : Gamma, MapsTo (h.val.1.symm : V → V) Z Z)
        (coord : Fc ≃L[ℝ] A) (R : Gamma →* (A ≃ₗᵢ[ℝ] A)),
        (∀ (h : Gamma) (T : Fc), R h (coord T) = coord
          (h.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
            (T.compContinuousLinearMap (fun _ =>
              h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
      ∀ (values : V → A) (z : Z),
        (∀ h : Gamma, R h (values (h.val.1.symm z.val)) = values z.val) →
        let before := fun h : Gamma => (⟨h.val.1.symm z.val,hMaps h z.property⟩ : Z)
        ∀ h : Gamma,
          CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
            (pc (before h)) ASDDomains.coefficientBasis
            (actualOriginalCoverTensorReturnAt S hGeom s (before h) p
              (coord.symm (values (h.val.1.symm z.val)))) =
          CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
            (pc z) ASDDomains.coefficientBasis
            (actualOriginalCoverTensorReturnAt S hGeom s z p (coord.symm (values z.val))) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s p C Z pc Fc A Gamma hActual hMaps coord R hAction values z hEq before h
  obtain ⟨j,hD,hR⟩ := hActual h
  have hDeck : z.val = ASDAdjoint.deckCoordinates nu j (before h).val := by
    rw [←hD]
    exact (h.val.1.apply_symm_apply z.val).symm
  have hBase : pc z = pc (before h) := by
    apply Subtype.ext
    change ASDGeometry.uniformizingMap S.completion nu C.chart z.val =
      ASDGeometry.uniformizingMap S.completion nu C.chart (before h).val
    rw [hDeck,C.deck_base j (before h).val (before h).property.1]
  have hFiber : h.val.2 = C.isotropy j := LinearIsometryEquiv.ext hR
  have hInput :
      (C.isotropy j).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
        ((coord.symm (values (h.val.1.symm z.val))).compContinuousLinearMap
          (fun _ => h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)) =
        coord.symm (values z.val) := by
    apply coord.injective
    rw [←hFiber,←hAction,coord.apply_symm_apply,coord.apply_symm_apply,hEq h]
  have hNative := same_literal_tensor_deck_action_returns_the_identical_native_zero_value
    S hGeom s p j (before h) z hDeck hBase h.val.1 hD
    (coord.symm (values (h.val.1.symm z.val)))
  dsimp only at hNative
  rw [hInput] at hNative
  exact hNative.symm

/-- The actual signed target restoration and the retained plateau recover
both original target coordinate fields after the same finite deck average.
Self-duality is required only at the one original physical point: actual deck
naturality transports that membership to every term of the finite average. -/
theorem same_actual_signed_target_plateau_recovers_the_given_equivariant_rows
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk) (L : V ≃L[ℝ] V),
      let C := S.atlas.charts s
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint nu C.chart z
      let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
      let g := fun x : V => affineCoverGram (CovariantSobolev.metricGram gc x) L
      let A0 := EuclideanSpace ℝ
        (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 0)
      let A2 := EuclideanSpace ℝ
        (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 2)
    ∀ (epsilon : ℝ) (chi eta : V → ℝ),
      (∀ z : Z, eta z.val ≠ 0 → (g z.val).PosDef) →
      (∀ z : Z, eta z.val ≠ 0 →
        (actualSignedTargetCrossBlock (g z.val) epsilon).det ≠ 0) →
      (∀ z : Z, eta z.val ≠ 0 →
        (if 0 < ASDGeometry.orientationForm S.completion (pc z)
          (fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z
            (L (EuclideanSpace.single i (1 : ℝ)))) then (1 : ℝ) else -1) = epsilon) →
    ∀ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) ×
      (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) [Fintype Gamma],
      (∀ h : Gamma, ∃ j : ℤ,
        (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates nu j x) ∧
        (∀ a : ASDAdjoint.AdjointModel, h.val.2 a = C.isotropy j a)) →
    ∀ (coord0 : ScalarTensor ≃L[ℝ] A0) (coord2 : TwoTensor ≃L[ℝ] A2)
      (R0 : Gamma →* (A0 ≃ₗᵢ[ℝ] A0)) (R2 : Gamma →* (A2 ≃ₗᵢ[ℝ] A2)),
      (∀ (h : Gamma) (T : ScalarTensor), R0 h (coord0 T) = coord0
        (h.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (T.compContinuousLinearMap (fun _ =>
            h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
      (∀ (h : Gamma) (T : TwoTensor), R2 h (coord2 T) = coord2
        (h.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (T.compContinuousLinearMap (fun _ =>
            h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
      let D := (MonoidHom.fst (V ≃ₗᵢ[ℝ] V)
        (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)).comp Gamma.subtype
      let matrix0 := fun x : V => eta x •
        ((coord0.toContinuousLinearMap.comp (actualTargetAffineScalar L)).comp
          (actualSignedTargetRestore (g x) epsilon))
      let matrix2 := fun x : V => eta x •
        ((coord2.toContinuousLinearMap.comp (actualTargetAffineTwo L)).comp
          (actualSignedTargetRestore (g x) epsilon))
    ∀ (v0 : V → A0) (v2 : V → A2) (z : Z),
      (∀ h : Gamma, R0 h (v0 (h.val.1.symm z.val)) = v0 z.val) →
      (∀ h : Gamma, R2 h (v2 (h.val.1.symm z.val)) = v2 z.val) →
      (∀ h : Gamma, eta (h.val.1.symm z.val) * chi (h.val.1.symm z.val) = chi z.val) →
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
        (pc z) ASDDomains.coefficientBasis
        (actualOriginalCoverTensorReturnAt S hGeom s z 2 (coord2.symm (v2 z.val))) ∈
          nativeSelfDualValues S (pc z) →
      let input := fun x : V => chi x •
        (actualScalarTargetEncode (coord0.symm (v0 x)) +
          actualAffineTwoTargetEncode L (coord2.symm (v2 x)))
      deckSmoothAverage D R0 (fun x => matrix0 x (input x)) z.val = chi z.val • v0 z.val ∧
        deckSmoothAverage D R2 (fun x => matrix2 x (input x)) z.val = chi z.val • v2 z.val := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s L C Z pc gc g A0 A2 epsilon chi eta hPos hDet hOrientation
    Gamma _ hActual coord0 coord2 R0 R2 hAction0 hAction2 D matrix0 matrix2
    v0 v2 z hEq0 hEq2 hPlateau hNative input
  have hMaps (h : Gamma) : MapsTo (h.val.1.symm : V → V) Z Z := by
    obtain ⟨j,hD,_⟩ := hActual (h⁻¹)
    intro x hx
    change h.val.1.symm x ∈ Z
    rw [show h.val.1.symm x = ASDAdjoint.deckCoordinates nu j x from hD x]
    refine ⟨C.deck_source j x hx.1,?_⟩
    rw [C.deck_base j x hx.1]
    exact hx.2
  let before := fun h : Gamma => (⟨h.val.1.symm z.val,hMaps h z.property⟩ : Z)
  have hBase (h : Gamma) : pc (before h) = pc z := by
    obtain ⟨j,hD,_⟩ := hActual (h⁻¹)
    apply Subtype.ext
    change ASDGeometry.uniformizingMap S.completion nu C.chart (h.val.1.symm z.val) =
      ASDGeometry.uniformizingMap S.completion nu C.chart z.val
    rw [show h.val.1.symm z.val = ASDAdjoint.deckCoordinates nu j z.val from hD z.val,
      C.deck_base j z.val z.property.1]
  have hNativeBefore (h : Gamma) :
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
        (pc (before h)) ASDDomains.coefficientBasis
        (actualOriginalCoverTensorReturnAt S hGeom s (before h) 2
          (coord2.symm (v2 (h.val.1.symm z.val)))) ∈ nativeSelfDualValues S (pc (before h)) := by
    rw [same_actual_equivariant_cover_coordinate_returns_the_identical_orbit_value
      S hGeom s 2 Gamma hActual hMaps coord2 R2 hAction2 v2 z hEq2 h,hBase h]
    exact hNative
  have hEach (h : Gamma) :
      matrix0 (h.val.1.symm z.val) (input (h.val.1.symm z.val)) =
        chi z.val • v0 (h.val.1.symm z.val) ∧
      matrix2 (h.val.1.symm z.val) (input (h.val.1.symm z.val)) =
        chi z.val • v2 (h.val.1.symm z.val) := by
    let w := before h
    by_cases he : eta w.val = 0
    · have he' : eta (h.val.1.symm z.val) = 0 := he
      have hc : chi z.val = 0 := by
        exact (hPlateau h).symm.trans (by rw [he',zero_mul])
      constructor <;>
        simp only [matrix0,matrix2,ContinuousLinearMap.smul_apply,he',zero_smul,hc]
    · let epsw : ℝ := if 0 < ASDGeometry.orientationForm S.completion (pc w)
          (fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart w
            (L (EuclideanSpace.single i (1 : ℝ)))) then 1 else -1
      have hSign : epsw = epsilon := hOrientation w he
      have hDet' : (actualSignedTargetCrossBlock (g w.val) epsw).det ≠ 0 := by
        rw [hSign]
        exact hDet w he
      have hInverse := same_native_selfdual_rows_are_recovered_by_their_actual_affine_target_read
        S hGeom s w L (hPos w he) hDet'
        (coord0.symm (v0 w.val)) (coord2.symm (v2 w.val)) (hNativeBefore h)
      change actualTargetAffineScalar L
          (actualSignedTargetRestore (g w.val) epsw
            (actualScalarTargetEncode (coord0.symm (v0 w.val)) +
              actualAffineTwoTargetEncode L (coord2.symm (v2 w.val)))) = coord0.symm (v0 w.val) ∧
        actualTargetAffineTwo L
          (actualSignedTargetRestore (g w.val) epsw
            (actualScalarTargetEncode (coord0.symm (v0 w.val)) +
              actualAffineTwoTargetEncode L (coord2.symm (v2 w.val)))) = coord2.symm (v2 w.val) at hInverse
      rw [hSign] at hInverse
      constructor
      · change eta w.val • coord0 (actualTargetAffineScalar L
          (actualSignedTargetRestore (g w.val) epsilon
            (chi w.val • (actualScalarTargetEncode (coord0.symm (v0 w.val)) +
              actualAffineTwoTargetEncode L (coord2.symm (v2 w.val)))))) = _
        rw [map_smul,map_smul,hInverse.1,map_smul,coord0.apply_symm_apply,smul_smul,hPlateau h]
      · change eta w.val • coord2 (actualTargetAffineTwo L
          (actualSignedTargetRestore (g w.val) epsilon
            (chi w.val • (actualScalarTargetEncode (coord0.symm (v0 w.val)) +
              actualAffineTwoTargetEncode L (coord2.symm (v2 w.val)))))) = _
        rw [map_smul,map_smul,hInverse.2,map_smul,coord2.apply_symm_apply,smul_smul,hPlateau h]
  have hCard : (Fintype.card Gamma : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor
  · change (Fintype.card Gamma : ℝ)⁻¹ •
      ∑ h : Gamma, R0 h (matrix0 (h.val.1.symm z.val) (input (h.val.1.symm z.val))) = _
    have hTerm (h : Gamma) : R0 h (matrix0 (h.val.1.symm z.val)
        (input (h.val.1.symm z.val))) = chi z.val • v0 z.val := by
      rw [(hEach h).1,map_smul,hEq0 h]
    simp only [hTerm,Finset.sum_const,Finset.card_univ]
    rw [←Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ hCard,one_smul]
  · change (Fintype.card Gamma : ℝ)⁻¹ •
      ∑ h : Gamma, R2 h (matrix2 (h.val.1.symm z.val) (input (h.val.1.symm z.val))) = _
    have hTerm (h : Gamma) : R2 h (matrix2 (h.val.1.symm z.val)
        (input (h.val.1.symm z.val))) = chi z.val • v2 z.val := by
      rw [(hEach h).2,map_smul,hEq2 h]
    simp only [hTerm,Finset.sum_const,Finset.card_univ]
    rw [←Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ hCard,one_smul]

/-- The original target reader and the actual signed averaged return give
literal cutoff zero rows on the retained cover. The same completed reads,
finite deck action, physical sign and original target carrier are used on
both sides. -/
theorem same_actual_target_forward_and_return_have_the_original_cover_cutoff_rows
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
      (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1 →
    ∀ (s : Completion.Surface disk) (x0 : V) (L : V ≃L[ℝ] V) (Q : Set V),
      IsCompact Q → Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart →
      (∀ (j : ℤ) (x : V), x ∈ Q → ASDAdjoint.deckCoordinates nu j x ∈ Q) →
      let C := S.atlas.charts s
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint nu C.chart z
      let flat := (volume : Measure V).restrict Q
      let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s)
      let cover := (Measure.comap (Subtype.val : Z → V)
        ((volume : Measure V).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
          (Subtype.val ⁻¹' Q)
      let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
      let g := fun x : V => affineCoverGram (CovariantSobolev.metricGram gc x) L
      let A0 := EuclideanSpace ℝ
        (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 0)
      let A2 := EuclideanSpace ℝ
        (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 2)
      let back := fun x : V => physicalToTorus (L.symm (x-x0))
    ∀ (epsilon : ℝ) (chi eta : V → ℝ),
      (∀ z : Z, eta z.val ≠ 0 → (g z.val).PosDef) →
      (∀ z : Z, eta z.val ≠ 0 →
        (actualSignedTargetCrossBlock (g z.val) epsilon).det ≠ 0) →
      (∀ z : Z, eta z.val ≠ 0 →
        (if 0 < ASDGeometry.orientationForm S.completion (pc z)
          (fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z
            (L (EuclideanSpace.single i (1 : ℝ)))) then (1 : ℝ) else -1) = epsilon) →
    ∀ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) ×
      (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) [Fintype Gamma],
      (∀ h : Gamma, ∃ j : ℤ,
        (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates nu j x) ∧
        (∀ a : ASDAdjoint.AdjointModel, h.val.2 a = C.isotropy j a)) →
    ∀ (coord0 : ScalarTensor ≃L[ℝ] A0) (coord2 : TwoTensor ≃L[ℝ] A2)
      (D0 : Gamma →* (A0 ≃ₗᵢ[ℝ] A0)) (D2 : Gamma →* (A2 ≃ₗᵢ[ℝ] A2)),
      (∀ (h : Gamma) (T : ScalarTensor), D0 h (coord0 T) = coord0
        (h.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (T.compContinuousLinearMap (fun _ =>
            h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
      (∀ (h : Gamma) (T : TwoTensor), D2 h (coord2 T) = coord2
        (h.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (T.compContinuousLinearMap (fun _ =>
            h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
      (∀ h : Gamma, MapsTo (h.val.1.symm : V → V) Q Q) →
      (∀ h : Gamma, MeasurePreserving (h.val.1.symm : V → V) flat flat) →
      (∀ (h : Gamma) (x : V), x ∈ Q → chi (h.val.1.symm x) = chi x) →
      (∀ x ∈ Q, eta x * chi x = chi x) →
      let D := (MonoidHom.fst (V ≃ₗᵢ[ℝ] V)
        (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)).comp Gamma.subtype
      let matrix0 := fun x : V => eta x •
        ((coord0.toContinuousLinearMap.comp (actualTargetAffineScalar L)).comp
          (actualSignedTargetRestore (g x) epsilon))
      let matrix2 := fun x : V => eta x •
        ((coord2.toContinuousLinearMap.comp (actualTargetAffineTwo L)).comp
          (actualSignedTargetRestore (g x) epsilon))
    ∀ (F0 : TY →L[ℝ] Lp A0 2 flat) (F2 : TY →L[ℝ] Lp A2 2 flat)
      (T : TY →L[ℝ] PeriodicBodyL2)
      (J0 : PeriodicBodyL2 →L[ℝ] Lp A0 2 flat)
      (J2 : PeriodicBodyL2 →L[ℝ] Lp A2 2 flat),
      (∀ y : TY, (fun z : Z => (WithLp.ofLp y.val).1 0 (pc z)) =ᵐ[cover]
        fun z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 0 (coord0.symm (F0 y z.val)))) →
      (∀ y : TY, (fun z : Z => (WithLp.ofLp y.val).2 0 (pc z)) =ᵐ[cover]
        fun z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 2 (coord2.symm (F2 y z.val)))) →
      (∀ y : TY, (fun x => T y (back x)) =ᵐ[flat] fun x => chi x •
        (actualScalarTargetEncode (coord0.symm (F0 y x)) +
          actualAffineTwoTargetEncode L (coord2.symm (F2 y x)))) →
      (∀ (h : Gamma) (y : TY),
        ((fun x => D0 h (F0 y (h.val.1.symm x))) =ᵐ[flat] fun x => F0 y x) ∧
        ((fun x => D2 h (F2 y (h.val.1.symm x))) =ᵐ[flat] fun x => F2 y x)) →
      (∀ u, (fun x => J0 u x) =ᵐ[flat]
        deckSmoothAverage D D0 (fun x => matrix0 x (u (back x)))) →
      (∀ u, (fun x => J2 u x) =ᵐ[flat]
        deckSmoothAverage D D2 (fun x => matrix2 x (u (back x)))) →
      ∀ y : TY,
        ((fun z : Z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 0 (coord0.symm (J0 (T y) z.val))))
          =ᵐ[cover] fun z => chi z.val • (WithLp.ofLp y.val).1 0 (pc z)) ∧
        ((fun z : Z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 2 (coord2.symm (J2 (T y) z.val))))
          =ᵐ[cover] fun z => chi z.val • (WithLp.ofLp y.val).2 0 (pc z)) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro TY hTY s x0 L Q hQ hQU hInv C Z pc flat rho cover gc g A0 A2 back
    epsilon chi eta hPos hDet hOrientation Gamma _ hActual coord0 coord2 D0 D2
    hAction0 hAction2 hMaps hMP hChiInv hPlateau D matrix0 matrix2
    F0 F2 T J0 J2 hF0 hF2 hT hEq hJ0 hJ2 y
  have hSat := same_actual_deck_invariant_cover_support_is_saturated S s Q hQU hInv
  obtain ⟨_,hCover,hSub⟩ :=
    same_saturated_actual_cover_support_supplies_the_exact_restricted_measure_maps
      S hGeom hP s Q hQ hQU hSat
  have hy : y.val ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint 1 := by
    rw [←hTY]
    exact y.property
  have hSelf := original_low_target_has_same_selfdual_zero_row S y.val hy
  have hTOrbit := ae_all_iff.mpr (fun h : Gamma =>
    (hMP h).quasiMeasurePreserving.ae (hT y))
  have hEqOrbit := ae_all_iff.mpr (fun h : Gamma => (hEq h y).1.and (hEq h y).2)
  obtain ⟨ret0,hRet0⟩ := same_cover_coordinates_have_the_actual_pointwise_native_zero_return
    S hGeom s 0 coord0
  obtain ⟨ret2,hRet2⟩ := same_cover_coordinates_have_the_actual_pointwise_native_zero_return
    S hGeom s 2 coord2
  have hBoth : ∀ᵐ z ∂cover,
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric (pc z) ASDDomains.coefficientBasis
        (actualOriginalCoverTensorReturnAt S hGeom s z 0 (coord0.symm (J0 (T y) z.val))) =
          chi z.val • (WithLp.ofLp y.val).1 0 (pc z) ∧
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric (pc z) ASDDomains.coefficientBasis
        (actualOriginalCoverTensorReturnAt S hGeom s z 2 (coord2.symm (J2 (T y) z.val))) =
          chi z.val • (WithLp.ofLp y.val).2 0 (pc z) := by
    filter_upwards [hF0 y,hF2 y,hCover.ae hSelf,hSub.ae (hJ0 (T y)),hSub.ae (hJ2 (T y)),
      hSub.ae hTOrbit,hSub.ae hEqOrbit,hSub.ae (ae_restrict_mem hQ.measurableSet)]
      with z hf0 hf2 hs hj0 hj2 ht he hzQ
    have hn : CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric (pc z) ASDDomains.coefficientBasis
        (actualOriginalCoverTensorReturnAt S hGeom s z 2 (coord2.symm (F2 y z.val))) ∈
          nativeSelfDualValues S (pc z) := by
      have hValue : (WithLp.ofLp y.val).2 0 (pc z) =
          CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric (pc z) ASDDomains.coefficientBasis
            (actualOriginalCoverTensorReturnAt S hGeom s z 2 (coord2.symm (F2 y z.val))) := hf2
      exact hValue ▸ hs
    have hPl (h : Gamma) : eta (h.val.1.symm z.val) * chi (h.val.1.symm z.val) = chi z.val :=
      (hPlateau _ (hMaps h hzQ)).trans (hChiInv h z.val hzQ)
    have hPoint := same_actual_signed_target_plateau_recovers_the_given_equivariant_rows
      S hGeom s L epsilon chi eta hPos hDet hOrientation Gamma hActual coord0 coord2 D0 D2
      hAction0 hAction2 (F0 y) (F2 y) z (fun h => (he h).1) (fun h => (he h).2) hPl hn
    have hAvg0 : J0 (T y) z.val = chi z.val • F0 y z.val := by
      rw [hj0]
      refine Eq.trans ?_ hPoint.1
      change (Fintype.card Gamma : ℝ)⁻¹ •
          ∑ h : Gamma, D0 h (matrix0 (h.val.1.symm z.val) (T y (back (h.val.1.symm z.val)))) =
        (Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma, D0 h
          (matrix0 (h.val.1.symm z.val)
            (chi (h.val.1.symm z.val) •
              (actualScalarTargetEncode (coord0.symm (F0 y (h.val.1.symm z.val))) +
                actualAffineTwoTargetEncode L (coord2.symm (F2 y (h.val.1.symm z.val))))))
      apply congrArg ((Fintype.card Gamma : ℝ)⁻¹ • ·)
      apply Finset.sum_congr rfl
      intro h _
      rw [ht h]
    have hAvg2 : J2 (T y) z.val = chi z.val • F2 y z.val := by
      rw [hj2]
      refine Eq.trans ?_ hPoint.2
      change (Fintype.card Gamma : ℝ)⁻¹ •
          ∑ h : Gamma, D2 h (matrix2 (h.val.1.symm z.val) (T y (back (h.val.1.symm z.val)))) =
        (Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma, D2 h
          (matrix2 (h.val.1.symm z.val)
            (chi (h.val.1.symm z.val) •
              (actualScalarTargetEncode (coord0.symm (F0 y (h.val.1.symm z.val))) +
                actualAffineTwoTargetEncode L (coord2.symm (F2 y (h.val.1.symm z.val))))))
      apply congrArg ((Fintype.card Gamma : ℝ)⁻¹ • ·)
      apply Finset.sum_congr rfl
      intro h _
      rw [ht h]
    constructor
    · rw [←hRet0,hAvg0,map_smul,hRet0]
      exact congrArg (fun v => chi z.val • v) hf0.symm
    · rw [←hRet2,hAvg2,map_smul,hRet2]
      exact congrArg (fun v => chi z.val • v) hf2.symm
  exact ⟨hBoth.mono fun _ h => h.1,hBoth.mono fun _ h => h.2⟩

/-- Literal cover rows and the actual physical support identify the given
bounded target roundtrip with the given original cutoff on all target vectors.
There is no new target realization or finite-cover choice in this equality. -/
theorem same_literal_native_target_cover_rows_identify_the_given_bounded_cutoff
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (s : Completion.Surface disk) (Q : Set V),
      IsCompact Q → Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart →
      (∀ (j : ℤ) (x : V), x ∈ Q → ASDAdjoint.deckCoordinates nu j x ∈ Q) →
      let C := S.atlas.charts s
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint nu C.chart z
      let phi := ASDGeometry.uniformizingMap S.completion nu C.chart
      let Phys : Set (ASDGeometry.Complement S.completion) := Subtype.val ⁻¹' (phi '' Q)
      let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s)
      let cover := (Measure.comap (Subtype.val : Z → V)
        ((volume : Measure V).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
          (Subtype.val ⁻¹' Q)
    ∀ (chi : V → ℝ) (chiPhys : ASDGeometry.Complement S.completion → ℝ),
      (∀ z : Z, chi z.val = chiPhys (pc z)) →
      (∀ q, q ∉ Phys → chiPhys q = 0) →
    ∀ (T : TY →L[ℝ] PeriodicBodyL2) (N : PeriodicBodyL2 →L[ℝ] TY) (M : TY →L[ℝ] TY),
      (∀ y : TY,
        ((fun z : Z => (WithLp.ofLp (N (T y)).val).1 0 (pc z)) =ᵐ[cover]
          fun z => chi z.val • (WithLp.ofLp y.val).1 0 (pc z)) ∧
        ((fun z : Z => (WithLp.ofLp (N (T y)).val).2 0 (pc z)) =ᵐ[cover]
          fun z => chi z.val • (WithLp.ofLp y.val).2 0 (pc z))) →
      (∀ u, ∀ᵐ q ∂S.measure, q ∉ Phys →
        (WithLp.ofLp (N u).val).1 0 q = 0 ∧ (WithLp.ofLp (N u).val).2 0 q = 0) →
      (∀ y : TY, ∀ᵐ q ∂S.measure,
        (WithLp.ofLp (M y).val).1 0 q = chiPhys q • (WithLp.ofLp y.val).1 0 q ∧
        (WithLp.ofLp (M y).val).2 0 q = chiPhys q • (WithLp.ofLp y.val).2 0 q) →
      N.comp T = M := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro TY s Q hQ hQU hInv C Z pc phi Phys rho cover chi chiPhys hChi hChiOutside
    T N M hInside hOutside hM
  have hSat := same_actual_deck_invariant_cover_support_is_saturated S s Q hQU hInv
  obtain ⟨_,hCover,_⟩ :=
    same_saturated_actual_cover_support_supplies_the_exact_restricted_measure_maps
      S hGeom hP s Q hQ hQU hSat
  apply ContinuousLinearMap.ext
  intro y
  have hZero : (WithLp.ofLp (N (T y)).val).1 0 = (WithLp.ofLp (M y).val).1 0 := by
    apply same_original_zero_reads_on_saturated_cover_and_complement_are_equal
      S hGeom hP s Q hQ hQU hSat 0
    · filter_upwards [(hInside y).1,hCover.ae (hM y)] with z hn hm
      rw [hn,hm.1,hChi z]
    · filter_upwards [hOutside (T y),hM y] with q hn hm
      intro hq
      rw [(hn hq).1,hm.1,hChiOutside q hq,zero_smul]
  have hTwo : (WithLp.ofLp (N (T y)).val).2 0 = (WithLp.ofLp (M y).val).2 0 := by
    apply same_original_zero_reads_on_saturated_cover_and_complement_are_equal
      S hGeom hP s Q hQ hQU hSat 2
    · filter_upwards [(hInside y).2,hCover.ae (hM y)] with z hn hm
      rw [hn,hm.2,hChi z]
    · filter_upwards [hOutside (T y),hM y] with q hn hm
      intro hq
      rw [(hn hq).2,hm.2,hChiOutside q hq,zero_smul]
  apply Subtype.ext
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · apply (WithLp.equiv 2 _).injective
    funext i
    have hi : i = 0 := by
      apply Fin.ext
      have hBound := i.isLt
      change i.val < 1 at hBound
      omega
    subst i
    exact hZero
  · apply (WithLp.equiv 2 _).injective
    funext i
    have hi : i = 0 := by
      apply Fin.ext
      have hBound := i.isLt
      change i.val < 1 at hBound
      omega
    subst i
    exact hTwo

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisTargetRoundtrip

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualAxisTargetRoundtrip.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualAxisTargetProduct.lean -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn
open OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
open OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open OriginalASDRegularSourcePRO002HigherNativeTarget
open OriginalASDRegularSourcePRO002HigherNativeFrame
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open OriginalASDMeasuredPRO002ActualSignedTargetTensors
open OriginalASDMeasuredPRO002ActualSignedTargetNativeFiber
open OriginalASDMeasuredPRO002ActualNativeDeckProjection
open OriginalASDMeasuredPRO002ActualAffineTargetRead
open OriginalASDMeasuredPRO002ActualAffineTargetDeckRead
open OriginalASDMeasuredPRO002ActualTargetFiberInverse
open OriginalASDMeasuredPRO002ActualAxisTargetFiber
open OriginalASDMeasuredPRO002FiniteDeckFirstReads
open scoped Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 160000

open OriginalASDMeasuredPRO002ActualAxisTargetRoundtrip

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisTargetProduct
universe u
abbrev V := Model 4

/-- The actual signed restoration retains the literal product of the
reader and return cutoffs. The prescribed product is constant on each
actual finite orbit. Self-duality is taken from the same native point. -/
theorem same_actual_signed_target_restoration_keeps_its_literal_cutoff_product
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk) (L : V ≃L[ℝ] V),
      let C := S.atlas.charts s
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint nu C.chart z
      let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
      let g := fun x : V => affineCoverGram (CovariantSobolev.metricGram gc x) L
      let A0 := EuclideanSpace ℝ
        (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 0)
      let A2 := EuclideanSpace ℝ
        (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 2)
    ∀ (epsilon : ℝ) (chi eta sigma : V → ℝ),
      (∀ z : Z, eta z.val ≠ 0 → (g z.val).PosDef) →
      (∀ z : Z, eta z.val ≠ 0 →
        (actualSignedTargetCrossBlock (g z.val) epsilon).det ≠ 0) →
      (∀ z : Z, eta z.val ≠ 0 →
        (if 0 < ASDGeometry.orientationForm S.completion (pc z)
          (fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z
            (L (EuclideanSpace.single i (1 : ℝ)))) then (1 : ℝ) else -1) = epsilon) →
    ∀ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) ×
      (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) [Fintype Gamma],
      (∀ h : Gamma, ∃ j : ℤ,
        (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates nu j x) ∧
        (∀ a : ASDAdjoint.AdjointModel, h.val.2 a = C.isotropy j a)) →
    ∀ (coord0 : ScalarTensor ≃L[ℝ] A0) (coord2 : TwoTensor ≃L[ℝ] A2)
      (R0 : Gamma →* (A0 ≃ₗᵢ[ℝ] A0)) (R2 : Gamma →* (A2 ≃ₗᵢ[ℝ] A2)),
      (∀ (h : Gamma) (T : ScalarTensor), R0 h (coord0 T) = coord0
        (h.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (T.compContinuousLinearMap (fun _ =>
            h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
      (∀ (h : Gamma) (T : TwoTensor), R2 h (coord2 T) = coord2
        (h.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (T.compContinuousLinearMap (fun _ =>
            h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
      let D := (MonoidHom.fst (V ≃ₗᵢ[ℝ] V)
        (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)).comp Gamma.subtype
      let matrix0 := fun x : V => eta x •
        ((coord0.toContinuousLinearMap.comp (actualTargetAffineScalar L)).comp
          (actualSignedTargetRestore (g x) epsilon))
      let matrix2 := fun x : V => eta x •
        ((coord2.toContinuousLinearMap.comp (actualTargetAffineTwo L)).comp
          (actualSignedTargetRestore (g x) epsilon))
    ∀ (v0 : V → A0) (v2 : V → A2) (z : Z),
      (∀ h : Gamma, R0 h (v0 (h.val.1.symm z.val)) = v0 z.val) →
      (∀ h : Gamma, R2 h (v2 (h.val.1.symm z.val)) = v2 z.val) →
      (∀ h : Gamma, eta (h.val.1.symm z.val) * chi (h.val.1.symm z.val) = sigma z.val) →
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
        (pc z) ASDDomains.coefficientBasis
        (actualOriginalCoverTensorReturnAt S hGeom s z 2 (coord2.symm (v2 z.val))) ∈
          nativeSelfDualValues S (pc z) →
      let input := fun x : V => chi x •
        (actualScalarTargetEncode (coord0.symm (v0 x)) +
          actualAffineTwoTargetEncode L (coord2.symm (v2 x)))
      deckSmoothAverage D R0 (fun x => matrix0 x (input x)) z.val = sigma z.val • v0 z.val ∧
        deckSmoothAverage D R2 (fun x => matrix2 x (input x)) z.val = sigma z.val • v2 z.val := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s L C Z pc gc g A0 A2 epsilon chi eta sigma hPos hDet hOrientation
    Gamma _ hActual coord0 coord2 R0 R2 hAction0 hAction2 D matrix0 matrix2
    v0 v2 z hEq0 hEq2 hPlateau hNative input
  have hMaps (h : Gamma) : MapsTo (h.val.1.symm : V → V) Z Z := by
    obtain ⟨j,hD,_⟩ := hActual (h⁻¹)
    intro x hx
    change h.val.1.symm x ∈ Z
    rw [show h.val.1.symm x = ASDAdjoint.deckCoordinates nu j x from hD x]
    refine ⟨C.deck_source j x hx.1,?_⟩
    rw [C.deck_base j x hx.1]
    exact hx.2
  let before := fun h : Gamma => (⟨h.val.1.symm z.val,hMaps h z.property⟩ : Z)
  have hBase (h : Gamma) : pc (before h) = pc z := by
    obtain ⟨j,hD,_⟩ := hActual (h⁻¹)
    apply Subtype.ext
    change ASDGeometry.uniformizingMap S.completion nu C.chart (h.val.1.symm z.val) =
      ASDGeometry.uniformizingMap S.completion nu C.chart z.val
    rw [show h.val.1.symm z.val = ASDAdjoint.deckCoordinates nu j z.val from hD z.val,
      C.deck_base j z.val z.property.1]
  have hNativeBefore (h : Gamma) :
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
        (pc (before h)) ASDDomains.coefficientBasis
        (actualOriginalCoverTensorReturnAt S hGeom s (before h) 2
          (coord2.symm (v2 (h.val.1.symm z.val)))) ∈ nativeSelfDualValues S (pc (before h)) := by
    rw [same_actual_equivariant_cover_coordinate_returns_the_identical_orbit_value
      S hGeom s 2 Gamma hActual hMaps coord2 R2 hAction2 v2 z hEq2 h,hBase h]
    exact hNative
  have hEach (h : Gamma) :
      matrix0 (h.val.1.symm z.val) (input (h.val.1.symm z.val)) =
        sigma z.val • v0 (h.val.1.symm z.val) ∧
      matrix2 (h.val.1.symm z.val) (input (h.val.1.symm z.val)) =
        sigma z.val • v2 (h.val.1.symm z.val) := by
    let w := before h
    by_cases he : eta w.val = 0
    · have he' : eta (h.val.1.symm z.val) = 0 := he
      have hc : sigma z.val = 0 := by
        exact (hPlateau h).symm.trans (by rw [he',zero_mul])
      constructor <;>
        simp only [matrix0,matrix2,ContinuousLinearMap.smul_apply,he',zero_smul,hc]
    · let epsw : ℝ := if 0 < ASDGeometry.orientationForm S.completion (pc w)
          (fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart w
            (L (EuclideanSpace.single i (1 : ℝ)))) then 1 else -1
      have hSign : epsw = epsilon := hOrientation w he
      have hDet' : (actualSignedTargetCrossBlock (g w.val) epsw).det ≠ 0 := by
        rw [hSign]
        exact hDet w he
      have hInverse := same_native_selfdual_rows_are_recovered_by_their_actual_affine_target_read
        S hGeom s w L (hPos w he) hDet'
        (coord0.symm (v0 w.val)) (coord2.symm (v2 w.val)) (hNativeBefore h)
      change actualTargetAffineScalar L
          (actualSignedTargetRestore (g w.val) epsw
            (actualScalarTargetEncode (coord0.symm (v0 w.val)) +
              actualAffineTwoTargetEncode L (coord2.symm (v2 w.val)))) = coord0.symm (v0 w.val) ∧
        actualTargetAffineTwo L
          (actualSignedTargetRestore (g w.val) epsw
            (actualScalarTargetEncode (coord0.symm (v0 w.val)) +
              actualAffineTwoTargetEncode L (coord2.symm (v2 w.val)))) = coord2.symm (v2 w.val) at hInverse
      rw [hSign] at hInverse
      constructor
      · change eta w.val • coord0 (actualTargetAffineScalar L
          (actualSignedTargetRestore (g w.val) epsilon
            (chi w.val • (actualScalarTargetEncode (coord0.symm (v0 w.val)) +
              actualAffineTwoTargetEncode L (coord2.symm (v2 w.val)))))) = _
        rw [map_smul,map_smul,hInverse.1,map_smul,coord0.apply_symm_apply,smul_smul,hPlateau h]
      · change eta w.val • coord2 (actualTargetAffineTwo L
          (actualSignedTargetRestore (g w.val) epsilon
            (chi w.val • (actualScalarTargetEncode (coord0.symm (v0 w.val)) +
              actualAffineTwoTargetEncode L (coord2.symm (v2 w.val)))))) = _
        rw [map_smul,map_smul,hInverse.2,map_smul,coord2.apply_symm_apply,smul_smul,hPlateau h]
  have hCard : (Fintype.card Gamma : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor
  · change (Fintype.card Gamma : ℝ)⁻¹ •
      ∑ h : Gamma, R0 h (matrix0 (h.val.1.symm z.val) (input (h.val.1.symm z.val))) = _
    have hTerm (h : Gamma) : R0 h (matrix0 (h.val.1.symm z.val)
        (input (h.val.1.symm z.val))) = sigma z.val • v0 z.val := by
      rw [(hEach h).1,map_smul,hEq0 h]
    simp only [hTerm,Finset.sum_const,Finset.card_univ]
    rw [←Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ hCard,one_smul]
  · change (Fintype.card Gamma : ℝ)⁻¹ •
      ∑ h : Gamma, R2 h (matrix2 (h.val.1.symm z.val) (input (h.val.1.symm z.val))) = _
    have hTerm (h : Gamma) : R2 h (matrix2 (h.val.1.symm z.val)
        (input (h.val.1.symm z.val))) = sigma z.val • v2 z.val := by
      rw [(hEach h).2,map_smul,hEq2 h]
    simp only [hTerm,Finset.sum_const,Finset.card_univ]
    rw [←Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ hCard,one_smul]

/-- The same native target forward/return gives its exact product cutoff
on both original native target rows. In particular chi = eta and
sigma = eta squared gives the literal plateau-square row needed for both
composition orders with the original inner target cutoff. -/
theorem same_actual_target_forward_and_return_keep_the_original_cover_product_rows
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
      (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1 →
    ∀ (s : Completion.Surface disk) (x0 : V) (L : V ≃L[ℝ] V) (Q : Set V),
      IsCompact Q → Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart →
      (∀ (j : ℤ) (x : V), x ∈ Q → ASDAdjoint.deckCoordinates nu j x ∈ Q) →
      let C := S.atlas.charts s
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint nu C.chart z
      let flat := (volume : Measure V).restrict Q
      let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s)
      let cover := (Measure.comap (Subtype.val : Z → V)
        ((volume : Measure V).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
          (Subtype.val ⁻¹' Q)
      let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
      let g := fun x : V => affineCoverGram (CovariantSobolev.metricGram gc x) L
      let A0 := EuclideanSpace ℝ
        (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 0)
      let A2 := EuclideanSpace ℝ
        (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 2)
      let back := fun x : V => physicalToTorus (L.symm (x-x0))
    ∀ (epsilon : ℝ) (chi eta sigma : V → ℝ),
      (∀ z : Z, eta z.val ≠ 0 → (g z.val).PosDef) →
      (∀ z : Z, eta z.val ≠ 0 →
        (actualSignedTargetCrossBlock (g z.val) epsilon).det ≠ 0) →
      (∀ z : Z, eta z.val ≠ 0 →
        (if 0 < ASDGeometry.orientationForm S.completion (pc z)
          (fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z
            (L (EuclideanSpace.single i (1 : ℝ)))) then (1 : ℝ) else -1) = epsilon) →
    ∀ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) ×
      (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) [Fintype Gamma],
      (∀ h : Gamma, ∃ j : ℤ,
        (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates nu j x) ∧
        (∀ a : ASDAdjoint.AdjointModel, h.val.2 a = C.isotropy j a)) →
    ∀ (coord0 : ScalarTensor ≃L[ℝ] A0) (coord2 : TwoTensor ≃L[ℝ] A2)
      (D0 : Gamma →* (A0 ≃ₗᵢ[ℝ] A0)) (D2 : Gamma →* (A2 ≃ₗᵢ[ℝ] A2)),
      (∀ (h : Gamma) (T : ScalarTensor), D0 h (coord0 T) = coord0
        (h.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (T.compContinuousLinearMap (fun _ =>
            h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
      (∀ (h : Gamma) (T : TwoTensor), D2 h (coord2 T) = coord2
        (h.val.2.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
          (T.compContinuousLinearMap (fun _ =>
            h.val.1.symm.toContinuousLinearEquiv.toContinuousLinearMap)))) →
      (∀ h : Gamma, MapsTo (h.val.1.symm : V → V) Q Q) →
      (∀ h : Gamma, MeasurePreserving (h.val.1.symm : V → V) flat flat) →
      (∀ (h : Gamma) (x : V), x ∈ Q → sigma (h.val.1.symm x) = sigma x) →
      (∀ x ∈ Q, eta x * chi x = sigma x) →
      let D := (MonoidHom.fst (V ≃ₗᵢ[ℝ] V)
        (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)).comp Gamma.subtype
      let matrix0 := fun x : V => eta x •
        ((coord0.toContinuousLinearMap.comp (actualTargetAffineScalar L)).comp
          (actualSignedTargetRestore (g x) epsilon))
      let matrix2 := fun x : V => eta x •
        ((coord2.toContinuousLinearMap.comp (actualTargetAffineTwo L)).comp
          (actualSignedTargetRestore (g x) epsilon))
    ∀ (F0 : TY →L[ℝ] Lp A0 2 flat) (F2 : TY →L[ℝ] Lp A2 2 flat)
      (T : TY →L[ℝ] PeriodicBodyL2)
      (J0 : PeriodicBodyL2 →L[ℝ] Lp A0 2 flat)
      (J2 : PeriodicBodyL2 →L[ℝ] Lp A2 2 flat),
      (∀ y : TY, (fun z : Z => (WithLp.ofLp y.val).1 0 (pc z)) =ᵐ[cover]
        fun z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 0 (coord0.symm (F0 y z.val)))) →
      (∀ y : TY, (fun z : Z => (WithLp.ofLp y.val).2 0 (pc z)) =ᵐ[cover]
        fun z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 2 (coord2.symm (F2 y z.val)))) →
      (∀ y : TY, (fun x => T y (back x)) =ᵐ[flat] fun x => chi x •
        (actualScalarTargetEncode (coord0.symm (F0 y x)) +
          actualAffineTwoTargetEncode L (coord2.symm (F2 y x)))) →
      (∀ (h : Gamma) (y : TY),
        ((fun x => D0 h (F0 y (h.val.1.symm x))) =ᵐ[flat] fun x => F0 y x) ∧
        ((fun x => D2 h (F2 y (h.val.1.symm x))) =ᵐ[flat] fun x => F2 y x)) →
      (∀ u, (fun x => J0 u x) =ᵐ[flat]
        deckSmoothAverage D D0 (fun x => matrix0 x (u (back x)))) →
      (∀ u, (fun x => J2 u x) =ᵐ[flat]
        deckSmoothAverage D D2 (fun x => matrix2 x (u (back x)))) →
      ∀ y : TY,
        ((fun z : Z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 0 (coord0.symm (J0 (T y) z.val))))
          =ᵐ[cover] fun z => sigma z.val • (WithLp.ofLp y.val).1 0 (pc z)) ∧
        ((fun z : Z => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric (pc z) ASDDomains.coefficientBasis
          (actualOriginalCoverTensorReturnAt S hGeom s z 2 (coord2.symm (J2 (T y) z.val))))
          =ᵐ[cover] fun z => sigma z.val • (WithLp.ofLp y.val).2 0 (pc z)) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro TY hTY s x0 L Q hQ hQU hInv C Z pc flat rho cover gc g A0 A2 back
    epsilon chi eta sigma hPos hDet hOrientation Gamma _ hActual coord0 coord2 D0 D2
    hAction0 hAction2 hMaps hMP hSigmaInv hPlateau D matrix0 matrix2
    F0 F2 T J0 J2 hF0 hF2 hT hEq hJ0 hJ2 y
  have hSat := same_actual_deck_invariant_cover_support_is_saturated S s Q hQU hInv
  obtain ⟨_,hCover,hSub⟩ :=
    same_saturated_actual_cover_support_supplies_the_exact_restricted_measure_maps
      S hGeom hP s Q hQ hQU hSat
  have hy : y.val ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint 1 := by
    rw [←hTY]
    exact y.property
  have hSelf := original_low_target_has_same_selfdual_zero_row S y.val hy
  have hTOrbit := ae_all_iff.mpr (fun h : Gamma =>
    (hMP h).quasiMeasurePreserving.ae (hT y))
  have hEqOrbit := ae_all_iff.mpr (fun h : Gamma => (hEq h y).1.and (hEq h y).2)
  obtain ⟨ret0,hRet0⟩ := same_cover_coordinates_have_the_actual_pointwise_native_zero_return
    S hGeom s 0 coord0
  obtain ⟨ret2,hRet2⟩ := same_cover_coordinates_have_the_actual_pointwise_native_zero_return
    S hGeom s 2 coord2
  have hBoth : ∀ᵐ z ∂cover,
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric (pc z) ASDDomains.coefficientBasis
        (actualOriginalCoverTensorReturnAt S hGeom s z 0 (coord0.symm (J0 (T y) z.val))) =
          sigma z.val • (WithLp.ofLp y.val).1 0 (pc z) ∧
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric (pc z) ASDDomains.coefficientBasis
        (actualOriginalCoverTensorReturnAt S hGeom s z 2 (coord2.symm (J2 (T y) z.val))) =
          sigma z.val • (WithLp.ofLp y.val).2 0 (pc z) := by
    filter_upwards [hF0 y,hF2 y,hCover.ae hSelf,hSub.ae (hJ0 (T y)),hSub.ae (hJ2 (T y)),
      hSub.ae hTOrbit,hSub.ae hEqOrbit,hSub.ae (ae_restrict_mem hQ.measurableSet)]
      with z hf0 hf2 hs hj0 hj2 ht he hzQ
    have hn : CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric (pc z) ASDDomains.coefficientBasis
        (actualOriginalCoverTensorReturnAt S hGeom s z 2 (coord2.symm (F2 y z.val))) ∈
          nativeSelfDualValues S (pc z) := by
      have hValue : (WithLp.ofLp y.val).2 0 (pc z) =
          CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric (pc z) ASDDomains.coefficientBasis
            (actualOriginalCoverTensorReturnAt S hGeom s z 2 (coord2.symm (F2 y z.val))) := hf2
      exact hValue ▸ hs
    have hPl (h : Gamma) : eta (h.val.1.symm z.val) * chi (h.val.1.symm z.val) = sigma z.val :=
      (hPlateau _ (hMaps h hzQ)).trans (hSigmaInv h z.val hzQ)
    have hPoint := same_actual_signed_target_restoration_keeps_its_literal_cutoff_product
      S hGeom s L epsilon chi eta sigma hPos hDet hOrientation Gamma hActual coord0 coord2 D0 D2
      hAction0 hAction2 (F0 y) (F2 y) z (fun h => (he h).1) (fun h => (he h).2) hPl hn
    have hAvg0 : J0 (T y) z.val = sigma z.val • F0 y z.val := by
      rw [hj0]
      refine Eq.trans ?_ hPoint.1
      change (Fintype.card Gamma : ℝ)⁻¹ •
          ∑ h : Gamma, D0 h (matrix0 (h.val.1.symm z.val) (T y (back (h.val.1.symm z.val)))) =
        (Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma, D0 h
          (matrix0 (h.val.1.symm z.val)
            (chi (h.val.1.symm z.val) •
              (actualScalarTargetEncode (coord0.symm (F0 y (h.val.1.symm z.val))) +
                actualAffineTwoTargetEncode L (coord2.symm (F2 y (h.val.1.symm z.val))))))
      apply congrArg ((Fintype.card Gamma : ℝ)⁻¹ • ·)
      apply Finset.sum_congr rfl
      intro h _
      rw [ht h]
    have hAvg2 : J2 (T y) z.val = sigma z.val • F2 y z.val := by
      rw [hj2]
      refine Eq.trans ?_ hPoint.2
      change (Fintype.card Gamma : ℝ)⁻¹ •
          ∑ h : Gamma, D2 h (matrix2 (h.val.1.symm z.val) (T y (back (h.val.1.symm z.val)))) =
        (Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma, D2 h
          (matrix2 (h.val.1.symm z.val)
            (chi (h.val.1.symm z.val) •
              (actualScalarTargetEncode (coord0.symm (F0 y (h.val.1.symm z.val))) +
                actualAffineTwoTargetEncode L (coord2.symm (F2 y (h.val.1.symm z.val))))))
      apply congrArg ((Fintype.card Gamma : ℝ)⁻¹ • ·)
      apply Finset.sum_congr rfl
      intro h _
      rw [ht h]
    constructor
    · rw [←hRet0,hAvg0,map_smul,hRet0]
      exact congrArg (fun v => sigma z.val • v) hf0.symm
    · rw [←hRet2,hAvg2,map_smul,hRet2]
      exact congrArg (fun v => sigma z.val • v) hf2.symm
  exact ⟨hBoth.mono fun _ h => h.1,hBoth.mono fun _ h => h.2⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisTargetProduct

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualAxisTargetProduct.lean -/

/- BEGIN exact isolated body OriginalASDMeasuredPRO002ActualAxisTargetBothCompositions.lean -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn
open OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
open OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open OriginalASDRegularSourcePRO002HigherNativeTarget
open OriginalASDRegularSourcePRO002HigherNativeFrame
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open OriginalASDMeasuredPRO002ActualSignedTargetTensors
open OriginalASDMeasuredPRO002ActualSignedTargetNativeFiber
open OriginalASDMeasuredPRO002ActualNativeDeckProjection
open OriginalASDMeasuredPRO002ActualAffineTargetRead
open OriginalASDMeasuredPRO002ActualAffineTargetDeckRead
open OriginalASDMeasuredPRO002ActualTargetFiberInverse
open OriginalASDMeasuredPRO002ActualAxisTargetFiber
open OriginalASDMeasuredPRO002FiniteDeckFirstReads
open scoped Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 160000

open OriginalASDMeasuredPRO002ActualAxisTargetRoundtrip

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisTargetBothCompositions
universe u
abbrev V := Model 4

/-- The literal same plateau-square return row gives both composition
orders required by the original target cutoff. The native target carrier,
reader, return and inner cutoff are supplied once and kept fixed. -/
def SamePlateauSquareCompositionsExpected
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) : Prop :=
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (s : Completion.Surface disk) (Q : Set V),
      IsCompact Q → Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart →
      (∀ (j : ℤ) (x : V), x ∈ Q → ASDAdjoint.deckCoordinates nu j x ∈ Q) →
      let C := S.atlas.charts s
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint nu C.chart z
      let phi := ASDGeometry.uniformizingMap S.completion nu C.chart
      let Phys : Set (ASDGeometry.Complement S.completion) := Subtype.val ⁻¹' (phi '' Q)
      let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s)
      let cover := (Measure.comap (Subtype.val : Z → V)
        ((volume : Measure V).withDensity (fun z => ENNReal.ofReal (rho z)))).restrict
          (Subtype.val ⁻¹' Q)
    ∀ (chi : V → ℝ) (chiPhys : ASDGeometry.Complement S.completion → ℝ),
      (∀ z : Z, chi z.val = chiPhys (pc z)) →
      (∀ q, q ∉ Phys → chiPhys q = 0) →
    ∀ (eta : V → ℝ), (∀ z ∈ Q,eta z * chi z = chi z) →
    ∀ (T : TY →L[ℝ] PeriodicBodyL2) (N : PeriodicBodyL2 →L[ℝ] TY) (M : TY →L[ℝ] TY),
      (∀ y : TY,
        ((fun z : Z => (WithLp.ofLp (N (T y)).val).1 0 (pc z)) =ᵐ[cover]
          fun z => (eta z.val)^2 • (WithLp.ofLp y.val).1 0 (pc z)) ∧
        ((fun z : Z => (WithLp.ofLp (N (T y)).val).2 0 (pc z)) =ᵐ[cover]
          fun z => (eta z.val)^2 • (WithLp.ofLp y.val).2 0 (pc z))) →
      (∀ u,∀ᵐ q ∂S.measure,q ∉ Phys →
        (WithLp.ofLp (N u).val).1 0 q = 0 ∧ (WithLp.ofLp (N u).val).2 0 q = 0) →
      (∀ y : TY,∀ᵐ q ∂S.measure,
        (WithLp.ofLp (M y).val).1 0 q = chiPhys q • (WithLp.ofLp y.val).1 0 q ∧
        (WithLp.ofLp (M y).val).2 0 q = chiPhys q • (WithLp.ofLp y.val).2 0 q) →
      (M.comp N).comp T = M ∧ N.comp (T.comp M) = M

private theorem samePlateauSquareCompositionsProof
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    SamePlateauSquareCompositionsExpected S hGeom hP := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro TY s Q hQ hQU hInv C Z pc phi Phys rho cover chi chiPhys hChi hChiOutside
    eta hPlateau T N M hSquare hOutside hM
  have hSat := same_actual_deck_invariant_cover_support_is_saturated S s Q hQU hInv
  obtain ⟨_,hCover,_⟩ :=
    same_saturated_actual_cover_support_supplies_the_exact_restricted_measure_maps
      S hGeom hP s Q hQ hQU hSat
  have hProduct (z : V) (hz : z ∈ Q) : (eta z)^2 * chi z = chi z := by
    calc
      (eta z)^2 * chi z = eta z * (eta z * chi z) := by ring
      _ = eta z * chi z := congrArg (fun r : ℝ => eta z * r) (hPlateau z hz)
      _ = chi z := hPlateau z hz
  have hLeftRows (y : TY) :
      ((fun z : Z => (WithLp.ofLp (M (N (T y))).val).1 0 (pc z)) =ᵐ[cover]
        fun z => chi z.val • (WithLp.ofLp y.val).1 0 (pc z)) ∧
      ((fun z : Z => (WithLp.ofLp (M (N (T y))).val).2 0 (pc z)) =ᵐ[cover]
        fun z => chi z.val • (WithLp.ofLp y.val).2 0 (pc z)) := by
    have hSquare0 : (fun z : Z => (WithLp.ofLp (N (T y)).val).1 0 (pc z)) =ᵐ[cover]
        fun z => (eta z.val)^2 • (WithLp.ofLp y.val).1 0 (pc z) := (hSquare y).1
    have hSquare2 : (fun z : Z => (WithLp.ofLp (N (T y)).val).2 0 (pc z)) =ᵐ[cover]
        fun z => (eta z.val)^2 • (WithLp.ofLp y.val).2 0 (pc z) := (hSquare y).2
    have hBoth : ∀ᵐ z ∂cover,
        (WithLp.ofLp (M (N (T y))).val).1 0 (pc z) =
          chi z.val • (WithLp.ofLp y.val).1 0 (pc z) ∧
        (WithLp.ofLp (M (N (T y))).val).2 0 (pc z) =
          chi z.val • (WithLp.ofLp y.val).2 0 (pc z) := by
      filter_upwards [hSquare0,hSquare2,hCover.ae (hM (N (T y))),
        ae_restrict_mem (hQ.measurableSet.preimage measurable_subtype_coe)]
        with z hs0 hs2 hm hz
      have hp : chi z.val * (eta z.val)^2 = chi z.val := by
        rw [mul_comm]
        exact hProduct z.val hz
      constructor
      · rw [hm.1,hs0,←hChi z,smul_smul,hp]
      · rw [hm.2,hs2,←hChi z,smul_smul,hp]
    exact ⟨hBoth.mono fun _ h => h.1,hBoth.mono fun _ h => h.2⟩
  have hLeftOutside (u : PeriodicBodyL2) : ∀ᵐ q ∂S.measure,q ∉ Phys →
      (WithLp.ofLp (M (N u)).val).1 0 q = 0 ∧
      (WithLp.ofLp (M (N u)).val).2 0 q = 0 := by
    filter_upwards [hM (N u)] with q hq
    intro hOutsideQ
    rw [hq.1,hq.2,hChiOutside q hOutsideQ,zero_smul,zero_smul]
    exact ⟨rfl,rfl⟩
  have hRightRows (y : TY) :
      ((fun z : Z => (WithLp.ofLp (N (T (M y))).val).1 0 (pc z)) =ᵐ[cover]
        fun z => chi z.val • (WithLp.ofLp y.val).1 0 (pc z)) ∧
      ((fun z : Z => (WithLp.ofLp (N (T (M y))).val).2 0 (pc z)) =ᵐ[cover]
        fun z => chi z.val • (WithLp.ofLp y.val).2 0 (pc z)) := by
    have hSquare0 : (fun z : Z => (WithLp.ofLp (N (T (M y))).val).1 0 (pc z)) =ᵐ[cover]
        fun z => (eta z.val)^2 • (WithLp.ofLp (M y).val).1 0 (pc z) := (hSquare (M y)).1
    have hSquare2 : (fun z : Z => (WithLp.ofLp (N (T (M y))).val).2 0 (pc z)) =ᵐ[cover]
        fun z => (eta z.val)^2 • (WithLp.ofLp (M y).val).2 0 (pc z) := (hSquare (M y)).2
    have hBoth : ∀ᵐ z ∂cover,
        (WithLp.ofLp (N (T (M y))).val).1 0 (pc z) =
          chi z.val • (WithLp.ofLp y.val).1 0 (pc z) ∧
        (WithLp.ofLp (N (T (M y))).val).2 0 (pc z) =
          chi z.val • (WithLp.ofLp y.val).2 0 (pc z) := by
      filter_upwards [hSquare0,hSquare2,hCover.ae (hM y),
        ae_restrict_mem (hQ.measurableSet.preimage measurable_subtype_coe)]
        with z hs0 hs2 hm hz
      constructor
      · rw [hs0,hm.1,←hChi z,smul_smul,hProduct z.val hz]
      · rw [hs2,hm.2,←hChi z,smul_smul,hProduct z.val hz]
    exact ⟨hBoth.mono fun _ h => h.1,hBoth.mono fun _ h => h.2⟩
  constructor
  · exact same_literal_native_target_cover_rows_identify_the_given_bounded_cutoff
      S hGeom hP TY s Q hQ hQU hInv chi chiPhys hChi hChiOutside T (M.comp N) M
      hLeftRows hLeftOutside hM
  · exact same_literal_native_target_cover_rows_identify_the_given_bounded_cutoff
      S hGeom hP TY s Q hQ hQU hInv chi chiPhys hChi hChiOutside (T.comp M) N M
      hRightRows hOutside hM

/-- The original literal plateau-square proposition, with unchanged parameters and universe. -/
theorem same_actual_plateau_square_rows_give_both_original_target_cutoff_compositions
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    SamePlateauSquareCompositionsExpected S hGeom hP := by
  exact samePlateauSquareCompositionsProof S hGeom hP

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisTargetBothCompositions

end -- original noncomputable section
end -- isolated unit
/- END exact isolated body OriginalASDMeasuredPRO002ActualAxisTargetBothCompositions.lean -/
