import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedFlatConjugation
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAxisRetainedGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAxisNormalizedMetricIdentification
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisAffineOrientation
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisAffineSmoothData
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
import KnotHolonomy.ProofExecution20261113.OriginalASDBodyHasItsExactTwelveSelfDualCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisCovariantRow
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationHasItsActualPointwiseNativeRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisWeightNormalization
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherPhysicalRowRepresentatives

/-! First kernel validation of pending signed energy, physical affine rows, and actual retained cells.
Original V003 pending sources remain untouched; no previous success is claimed. -/

/- BEGIN preserved draft OriginalASDRegularSourcePRO002HigherFullAxisSignedFrozenEnergy.lean -/
section

noncomputable section
open Set Filter Function MeasureTheory
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open OriginalASDRegularSourcePRO002HigherFullAxisSignedFlatConjugation
open scoped Topology ContDiff ENNReal InnerProductSpace BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedFrozenEnergy

open private graph1 H12 Haar4 Torus4 graphDerivative read0 graphMultiplier graphMultiplier_values
  lattice coefficientMultiplier coefficientMultiplier_value flatAdjointDifferential
  flatAdjointDifferential_value flatAdjointDifferential_energy principalCoefficient
  periodicDifferential periodicDifferential_relative_error coercive_from_relative_error from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

private def flipLp : H12 →L[ℝ] H12 := spatialFiberFlip.compLpL 2 Haar4

private theorem flipLp_norm (u : H12) : ‖flipLp u‖ = ‖u‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.memLp (flipLp u)).aestronglyMeasurable
    (Lp.memLp u).aestronglyMeasurable
  filter_upwards [spatialFiberFlip.coeFn_compLpL u] with z hz
  change ‖spatialFiberFlip.compLpL 2 Haar4 u z‖ = ‖u z‖
  rw [hz,same_spatial_fiber_flip_preserves_the_exact_norm]

private theorem constant_flip_multiplier :
    coefficientMultiplier (fun _ : V => spatialFiberFlip) continuous_const = flipLp := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [coefficientMultiplier_value (fun _ : V => spatialFiberFlip) continuous_const u,
    spatialFiberFlip.coeFn_compLpL u] with z hm hf
  exact hm.trans hf.symm

private def flipGraph : graph1 →L[ℝ] graph1 :=
  graphMultiplier (fun _ : V => spatialFiberFlip) contDiff_const (fun _ _ => rfl)

private theorem flipGraph_derivative (u : graph1) (j : Fin 4) :
    graphDerivative j (flipGraph u) = flipLp (graphDerivative j u) := by
  have h := (graphMultiplier_values (fun _ : V => spatialFiberFlip) contDiff_const
    (fun _ _ => rfl) u).2 j
  change graphDerivative j (flipGraph u) = _ at h
  rw [h,constant_flip_multiplier]
  have hZero : coefficientMultiplier
      (fun x : V => fderiv ℝ (fun _ : V => spatialFiberFlip) x (EuclideanSpace.single j 1))
      (((contDiff_const : ContDiff ℝ ∞ (fun _ : V => spatialFiberFlip)).continuous_fderiv
        (by simp)).clm_apply continuous_const) (read0 u) = 0 := by
    apply Lp.ext
    filter_upwards [coefficientMultiplier_value
      (fun x : V => fderiv ℝ (fun _ : V => spatialFiberFlip) x (EuclideanSpace.single j 1))
      (((contDiff_const : ContDiff ℝ ∞ (fun _ : V => spatialFiberFlip)).continuous_fderiv
        (by simp)).clm_apply continuous_const) (read0 u),Lp.coeFn_zero (E := C) (p := 2) (μ := Haar4)]
      with z hz hzero
    rw [hz,hzero]
    simp
  rw [hZero,add_zero]

/-- The exact negative-orientation frozen differential on the same periodic
first-order graph, through the fixed fiber involution and original adjoint. -/
def negativeFrozenDifferential : graph1 →L[ℝ] H12 :=
  -(flipLp.comp (flatAdjointDifferential.comp flipGraph))

/-- The frozen map has the actual negative-orientation signed coefficients
on the original four derivative slots. -/
theorem same_negative_frozen_differential_has_the_literal_signed_values (u : graph1) :
    (fun z => negativeFrozenDifferential u z) =ᵐ[Haar4]
      fun z => ∑ j : Fin 4, signedPrincipal (1 : G4) (-1) j (graphDerivative j u z) := by
  have hD : ∀ j : Fin 4, (fun z => graphDerivative j (flipGraph u) z) =ᵐ[Haar4]
      fun z => spatialFiberFlip (graphDerivative j u z) := by
    intro j
    rw [flipGraph_derivative]
    exact spatialFiberFlip.coeFn_compLpL (graphDerivative j u)
  filter_upwards [Lp.coeFn_neg (flipLp (flatAdjointDifferential (flipGraph u))),
    spatialFiberFlip.coeFn_compLpL (flatAdjointDifferential (flipGraph u)),
    flatAdjointDifferential_value (flipGraph u),ae_all_iff.mpr hD] with z hneg hflip hadjoint hd
  change (-flipLp (flatAdjointDifferential (flipGraph u))) z = _
  rw [hneg]
  change -(spatialFiberFlip.compLpL 2 Haar4 (flatAdjointDifferential (flipGraph u)) z) = _
  rw [hflip,hadjoint]
  simp only [hd,ContinuousLinearMap.neg_apply,Finset.sum_neg_distrib,map_neg,neg_neg,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (same_negative_orientation_flat_symbol_is_the_original_adjoint_symbol j
    (graphDerivative j u z)).symm

/-- The same original periodic Fourier energy identity also holds for the
negative physical orientation, with no discarded sign. -/
theorem same_negative_frozen_differential_has_the_original_four_derivative_energy
    (u : graph1) :
    ∑ j : Fin 4, ‖graphDerivative j u‖ ^ 2 = ‖negativeFrozenDifferential u‖ ^ 2 := by
  calc
    _ = ∑ j : Fin 4, ‖graphDerivative j (flipGraph u)‖ ^ 2 := by
      simp only [flipGraph_derivative,flipLp_norm]
    _ = ‖flatAdjointDifferential (flipGraph u)‖ ^ 2 :=
      flatAdjointDifferential_energy (flipGraph u)
    _ = ‖negativeFrozenDifferential u‖ ^ 2 := by
      change _ = ‖-flipLp (flatAdjointDifferential (flipGraph u))‖ ^ 2
      rw [norm_neg,flipLp_norm]

/-- The actual negative-orientation principal neighborhood has the same
periodic first-order left estimate. Its smallness assumption is exactly the
one later supplied by continuity of the actual signed metric coefficients;
no local physical row, native return, or global Fredholm result is assumed. -/
theorem same_negative_orientation_periodic_row_has_its_first_order_left_estimate
    (A : Fin 4 → V → End) (hA : ∀ j, Continuous (A j))
    (B : V → End) (hB : Continuous B)
    (hSmall : ∀ (j : Fin 4) (x : V),
      ‖A j x - signedPrincipal (1 : G4) (-1) j‖ ≤ (1 / 16 : ℝ)) :
    ∃ c > (0 : ℝ), ∀ u : graph1,
      ‖u‖ ≤ c * (‖periodicDifferential A hA B hB u‖ + ‖read0 u‖) := by
  let K := ‖coefficientMultiplier B hB‖
  apply coercive_from_relative_error (periodicDifferential A hA B hB)
    negativeFrozenDifferential same_negative_frozen_differential_has_the_original_four_derivative_energy
    K (norm_nonneg _)
  intro u
  exact periodicDifferential_relative_error A hA (signedPrincipal (1 : G4) (-1)) hSmall B hB
    negativeFrozenDifferential same_negative_frozen_differential_has_the_literal_signed_values
    same_negative_frozen_differential_has_the_original_four_derivative_energy u

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedFrozenEnergy

end -- original noncomputable section
end -- isolated fragment
/- END preserved draft OriginalASDRegularSourcePRO002HigherFullAxisSignedFrozenEnergy.lean -/

/- BEGIN preserved draft OriginalASDRegularSourcePRO002HigherFullAxisRetainedSignedCoefficients.lean -/
section

noncomputable section
open Set Function Manifold Bundle MeasureTheory
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002OrdinaryAxisRetainedGeometry
open OriginalASDRegularSourcePRO002OrdinaryAxisNormalizedMetricIdentification
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open OriginalASDRegularSourcePRO002HigherFullAxisAffineOrientation
open OriginalASDRegularSourcePRO002HigherFullAxisAffineSmoothData
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension
open scoped Topology ContDiff Manifold BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 250000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisRetainedSignedCoefficients
universe u

open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open private lattice openBox closedBox from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

/-- The same original axis atom supplies its actual signed periodic
reference coefficients at one admissible original delta. Its original
center, L, compact Q and cutoff ci are retained. The reference B and positive
weight lift are universally quantified after the geometry is chosen, so
the later core-row call uses precisely its own B and its own weight lift.
No identification of separately chosen existential connections is used. -/
theorem same_retained_axis_cell_supplies_its_actual_signed_periodic_coefficients :
    ∃ delta > (0 : ℝ), delta < 1 / 16 ∧
    ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (chi : ASDGeometry.Complement S.completion → ℝ),
      ActualAxisCutoffOnRetainedCell S delta chi →
    ∃ (s : Completion.Surface disk) (L : Model 4 ≃L[ℝ] Model 4)
      (radius : ℝ) (Vsmall : Set (Model 4)) (ci : Model 4 → ℝ),
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource S.completion nu C.chart
    let center := C.chart.chart.symm (Completion.surfaceMap disk s)
    let coord := fun x : Model 4 => center + L x
    let back := fun x : Model 4 => L.symm (x - center)
    let Uhat := coord ⁻¹' U
    let Q := Metric.closedBall center radius
    let Kc := back '' Q
    let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
    let g := fun x : Model 4 => affineCoverGram (CovariantSobolev.metricGram gc (coord x)) L
    0 < radius ∧ Q ⊆ U ∧ IsCompact Kc ∧ Kc ⊆ Vsmall ∧
    IsOpen Vsmall ∧ closure Vsmall ⊆ Uhat ∩ openBox ∧
    ContDiff ℝ ∞ ci ∧ HasCompactSupport ci ∧
    tsupport ci ⊆ Metric.ball center radius ∧ tsupport (ci ∘ coord) ⊆ Kc ∧
    (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart,
      ci z.val = chi (ASDAdjoint.coverPoint nu C.chart z)) ∧
    (∀ (j : ℤ) z, z ∈ U → ci (ASDAdjoint.deckCoordinates nu j z) = ci z) ∧
    ContDiffOn ℝ ∞ g Uhat ∧ (∀ x ∈ Uhat, (g x).PosDef) ∧
    (∀ x ∈ Vsmall, ∀ i j : Fin 4, |(1 : G4) i j - (g x)⁻¹ i j| ≤ delta) ∧
    ∃ epsilon : ℝ, (epsilon = 1 ∨ epsilon = -1) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart,
        z.val ∈ Metric.ball center radius →
        (if 0 < ASDGeometry.orientationForm S.completion (ASDAdjoint.coverPoint nu C.chart z)
          (fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z
            (L (EuclideanSpace.single i (1 : ℝ)))) then (1 : ℝ) else -1) = epsilon) ∧
    ∀ (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
      (f : Model 4 → ℝ),
      ASDAdjoint.CoverConnectionCondition S.bundle C S.adjoint
        S.reference.val.val S.nativeAdjoint B →
      ContDiffOn ℝ ∞ f U → (∀ z ∈ U, 0 < f z) →
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart,
        f z.val = S.weight (ASDAdjoint.coverPoint nu C.chart z)) →
    let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    let b := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
    let idx := fun c : Fin 3 => Fin.cast color_dimension.symm c
    let kappa := fun c d l : Fin 3 => b.repr
      (originalModelCommutatorBilinear (b (idx d)) (b (idx l))) (idx c)
    let Gamma := fun (x : Model 4) (j i o : Fin 4) =>
      (L.symm (originalCoverChristoffelLinear gc (coord x) (L (e j)) (L (e i)))).ofLp o
    let Aref := fun (x : Model 4) (c : Fin 3) (j : Fin 4) =>
      b.repr (originalModelAdjointCoefficientRecovery (B (coord x) (L (e j)))) (idx c)
    let phi := fun x => f (coord x)
    ∃ (Aper : Fin 4 → Model 4 → End) (Bper : Model 4 → End),
      (∀ j, ContDiff ℝ ∞ (Aper j)) ∧ ContDiff ℝ ∞ Bper ∧
      (∀ (n : Fin 4 → ℤ) x,
        (∀ j, Aper j (x + lattice n) = Aper j x) ∧ Bper (x + lattice n) = Bper x) ∧
      (∀ x ∈ Kc, (∀ j, Aper j x = signedPrincipal (g x) epsilon j) ∧
        Bper x = signedLowerCoefficient kappa g epsilon Gamma Aref phi x) ∧
      (∀ j x, ‖Aper j x - signedPrincipal 1 epsilon j‖ ≤ (1 / 16 : ℝ)) := by
  classical
  obtain ⟨delta,hDelta,hDelta16,hPeriod⟩ :=
    same_retained_inverse_gram_smallness_gives_its_signed_periodic_coefficients
  refine ⟨delta,hDelta,hDelta16,?_⟩
  intro K disk nu omega S hGeom
  letI := S.completion.ambientT2
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro chi hAxis
  rcases hAxis with ⟨s,gOld,L,Vsmall,r,R,chi0,eta,ci,h⟩
  rcases h with ⟨hx0,hAxis0,hFx0,hPhysical,hGramSmooth,hGramPos,hUhatOpen,h0Uhat,
    hG0,hGhatSmooth,hGhatPos,hDet,hMap,hVOpen,h0V,hVCompact,hVUbox,hSmall,hr,hrR,
    hQCompact,hQU,hBackQ,hDeckQ,hChiSmooth,hEtaSmooth,h01,hPlateau,hChiEta,hEtaQ,
    hChiQ,hDeckChiEta,hCiSmooth,hDeckCi,hCiPhysical,hCiSupport,hCiCompact,
    hPhysicalSupport,hBackQCompact,hNormalizedSupport⟩
  refine ⟨s,L,R,Vsmall,ci,?_⟩
  intro C U center coord back Uhat Q Kc gc g
  have hR : 0 < R := hr.trans hrR
  have hVsubset : Vsmall ⊆ Uhat := fun x hx => (hVUbox (subset_closure hx)).1
  have hVBox : Vsmall ⊆ openBox := fun x hx => (hVUbox (subset_closure hx)).2
  let oldGram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
    gOld.tensor z ((NormedSpace.fromTangentSpace z).symm (EuclideanSpace.single i (1 : ℝ)))
      ((NormedSpace.fromTangentSpace z).symm (EuclideanSpace.single j (1 : ℝ)))
  let oldNormalized : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun x i j =>
    ∑ a : Fin 4, ∑ b : Fin 4,
      (L (EuclideanSpace.single i (1 : ℝ))).ofLp a * oldGram (coord x) a b *
        (L (EuclideanSpace.single j (1 : ℝ))).ofLp b
  have hEq : EqOn oldNormalized g Uhat :=
    same_retained_axis_metric_has_its_literal_actual_normalized_gram S hGeom s gOld hPhysical center L
  have hNorm : oldNormalized 0 = 1 := by
    ext i j
    simpa only [oldNormalized,oldGram,coord,center,C,Matrix.one_apply] using
      congrFun (congrFun hG0 i) j
  obtain ⟨hActualZero,hActualSmooth,hActualPos,hActualSmall⟩ :=
    same_normalized_gram_equality_retains_the_original_cell_conditions
      oldNormalized g Uhat Vsmall delta hEq h0Uhat hVsubset hNorm hGhatSmooth hGhatPos hSmall
  have hCiBall : tsupport ci ⊆ Metric.ball center R := by
    have h := hCiSupport.trans hChiQ
    change tsupport ci ⊆ interior (Metric.closedBall center R) at h
    rw [interior_closedBall center hR.ne'] at h
    exact h
  refine ⟨hR,hQU,hBackQCompact,hBackQ,hVOpen,hVUbox,hCiSmooth,hCiCompact,hCiBall,
    hNormalizedSupport,hCiPhysical,hDeckCi,hActualSmooth,hActualPos,
    (fun x hx i j => hActualSmall i j x hx),?_⟩
  obtain ⟨epsilon,hEpsilon,hSquare,hSignSmooth,hSign⟩ :=
    same_original_affine_full_axis_hodge_sign_has_its_constant_smooth_extension
      S hGeom s center hAxis0 R hR (Metric.ball_subset_closedBall.trans hQU) L
  refine ⟨epsilon,hEpsilon,hSign,?_⟩
  intro B f hB hf hPos hValue e b idx kappa Gamma Aref phi
  obtain ⟨hUh,hGamma,hAref,hPhi,hPhiPos,hRecovery⟩ :=
    same_actual_affine_reference_christoffel_and_weight_coefficients_are_smooth
      S hGeom s B hB f hf hPos center L color_dimension
  obtain ⟨theta,hTheta,hThetaCompact,hThetaSupport,hTheta01,hThetaOne,
    Aper,Bper,hAper,hBper,hPeriodic,hLocal,hSmallPer⟩ :=
    hPeriod Vsmall Kc g epsilon kappa Gamma Aref phi hVOpen hBackQCompact hBackQ hVBox
      hEpsilon (hActualSmooth.mono hVsubset) (hGamma.mono hVsubset)
      (hAref.mono hVsubset) (hPhi.mono hVsubset)
      (fun x hx => ⟨hActualPos x (hVsubset hx),
        (fun i j => hActualSmall i j x hx),hPhiPos x (hVsubset hx)⟩)
  refine ⟨Aper,Bper,hAper,hBper,hPeriodic,?_,hSmallPer⟩
  intro x hx
  have hClosed : x ∈ closedBox := by
    intro i
    exact ⟨(hVBox (hBackQ hx) i).1.le,(hVBox (hBackQ hx) i).2.le⟩
  have hOne : theta x = 1 := show x ∈ {z | theta z = 1} from interior_subset (hThetaOne hx)
  obtain ⟨hA,hB⟩ := hLocal x hClosed
  constructor
  · intro j
    rw [hA j,hOne,one_smul]
    abel
  · rw [hB,hOne,one_smul]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisRetainedSignedCoefficients

end -- original noncomputable section
end -- isolated fragment
/- END preserved draft OriginalASDRegularSourcePRO002HigherFullAxisRetainedSignedCoefficients.lean -/

/- BEGIN preserved draft OriginalASDMeasuredPRO002SignedBodyParametrices.lean -/
section

noncomputable section

open Set Filter Function MeasureTheory ContinuousLinearMap
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open OriginalASDRegularSourcePRO002HigherFullAxisSignedFlatConjugation
open OriginalASDRegularSourcePRO002HigherFullAxisSignedFrozenEnergy
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
open scoped Topology ContDiff ENNReal InnerProductSpace BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedBodyParametrices

open private graph1 graph2 H12 Haar4 graphDerivative read0 read0_injective
  read0_inner_separates lower21 lower21_injective graphMultiplier_values
  principalCoefficient lattice coefficientMultiplier coefficientMultiplier_value
  flatDifferential flatDifferential_value flatDifferential_energy
  flatAdjointDifferential flat_maximal_domains
  periodicDifferential periodicFormalAdjoint periodicDifferential_relative_error
  periodicDifferential_integration_by_parts constant_pairing_from_values
  adjointReal adjointLower adjointLower_continuous adjointLower_smooth adjointLower_periodic
  coercive_from_relative_error graph_norm_from_frozen_energy actual_first_order_estimates
  actual_maximal_domains actual_two_H2_estimates actual_graph_compact_inclusions
  diracBlock_perturbed_surjective maximal_domain_of_block_surjective diracBlock_surjective_swap
  regularity_from_maximal_domain abstract_two_riesz_parametrices from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

open private flipLp flipGraph in negativeFrozenDifferential

private theorem same_flipLp_norm (u : H12) : ‖flipLp u‖ = ‖u‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.memLp (flipLp u)).aestronglyMeasurable
    (Lp.memLp u).aestronglyMeasurable
  filter_upwards [spatialFiberFlip.coeFn_compLpL u] with z hz
  change ‖spatialFiberFlip.compLpL 2 Haar4 u z‖ = ‖u z‖
  rw [hz,same_spatial_fiber_flip_preserves_the_exact_norm]

private theorem same_constant_flip_multiplier :
    coefficientMultiplier (fun _ : V => spatialFiberFlip) continuous_const = flipLp := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [coefficientMultiplier_value (fun _ : V => spatialFiberFlip) continuous_const u,
    spatialFiberFlip.coeFn_compLpL u] with z hm hf
  exact hm.trans hf.symm

private theorem same_flipGraph_derivative (u : graph1) (j : Fin 4) :
    graphDerivative j (flipGraph u) = flipLp (graphDerivative j u) := by
  have h := (graphMultiplier_values (fun _ : V => spatialFiberFlip) contDiff_const
    (fun _ _ => rfl) u).2 j
  change graphDerivative j (flipGraph u) = _ at h
  rw [h,same_constant_flip_multiplier]
  have hZero : coefficientMultiplier
      (fun x : V => fderiv ℝ (fun _ : V => spatialFiberFlip) x (EuclideanSpace.single j 1))
      (((contDiff_const : ContDiff ℝ ∞ (fun _ : V => spatialFiberFlip)).continuous_fderiv
        (by simp)).clm_apply continuous_const) (read0 u) = 0 := by
    apply Lp.ext
    filter_upwards [coefficientMultiplier_value
      (fun x : V => fderiv ℝ (fun _ : V => spatialFiberFlip) x (EuclideanSpace.single j 1))
      (((contDiff_const : ContDiff ℝ ∞ (fun _ : V => spatialFiberFlip)).continuous_fderiv
        (by simp)).clm_apply continuous_const) (read0 u),Lp.coeFn_zero (E := C) (p := 2) (μ := Haar4)]
      with z hz hzero
    rw [hz,hzero]
    simp
  rw [hZero,add_zero]

private theorem flipLp_involutive (u : H12) : flipLp (flipLp u) = u := by
  apply Lp.ext
  filter_upwards [spatialFiberFlip.coeFn_compLpL (flipLp u),
    spatialFiberFlip.coeFn_compLpL u] with z hOuter hInner
  change spatialFiberFlip.compLpL 2 Haar4 (flipLp u) z = u z
  rw [hOuter]
  change spatialFiberFlip (spatialFiberFlip.compLpL 2 Haar4 u z) = u z
  rw [hInner,same_spatial_fiber_flip_is_an_involution]

private theorem flipGraph_read (u : graph1) : read0 (flipGraph u) = flipLp (read0 u) := by
  have h := (graphMultiplier_values (fun _ : V => spatialFiberFlip)
    contDiff_const (fun _ _ => rfl) u).1
  change read0 (flipGraph u) = _ at h
  rw [h,same_constant_flip_multiplier]

private theorem flipGraph_involutive (u : graph1) : flipGraph (flipGraph u) = u := by
  apply read0_injective
  rw [flipGraph_read,flipGraph_read,flipLp_involutive]

private theorem flipLp_inner (u v : H12) :
    inner ℝ (flipLp u) v = inner ℝ u (flipLp v) := by
  let F : H12 →ₗᵢ[ℝ] H12 := ⟨flipLp.toLinearMap,same_flipLp_norm⟩
  have h := F.inner_map_map u (flipLp v)
  change inner ℝ (flipLp u) (flipLp (flipLp v)) = inner ℝ u (flipLp v) at h
  simpa only [flipLp_involutive] using h

private theorem fiber_flip_inner (u v : C) :
    inner ℝ (spatialFiberFlip u) v = inner ℝ u (spatialFiberFlip v) := by
  let F : C →ₗᵢ[ℝ] C :=
    ⟨spatialFiberFlip.toLinearMap,same_spatial_fiber_flip_preserves_the_exact_norm⟩
  have h := F.inner_map_map u (spatialFiberFlip v)
  change inner ℝ (spatialFiberFlip u) (spatialFiberFlip (spatialFiberFlip v)) =
    inner ℝ u (spatialFiberFlip v) at h
  simpa only [same_spatial_fiber_flip_is_an_involution] using h

private theorem negative_symbol_adjoint (j : Fin 4) (u : C) :
    (signedPrincipal (1 : G4) (-1) j).adjoint u =
      spatialFiberFlip (principalCoefficient (1 : G4) j (spatialFiberFlip u)) := by
  apply ext_inner_right ℝ
  intro v
  rw [adjoint_inner_left,same_negative_orientation_flat_symbol_is_the_original_adjoint_symbol]
  rw [← fiber_flip_inner,adjoint_inner_right,← fiber_flip_inner]

/-- The actual formal-adjoint frozen operator for the retained negative
orientation, on the original periodic graph. -/
def negativeFrozenFormalAdjoint : graph1 →L[ℝ] H12 :=
  -(flipLp.comp (flatDifferential.comp flipGraph))

theorem same_negative_frozen_adjoint_has_the_literal_signed_values (u : graph1) :
    (fun z => negativeFrozenFormalAdjoint u z) =ᵐ[Haar4]
      fun z => ∑ j : Fin 4,
        (-(signedPrincipal (1 : G4) (-1) j).adjoint) (graphDerivative j u z) := by
  have hD : ∀ j : Fin 4, (fun z => graphDerivative j (flipGraph u) z) =ᵐ[Haar4]
      fun z => spatialFiberFlip (graphDerivative j u z) := by
    intro j
    rw [same_flipGraph_derivative]
    exact spatialFiberFlip.coeFn_compLpL (graphDerivative j u)
  filter_upwards [Lp.coeFn_neg (flipLp (flatDifferential (flipGraph u))),
    spatialFiberFlip.coeFn_compLpL (flatDifferential (flipGraph u)),
    flatDifferential_value (flipGraph u),ae_all_iff.mpr hD] with z hNeg hFlip hFlat hDeriv
  change (-flipLp (flatDifferential (flipGraph u))) z = _
  rw [hNeg]
  change -(spatialFiberFlip.compLpL 2 Haar4 (flatDifferential (flipGraph u)) z) = _
  rw [hFlip,hFlat]
  simp only [hDeriv,map_sum,Finset.sum_neg_distrib,ContinuousLinearMap.neg_apply]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro j _
  rw [negative_symbol_adjoint]

theorem same_negative_frozen_adjoint_has_the_original_four_derivative_energy
    (u : graph1) :
    ∑ j : Fin 4, ‖graphDerivative j u‖ ^ 2 = ‖negativeFrozenFormalAdjoint u‖ ^ 2 := by
  calc
    _ = ∑ j : Fin 4, ‖graphDerivative j (flipGraph u)‖ ^ 2 := by
      simp only [same_flipGraph_derivative,same_flipLp_norm]
    _ = ‖flatDifferential (flipGraph u)‖ ^ 2 := flatDifferential_energy (flipGraph u)
    _ = ‖negativeFrozenFormalAdjoint u‖ ^ 2 := by
      change _ = ‖-flipLp (flatDifferential (flipGraph u))‖ ^ 2
      rw [norm_neg,same_flipLp_norm]

private theorem negative_frozen_pairing (u v : graph1) :
    inner ℝ (negativeFrozenDifferential u) (read0 v) =
      inner ℝ (read0 u) (negativeFrozenFormalAdjoint v) :=
  constant_pairing_from_values (signedPrincipal (1 : G4) (-1))
    negativeFrozenDifferential negativeFrozenFormalAdjoint
    same_negative_frozen_differential_has_the_literal_signed_values
    same_negative_frozen_adjoint_has_the_literal_signed_values u v

private theorem involutive_fiber_conjugation_transfers_maximal_domain
    (P Q : graph1 →L[ℝ] H12)
    (hMax : ∀ u f : H12,
      (∀ v : graph1, inner ℝ u (Q v) = inner ℝ f (read0 v)) ↔
        ∃ x : graph1, read0 x = u ∧ P x = f)
    (u f : H12) :
    (∀ v : graph1, inner ℝ u (-(flipLp (Q (flipGraph v)))) =
      inner ℝ f (read0 v)) ↔
        ∃ x : graph1, read0 x = u ∧ -(flipLp (P (flipGraph x))) = f := by
  constructor
  · intro hWeak
    have hOld : ∀ v : graph1,
        inner ℝ (flipLp u) (Q v) = inner ℝ (-flipLp f) (read0 v) := by
      intro v
      have h := hWeak (flipGraph v)
      rw [flipGraph_involutive,flipGraph_read,inner_neg_right,
        ← flipLp_inner,← flipLp_inner] at h
      rw [inner_neg_left]
      linarith only [h]
    obtain ⟨x,hRead,hRow⟩ := (hMax (flipLp u) (-flipLp f)).mp hOld
    refine ⟨flipGraph x,?_,?_⟩
    · rw [flipGraph_read,hRead,flipLp_involutive]
    · rw [flipGraph_involutive,hRow,map_neg,flipLp_involutive,neg_neg]
  · rintro ⟨x,rfl,rfl⟩ v
    have h := (hMax (read0 (flipGraph x)) (P (flipGraph x))).mpr
      ⟨flipGraph x,rfl,rfl⟩ (flipGraph v)
    rw [flipGraph_read,flipGraph_read] at h
    have h' := h.trans (flipLp_inner (P (flipGraph x)) (read0 v)).symm
    rw [inner_neg_right,← flipLp_inner,inner_neg_left]
    exact congrArg Neg.neg h'

private theorem negative_frozen_maximal_domains (u f : H12) :
    ((∀ v : graph1, inner ℝ u (negativeFrozenFormalAdjoint v) = inner ℝ f (read0 v)) ↔
      ∃ x : graph1, read0 x = u ∧ negativeFrozenDifferential x = f) ∧
    ((∀ v : graph1, inner ℝ u (negativeFrozenDifferential v) = inner ℝ f (read0 v)) ↔
      ∃ x : graph1, read0 x = u ∧ negativeFrozenFormalAdjoint x = f) := by
  constructor
  · exact involutive_fiber_conjugation_transfers_maximal_domain
      flatAdjointDifferential flatDifferential (fun a b => (flat_maximal_domains a b).2) u f
  · exact involutive_fiber_conjugation_transfers_maximal_domain
      flatDifferential flatAdjointDifferential (fun a b => (flat_maximal_domains a b).1) u f

private theorem negative_actual_first_order_estimates
    (A : Fin 4 → V → End) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (hSmall : ∀ j x, ‖A j x - signedPrincipal (1 : G4) (-1) j‖ ≤ (1 / 16 : ℝ))
    (B : V → End) (hB : Continuous B) :
    let P := periodicDifferential A (fun j => (hA j).continuous) B hB
    let Q := periodicFormalAdjoint A hA B hB
    ∃ K ≥ 0,
      (∀ u : graph1, ‖P u-negativeFrozenDifferential u‖ ≤
        (1 / 4 : ℝ) * ‖negativeFrozenDifferential u‖ + K * ‖read0 u‖) ∧
      (∀ u : graph1, ‖Q u-negativeFrozenFormalAdjoint u‖ ≤
        (1 / 4 : ℝ) * ‖negativeFrozenFormalAdjoint u‖ + K * ‖read0 u‖) ∧
      ∃ c > 0, ∀ u : graph1,
        ‖u‖ ≤ c * (‖P u‖ + ‖read0 u‖) ∧ ‖u‖ ≤ c * (‖Q u‖ + ‖read0 u‖) := by
  intro P Q
  let Astar (j : Fin 4) (x : V) : End := -(A j x).adjoint
  have hAst (j : Fin 4) : Continuous (Astar j) :=
    (adjointReal.continuous.comp (hA j).continuous).neg
  let Bstar := adjointLower A B
  have hBst : Continuous Bstar := adjointLower_continuous A hA B hB
  have hSmallStar (j : Fin 4) (x : V) :
      ‖Astar j x - (-(signedPrincipal (1 : G4) (-1) j).adjoint)‖ ≤ (1 / 16 : ℝ) := by
    have hEq : Astar j x - (-(signedPrincipal (1 : G4) (-1) j).adjoint) =
        (signedPrincipal (1 : G4) (-1) j-A j x).adjoint := by
      change -adjointReal (A j x) - (-adjointReal (signedPrincipal (1 : G4) (-1) j)) =
        adjointReal (signedPrincipal (1 : G4) (-1) j-A j x)
      rw [map_sub]
      abel
    rw [hEq,ContinuousLinearMap.adjoint.norm_map,norm_sub_rev]
    exact hSmall j x
  let Kp := ‖coefficientMultiplier B hB‖
  let Kq := ‖coefficientMultiplier Bstar hBst‖
  let K := max Kp Kq
  have hK : 0 ≤ K := (norm_nonneg _).trans (le_max_left _ _)
  have hP (u : graph1) : ‖P u-negativeFrozenDifferential u‖ ≤
      (1 / 4 : ℝ) * ‖negativeFrozenDifferential u‖ + K * ‖read0 u‖ := by
    apply (periodicDifferential_relative_error A (fun j => (hA j).continuous) _ hSmall B hB
      negativeFrozenDifferential same_negative_frozen_differential_has_the_literal_signed_values
      same_negative_frozen_differential_has_the_original_four_derivative_energy u).trans
    have h := mul_le_mul_of_nonneg_right (le_max_left Kp Kq) (norm_nonneg (read0 u))
    linarith only [h]
  have hQ (u : graph1) : ‖Q u-negativeFrozenFormalAdjoint u‖ ≤
      (1 / 4 : ℝ) * ‖negativeFrozenFormalAdjoint u‖ + K * ‖read0 u‖ := by
    apply (periodicDifferential_relative_error Astar hAst _ hSmallStar Bstar hBst
      negativeFrozenFormalAdjoint same_negative_frozen_adjoint_has_the_literal_signed_values
      same_negative_frozen_adjoint_has_the_original_four_derivative_energy u).trans
    have h := mul_le_mul_of_nonneg_right (le_max_right Kp Kq) (norm_nonneg (read0 u))
    linarith only [h]
  obtain ⟨cp,hCp,hPcoer⟩ := coercive_from_relative_error P negativeFrozenDifferential
    same_negative_frozen_differential_has_the_original_four_derivative_energy K hK hP
  obtain ⟨cq,hCq,hQcoer⟩ := coercive_from_relative_error Q negativeFrozenFormalAdjoint
    same_negative_frozen_adjoint_has_the_original_four_derivative_energy K hK hQ
  refine ⟨K,hK,hP,hQ,max cp cq,hCp.trans_le (le_max_left _ _),?_⟩
  intro u
  exact ⟨(hPcoer u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    (hQcoer u).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

private theorem negative_actual_maximal_domains
    (A : Fin 4 → V → End) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (hAp : ∀ j n x, A j (x+lattice n) = A j x)
    (hSmall : ∀ j x, ‖A j x-signedPrincipal (1 : G4) (-1) j‖ ≤ (1/16:ℝ))
    (B : V → End) (hB : Continuous B) :
    let P := periodicDifferential A (fun j => (hA j).continuous) B hB
    let Q := periodicFormalAdjoint A hA B hB
    ∀ u f : H12,
      ((∀ v : graph1, inner ℝ u (Q v) = inner ℝ f (read0 v)) ↔
        ∃ x : graph1, read0 x = u ∧ P x = f) ∧
      ((∀ v : graph1, inner ℝ u (P v) = inner ℝ f (read0 v)) ↔
        ∃ x : graph1, read0 x = u ∧ Q x = f) := by
  intro P Q
  have hPair : ∀ x y : graph1, inner ℝ (P x) (read0 y) = inner ℝ (read0 x) (Q y) :=
    periodicDifferential_integration_by_parts A hA hAp B hB
  obtain ⟨K,hK,hP,hQ,_,_,_⟩ := negative_actual_first_order_estimates A hA hSmall B hB
  have hFrozen : ∀ u : graph1,
      ‖u‖ ≤ 2*(‖negativeFrozenDifferential u‖+‖read0 u‖) := by
    intro u
    exact (graph_norm_from_frozen_energy negativeFrozenDifferential
      same_negative_frozen_differential_has_the_original_four_derivative_energy u).trans (by
        nlinarith [norm_nonneg (negativeFrozenDifferential u),norm_nonneg (read0 u)])
  obtain ⟨a,ha,hSur⟩ := diracBlock_perturbed_surjective P Q
    negativeFrozenDifferential negativeFrozenFormalAdjoint read0 read0_injective
    negative_frozen_pairing 2 (by norm_num) hFrozen
    (fun u f => (negative_frozen_maximal_domains u f).2) K hK hP hQ
  intro u f
  constructor
  · exact maximal_domain_of_block_surjective P Q read0 read0_injective hPair a ha hSur u f
  · apply maximal_domain_of_block_surjective Q P read0 read0_injective _ a ha
      (diracBlock_surjective_swap P Q read0 a hSur) u f
    intro x y
    exact (real_inner_comm _ _).trans ((hPair y x).symm.trans (real_inner_comm _ _))

private theorem negative_actual_two_H2_estimates (A : Fin 4 → V → End) (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (hpA : ∀ i n x, A i (x+lattice n) = A i x)
    (hsmall : ∀ i x, ‖A i x-signedPrincipal (1 : G4) (-1) i‖ ≤ (1/16:ℝ))
    (B : V → End) (hB : ContDiff ℝ ∞ B) (hpB : ∀ n x, B (x+lattice n) = B x) :
    let P := periodicDifferential A (fun i => (hA i).continuous) B hB.continuous
    let Q := periodicFormalAdjoint A hA B hB.continuous
    ∃ C > 0, ∀ u v : graph1,
      (P u = read0 v → ∃ z : graph2, lower21 z = u ∧ ‖z‖ ≤ C*(‖u‖+‖v‖)) ∧
      (Q u = read0 v → ∃ z : graph2, lower21 z = u ∧ ‖z‖ ≤ C*(‖u‖+‖v‖)) := by
  intro P Q
  obtain ⟨_,_,_,_,c,hc,hcoer⟩ := negative_actual_first_order_estimates A hA hsmall B hB.continuous
  have hmax := negative_actual_maximal_domains A hA hpA hsmall B hB.continuous
  obtain ⟨Cp,hCp,hregP⟩ := regularity_from_maximal_domain A hA hpA B hB hpB c hc
    (fun u => (hcoer u).1) (fun u f => (hmax u f).1)
  let Ast (i : Fin 4) (x : V) := -(A i x).adjoint
  have hast (i : Fin 4) : ContDiff ℝ ∞ (Ast i) := (adjointReal.contDiff.comp (hA i)).neg
  have hpast : ∀ i n x, Ast i (x+lattice n) = Ast i x := by intro i n x; dsimp only [Ast]; rw [hpA]
  let Bst := adjointLower A B
  have hbst : ContDiff ℝ ∞ Bst := adjointLower_smooth A hA B hB
  have hpbst : ∀ n x, Bst (x+lattice n) = Bst x := adjointLower_periodic A hA hpA B hpB
  have hQ : periodicDifferential Ast (fun i => (hast i).continuous) Bst hbst.continuous = Q := rfl
  let Qstar := periodicFormalAdjoint Ast hast Bst hbst.continuous
  have hpair := periodicDifferential_integration_by_parts A hA hpA B hB.continuous
  have hpairQ := periodicDifferential_integration_by_parts Ast hast hpast Bst hbst.continuous
  have hstar : Qstar = P := by
    apply ContinuousLinearMap.ext
    intro u
    apply sub_eq_zero.mp
    apply read0_inner_separates
    intro v
    rw [inner_sub_left]
    apply sub_eq_zero.mpr
    have hp := hpair u v
    have hq := hpairQ v u
    rw [hQ] at hq
    calc
      inner ℝ (Qstar u) (read0 v) = inner ℝ (read0 v) (Qstar u) := real_inner_comm _ _
      _ = inner ℝ (Q v) (read0 u) := hq.symm
      _ = inner ℝ (read0 u) (Q v) := real_inner_comm _ _
      _ = inner ℝ (P u) (read0 v) := hp.symm
  have hmaxQ : ∀ u f : H12,
      (∀ v : graph1, inner ℝ u (Qstar v) = inner ℝ f (read0 v)) ↔
        ∃ x : graph1, read0 x = u ∧ periodicDifferential Ast (fun i => (hast i).continuous) Bst hbst.continuous x = f := by
    intro u f
    rw [hstar,hQ]
    exact (hmax u f).2
  obtain ⟨Cq,hCq,hregQ⟩ := regularity_from_maximal_domain Ast hast hpast Bst hbst hpbst c hc
    (by intro u; rw [hQ]; exact (hcoer u).2) hmaxQ
  refine ⟨max Cp Cq,hCp.trans_le (le_max_left _ _),?_⟩
  intro u v
  constructor
  · intro he
    obtain ⟨z,hz,hzb⟩ := hregP u v he
    exact ⟨z,hz,hzb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  · intro he
    obtain ⟨z,hz,hzb⟩ := hregQ u v (by rw [hQ]; exact he)
    exact ⟨z,hz,hzb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

private theorem positive_signed_smallness
    (A : Fin 4 → V → End)
    (hSmall : ∀ j x, ‖A j x-signedPrincipal (1 : G4) 1 j‖ ≤ (1/16:ℝ)) :
    ∀ j x, ‖A j x-principalCoefficient 1 j‖ ≤ (1/16:ℝ) := by
  intro j x
  have hFlat : signedPrincipal (1 : G4) 1 j = principalCoefficient 1 j := by
    rw [same_positive_signed_principal_is_the_original_ordinary_principal]
    rfl
  simpa only [hFlat] using hSmall j x

/-- Both retained physical orientations give the original primal and formal
adjoint estimates on the same periodic first graph. -/
theorem same_retained_signed_body_operator_has_both_first_order_estimates
    (epsilon : ℝ) (hSign : epsilon = 1 ∨ epsilon = -1)
    (A : Fin 4 → V → End) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (B : V → End) (hB : Continuous B)
    (hSmall : ∀ j x, ‖A j x-signedPrincipal (1 : G4) epsilon j‖ ≤ (1/16:ℝ)) :
    let P := periodicDifferential A (fun j => (hA j).continuous) B hB
    let Q := periodicFormalAdjoint A hA B hB
    ∃ c > 0, ∀ u : graph1,
      ‖u‖ ≤ c * (‖P u‖ + ‖read0 u‖) ∧ ‖u‖ ≤ c * (‖Q u‖ + ‖read0 u‖) := by
  rcases hSign with rfl | rfl
  · obtain ⟨_,_,_,_,c,hc,h⟩ :=
      actual_first_order_estimates A hA (positive_signed_smallness A hSmall) B hB
    exact ⟨c,hc,h⟩
  · obtain ⟨_,_,_,_,c,hc,h⟩ := negative_actual_first_order_estimates A hA hSmall B hB
    exact ⟨c,hc,h⟩

/-- The literal signed periodic differential and its formal adjoint have
their actual maximal weak domains, for either original physical sign. -/
theorem same_retained_signed_body_operator_has_both_maximal_domains
    (epsilon : ℝ) (hSign : epsilon = 1 ∨ epsilon = -1)
    (A : Fin 4 → V → End) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (hAp : ∀ j n x, A j (x+lattice n) = A j x)
    (B : V → End) (hB : Continuous B)
    (hSmall : ∀ j x, ‖A j x-signedPrincipal (1 : G4) epsilon j‖ ≤ (1/16:ℝ)) :
    let P := periodicDifferential A (fun j => (hA j).continuous) B hB
    let Q := periodicFormalAdjoint A hA B hB
    ∀ u f : H12,
      ((∀ v : graph1, inner ℝ u (Q v) = inner ℝ f (read0 v)) ↔
        ∃ x : graph1, read0 x = u ∧ P x = f) ∧
      ((∀ v : graph1, inner ℝ u (P v) = inner ℝ f (read0 v)) ↔
        ∃ x : graph1, read0 x = u ∧ Q x = f) := by
  rcases hSign with rfl | rfl
  · exact actual_maximal_domains A hA hAp (positive_signed_smallness A hSmall) B hB
  · exact negative_actual_maximal_domains A hA hAp hSmall B hB

/-- Both signed physical rows gain one actual periodic derivative whenever
their right side lies in the same first graph. -/
theorem same_retained_signed_body_operator_has_both_second_order_gains
    (epsilon : ℝ) (hSign : epsilon = 1 ∨ epsilon = -1)
    (A : Fin 4 → V → End) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (hAp : ∀ j n x, A j (x+lattice n) = A j x)
    (B : V → End) (hB : ContDiff ℝ ∞ B)
    (hBp : ∀ n x, B (x+lattice n) = B x)
    (hSmall : ∀ j x, ‖A j x-signedPrincipal (1 : G4) epsilon j‖ ≤ (1/16:ℝ)) :
    let P := periodicDifferential A (fun j => (hA j).continuous) B hB.continuous
    let Q := periodicFormalAdjoint A hA B hB.continuous
    ∃ c > 0, ∀ u v : graph1,
      (P u = read0 v → ∃ z : graph2, lower21 z = u ∧ ‖z‖ ≤ c * (‖u‖ + ‖v‖)) ∧
      (Q u = read0 v → ∃ z : graph2, lower21 z = u ∧ ‖z‖ ≤ c * (‖u‖ + ‖v‖)) := by
  rcases hSign with rfl | rfl
  · exact actual_two_H2_estimates A hA hAp (positive_signed_smallness A hSmall) B hB hBp
  · exact negative_actual_two_H2_estimates A hA hAp hSmall B hB hBp

/-- The actual signed periodic coefficients supply both original Riesz
parametrices and both exact compact defects.  The operator, its source graph
and every physical coefficient retain the supplied orientation. -/
theorem same_retained_signed_body_operator_has_two_riesz_parametrices
    (epsilon : ℝ) (hSign : epsilon = 1 ∨ epsilon = -1)
    (A : Fin 4 → V → End) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (hAp : ∀ j n x, A j (x+lattice n) = A j x)
    (B : V → End) (hB : ContDiff ℝ ∞ B)
    (hBp : ∀ n x, B (x+lattice n) = B x)
    (hSmall : ∀ j x, ‖A j x-signedPrincipal (1 : G4) epsilon j‖ ≤ (1/16:ℝ)) :
    let P := actualPeriodicFirstBodyOperator A (fun j => (hA j).continuous) B hB.continuous
    let Q := periodicFormalAdjoint A hA B hB.continuous
    ∃ (GS GT : PeriodicBodyL2 →L[ℝ] graph2)
      (RL RR : PeriodicBodyL2 →L[ℝ] actualRieszFirstBodyGraph),
      (∀ f v, inner ℝ (P (lower21 (GS f))) (P v) +
        inner ℝ (read0 (lower21 (GS f))) (read0 v) = inner ℝ f (read0 v)) ∧
      (∀ f v, inner ℝ (Q (lower21 (GT f))) (Q v) +
        inner ℝ (read0 (lower21 (GT f))) (read0 v) = inner ℝ f (read0 v)) ∧
      (∀ y v, inner ℝ (P (RL y)) (P v) +
        inner ℝ (read0 (RL y)) (read0 v) = inner ℝ y (P v)) ∧
      (∀ y, read0 (RR y) = Q (lower21 (GT y))) ∧
      ContinuousLinearMap.id ℝ actualRieszFirstBodyGraph - RL.comp P =
        lower21.comp (GS.comp actualRieszFirstBodyValue) ∧
      ContinuousLinearMap.id ℝ PeriodicBodyL2 - P.comp RR =
        actualRieszFirstBodyValue.comp (lower21.comp GT) ∧
      IsCompactOperator (ContinuousLinearMap.id ℝ actualRieszFirstBodyGraph - RL.comp P) ∧
      IsCompactOperator (ContinuousLinearMap.id ℝ PeriodicBodyL2 - P.comp RR) := by
  intro P Q
  obtain ⟨c,hc,hCoer⟩ :=
    same_retained_signed_body_operator_has_both_first_order_estimates
      epsilon hSign A hA B hB.continuous hSmall
  have hMax := same_retained_signed_body_operator_has_both_maximal_domains
    epsilon hSign A hA hAp B hB.continuous hSmall
  obtain ⟨d,hd,hReg⟩ := same_retained_signed_body_operator_has_both_second_order_gains
    epsilon hSign A hA hAp B hB hBp hSmall
  exact abstract_two_riesz_parametrices P Q read0 read0_injective lower21 lower21_injective
    c hc (fun v => (hCoer v).1) (fun v => (hCoer v).2)
    (fun u f => (hMax u f).1) (fun u f => (hMax u f).2) d hd.le
    (fun u v => (hReg u v).1) (fun u v => (hReg u v).2)
    actual_graph_compact_inclusions.1 actual_graph_compact_inclusions.2

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedBodyParametrices

end -- original noncomputable section
end -- isolated fragment
/- END preserved draft OriginalASDMeasuredPRO002SignedBodyParametrices.lean -/

/- BEGIN preserved draft OriginalASDMeasuredPRO002SignedTargetCoordinates.lean -/
section

noncomputable section
open Set Filter Function Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open scoped Topology ContDiff Manifold BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

open private cross_block_near_one block first low high H native_hodge_twice
  joinSix join_low restorationMatrix restore_vector_fixed fixed_vector_unique
  bodyEncode encode_coordinate restoreRows restore_scalar restore_form
  smooth_restore_rows hodge_entries_smooth halfCoordinate half_input full_ext
  project_selfdual_vector from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyHasItsExactTwelveSelfDualCoordinates
open private matrix_inverse_continuous_at_one from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension
open private wedge_value from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedTargetCoordinates
universe u

abbrev TargetG4 := Matrix (Fin 4) (Fin 4) ℝ
abbrev TargetG6 := Matrix (Fin 6) (Fin 6) ℝ
abbrev TargetTwelve := EuclideanSpace ℝ (Fin 3 × Fin 4)
abbrev TargetFull := WithLp 2 (EuclideanSpace ℝ (Fin 3) ×
  EuclideanSpace ℝ (Fin 3 × Fin 6))

def actualSignedHodge (g : TargetG4) (epsilon : ℝ) : TargetG6 :=
  epsilon • FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g

def actualSignedTargetCrossBlock (g : TargetG4) (epsilon : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := block (actualSignedHodge g epsilon)

def actualSignedTargetEncode : TargetFull →L[ℝ] TargetTwelve := bodyEncode

def actualSignedTargetRestore (g : TargetG4) (epsilon : ℝ) :
    TargetTwelve →L[ℝ] TargetFull :=
  restoreRows (restorationMatrix (actualSignedHodge g epsilon))

def ActualSignedSelfDual (g : TargetG4) (epsilon : ℝ) (y : TargetFull) : Prop :=
  ∀ i : Fin 3, actualSignedHodge g epsilon *ᵥ
    (fun l : Fin 6 => y.ofLp.2.ofLp (i,l)) = fun l => y.ofLp.2.ofLp (i,l)

/-- A single inverse-Gram tolerance makes the actual electric/magnetic
cross block invertible for both retained orientations. No orientation is
replaced, and the tolerance is chosen before the finite geometric atoms. -/
theorem same_retained_inverse_gram_bound_controls_both_signed_target_cross_blocks :
    ∃ delta > (0 : ℝ), delta < 1 / 16 ∧
      ∀ g : TargetG4, g.PosDef →
      (∀ i j : Fin 4, |(1 : TargetG4) i j - g⁻¹ i j| ≤ delta) →
      ∀ epsilon : ℝ, (epsilon = 1 ∨ epsilon = -1) →
        (actualSignedTargetCrossBlock g epsilon).det ≠ 0 := by
  classical
  obtain ⟨radius,hRadius,hGood⟩ := cross_block_near_one
  have hNear : ∀ᶠ A : TargetG4 in 𝓝 1, ‖A⁻¹ - 1‖ < radius := by
    have h := Metric.tendsto_nhds.mp matrix_inverse_continuous_at_one radius hRadius
    simpa only [inv_one,dist_eq_norm] using h
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let delta := min (r / 2) (1 / 32 : ℝ)
  have hDelta : 0 < delta := lt_min (by linarith) (by norm_num)
  have hDeltaR : delta < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨delta,hDelta,lt_of_le_of_lt (min_le_right _ _) (by norm_num),?_⟩
  intro g hPos hEntries epsilon hEpsilon
  have hInv : ‖g⁻¹ - 1‖ ≤ delta := by
    apply (Matrix.norm_le_iff hDelta.le).mpr
    intro i j
    simpa only [Matrix.sub_apply,Real.norm_eq_abs,abs_sub_comm] using hEntries i j
  have hMem : g⁻¹ ∈ Metric.ball (1 : TargetG4) r := by
    simpa only [Metric.mem_ball,dist_eq_norm] using hInv.trans_lt hDeltaR
  letI := hPos.isUnit.invertible
  have hGram : ‖g - 1‖ < radius := by
    have h : ‖(g⁻¹)⁻¹ - 1‖ < radius := hBall hMem
    simpa only [Matrix.inv_inv_of_invertible] using h
  have hBlock := hGood g hGram
  have hEpsilon0 : epsilon ≠ 0 := by rcases hEpsilon with rfl | rfl <;> norm_num
  change Matrix.det (epsilon • block (H g)) ≠ 0
  rw [Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hEpsilon0) hBlock

/-- The actual native Hodge involution gives the literal signed matrix
involution in the retained affine cover basis. This uses the original
orientation sign, including the negative case. -/
theorem same_actual_affine_cover_signed_hodge_is_an_involution
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (s : Completion.Surface disk)
      (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (L : Model 4 ≃L[ℝ] Model 4),
    let C := S.atlas.charts s
    let q := ASDAdjoint.coverPoint nu C.chart z
    let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
    let dir := fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z
      (L (EuclideanSpace.single i (1 : ℝ)))
    let epsilon := if 0 < ASDGeometry.orientationForm S.completion q dir then (1 : ℝ) else -1
    let g := affineCoverGram (CovariantSobolev.metricGram gc z.val) L
    actualSignedHodge g epsilon * actualSignedHodge g epsilon = 1 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro s z L C q gc dir epsilon g
  let e := L.trans (actualOriginalCoverNativeFrameEquiv S hGeom s z)
  let T2 := TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ
  let pair := fun l : Fin 6 => ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)]
  let read := fun (T : T2) (l : Fin 6) => T (pair l)
  let cov : Fin 4 → TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
    fun i => (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) i).comp e.symm.toContinuousLinearMap
  have hc (i j : Fin 4) : cov i (dir j) = if i = j then 1 else 0 := by
    change (e.symm (e (EuclideanSpace.single j (1 : ℝ)))).ofLp i = _
    rw [e.symm_apply_apply]
    simp [PiLp.single_apply]
  let wedge (k : Fin 6) : T2 :=
    KnotHolonomy.Dots.Development.ImmersedCobordism.realCovectorWedge (cov (ASDGeometry.pairFirst k)) (cov (ASDGeometry.pairSecond k))
  have hw (j k : Fin 6) : read (wedge k) j = if j = k then 1 else 0 := by
    change KnotHolonomy.Dots.Development.ImmersedCobordism.realCovectorWedge (cov (ASDGeometry.pairFirst k)) (cov (ASDGeometry.pairSecond k))
      ![dir (ASDGeometry.pairFirst j),dir (ASDGeometry.pairSecond j)] = _
    rw [wedge_value]
    simp only [hc]
    fin_cases j <;> fin_cases k <;> norm_num [ASDGeometry.pairFirst,ASDGeometry.pairSecond]
  have hSurj : Surjective read := by
    intro a
    refine ⟨∑ k : Fin 6, a k • wedge k,?_⟩
    funext j
    change (∑ k : Fin 6, a k • wedge k) (pair j) = a j
    calc
      _ = ∑ k : Fin 6, (a k • wedge k) (pair j) :=
        ContinuousAlternatingMap.sum_apply (fun k : Fin 6 => a k • wedge k) (pair j)
      _ = ∑ k : Fin 6, a k * read (wedge k) j := rfl
      _ = _ := by simp [hw,mul_ite]
  have hRead (T : T2) :
      read (ASDGeometry.hodgeAt S.completion S.metricData.metric q T) =
        actualSignedHodge g epsilon *ᵥ read T := by
    funext l
    have h := same_original_hodge_has_its_actual_affine_cover_row S hGeom s z L T l
    change ASDGeometry.hodgeAt S.completion S.metricData.metric q T (pair l) =
      epsilon • ∑ j : Fin 6, H g l j • T (pair j) at h
    rw [show read (ASDGeometry.hodgeAt S.completion S.metricData.metric q T) l =
      ASDGeometry.hodgeAt S.completion S.metricData.metric q T (pair l) by rfl,h]
    simp only [actualSignedHodge,Matrix.mulVec,dotProduct,Matrix.smul_apply,
      smul_eq_mul,Finset.mul_sum,mul_assoc,read]
  apply Matrix.ext_of_mulVec_single
  intro j
  obtain ⟨T,hT⟩ := hSurj (Pi.single j 1)
  rw [←hT,Matrix.one_mulVec,←Matrix.mulVec_mulVec,←hRead,←hRead,
    native_hodge_twice]

/-- Smooth, bounded target coordinates for the same signed Hodge matrix.
The two inverse identities hold at every point where that actual matrix is
an involution; no positive-orientation hypothesis is introduced. -/
theorem same_signed_target_has_its_exact_smooth_twelve_encode_restore
    (U Q : Set (Model 4)) (g : Model 4 → TargetG4) (epsilon : ℝ)
    (hG : ContDiffOn ℝ ∞ g U) (hPos : ∀ x ∈ U, (g x).PosDef)
    (hDet : ∀ x ∈ U, (actualSignedTargetCrossBlock (g x) epsilon).det ≠ 0)
    (hQ : IsCompact Q) (hQU : Q ⊆ U) :
    (∀ y i r, (actualSignedTargetEncode y).ofLp (i,r) =
      Fin.cases (y.ofLp.1.ofLp i)
        (fun j : Fin 3 => 2 * y.ofLp.2.ofLp (i,Fin.castAdd 3 j)) r) ∧
    ContDiffOn ℝ ∞ (fun x => actualSignedTargetRestore (g x) epsilon) U ∧
    (∃ C > (0 : ℝ), ∀ x ∈ Q, ‖actualSignedTargetRestore (g x) epsilon‖ ≤ C) ∧
    ∀ x ∈ U,
      actualSignedHodge (g x) epsilon * actualSignedHodge (g x) epsilon = 1 →
      (∀ a : TargetTwelve,
        ActualSignedSelfDual (g x) epsilon (actualSignedTargetRestore (g x) epsilon a) ∧
        actualSignedTargetEncode (actualSignedTargetRestore (g x) epsilon a) = a) ∧
      (∀ y : TargetFull, ActualSignedSelfDual (g x) epsilon y →
        actualSignedTargetRestore (g x) epsilon (actualSignedTargetEncode y) = y) := by
  have hSmooth : ContDiffOn ℝ ∞ (fun x => actualSignedTargetRestore (g x) epsilon) U := by
    apply smooth_restore_rows
    · intro i j
      exact contDiffOn_const.mul (hodge_entries_smooth
        (fun i j => contDiffOn_pi.mp (contDiffOn_pi.mp hG i) j) hPos i j)
    · exact hDet
  refine ⟨encode_coordinate,hSmooth,?_,?_⟩
  · obtain ⟨C,hC⟩ := hQ.exists_bound_of_continuousOn (hSmooth.continuousOn.mono hQU)
    exact ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun x hx => (hC x hx).trans (le_max_left _ _)⟩
  · intro x hx hSquare
    have hForm (a : TargetTwelve) (i : Fin 3) :
        (fun l => (actualSignedTargetRestore (g x) epsilon a).ofLp.2.ofLp (i,l)) =
          joinSix (fun j => halfCoordinate i j a)
            ((restorationMatrix (actualSignedHodge (g x) epsilon)).mulVec
              (fun j => halfCoordinate i j a)) :=
      restore_form (restorationMatrix (actualSignedHodge (g x) epsilon)) a i
    constructor
    · intro a
      refine ⟨?_,?_⟩
      · unfold ActualSignedSelfDual
        intro i
        rw [hForm a i]
        exact restore_vector_fixed hSquare (hDet x hx) (fun j => halfCoordinate i j a)
      · apply PiLp.ext
        rintro ⟨i,r⟩
        refine Fin.cases ?_ (fun j => ?_) r
        · rw [actualSignedTargetEncode,encode_coordinate]
          exact restore_scalar _ a i
        · rw [actualSignedTargetEncode,encode_coordinate]
          change 2 * (actualSignedTargetRestore (g x) epsilon a).ofLp.2.ofLp (i,low j) = _
          rw [congrFun (hForm a i) (low j),join_low,half_input]
          ring
    · intro y hy
      let a := actualSignedTargetEncode y
      apply full_ext
      · intro i
        change (restoreRows (restorationMatrix (actualSignedHodge (g x) epsilon))
          (bodyEncode y)).ofLp.1.ofLp i = y.ofLp.1.ofLp i
        rw [restore_scalar,encode_coordinate]
        rfl
      · intro i l
        let w := fun k : Fin 6 => y.ofLp.2.ofLp (i,k)
        have hw : actualSignedHodge (g x) epsilon *ᵥ w = w := hy i
        have hRest := restore_vector_fixed hSquare (hDet x hx) (fun j => halfCoordinate i j a)
        have hEq := fixed_vector_unique (hDet x hx) hRest hw (fun j => by
          rw [join_low,half_input]
          change (bodyEncode y).ofLp (i,j.succ) / 2 = _
          rw [encode_coordinate]
          change (2 * w (low j)) / 2 = w (low j)
          ring)
        exact (congrFun (hForm a i) l).trans (congrFun hEq l)

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedTargetCoordinates

end -- original noncomputable section
end -- isolated fragment
/- END preserved draft OriginalASDMeasuredPRO002SignedTargetCoordinates.lean -/

/- BEGIN preserved draft OriginalASDMeasuredPRO002RetainedAxisBodyParametrices.lean -/
section

noncomputable section
open Set Function Manifold Bundle MeasureTheory
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002OrdinaryAxisRetainedGeometry
open OriginalASDRegularSourcePRO002OrdinaryAxisNormalizedMetricIdentification
open OriginalASDRegularSourcePRO002HigherFullAxisAffineOrientation
open OriginalASDRegularSourcePRO002HigherFullAxisAffineSmoothData
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension
open OriginalASDRegularSourcePRO002HigherFullAxisRetainedSignedCoefficients
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
open OriginalASDMeasuredPRO002SignedBodyParametrices
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open scoped Topology ContDiff Manifold BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 250000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002RetainedAxisBodyParametrices
universe u

open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open private lattice openBox closedBox from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

/-- The retained original atom supplies its signed physical coefficients and
then both Riesz inverses for those very coefficients. The single admissible
delta is exposed before choosing the actual finite atlas. The original S.weight,
reference B, cutoff ci, center, L and compact cell are retained throughout. -/
theorem same_retained_axis_cell_supplies_its_actual_signed_periodic_parametrices :
    ∃ delta > (0 : ℝ), delta < 1 / 16 ∧
    ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (chi : ASDGeometry.Complement S.completion → ℝ),
      ActualAxisCutoffOnRetainedCell S delta chi →
    ∃ (s : Completion.Surface disk) (L : Model 4 ≃L[ℝ] Model 4)
      (radius : ℝ) (Vsmall : Set (Model 4)) (ci eta : Model 4 → ℝ),
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource S.completion nu C.chart
    let center := C.chart.chart.symm (Completion.surfaceMap disk s)
    let coord := fun x : Model 4 => center + L x
    let back := fun x : Model 4 => L.symm (x - center)
    let Uhat := coord ⁻¹' U
    let Q := Metric.closedBall center radius
    let Kc := back '' Q
    let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
    let g := fun x : Model 4 => affineCoverGram (CovariantSobolev.metricGram gc (coord x)) L
    0 < radius ∧ Q ⊆ U ∧
    ASDGeometry.normalProjection center = 0 ∧
    (∀ j : ℤ, MapsTo (ASDAdjoint.deckCoordinates nu j) Q Q) ∧
    0 < |LinearMap.det L.toLinearEquiv.toLinearMap| ∧
    Measure.map coord (volume : Measure (Model 4)) =
      ENNReal.ofReal (|LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹) • volume ∧
    IsCompact Kc ∧ Kc ⊆ Vsmall ∧
    IsOpen Vsmall ∧ closure Vsmall ⊆ Uhat ∩ openBox ∧
    ContDiff ℝ ∞ ci ∧ HasCompactSupport ci ∧
    tsupport ci ⊆ Metric.ball center radius ∧ tsupport (ci ∘ coord) ⊆ Kc ∧
    (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart,
      ci z.val = chi (ASDAdjoint.coverPoint nu C.chart z)) ∧
    (∀ (j : ℤ) z, z ∈ U → ci (ASDAdjoint.deckCoordinates nu j z) = ci z) ∧
    ContDiff ℝ ∞ eta ∧ HasCompactSupport eta ∧
    (∀ z, 0 ≤ eta z ∧ eta z ≤ 1) ∧
    tsupport eta ⊆ Metric.ball center radius ∧
    tsupport (eta ∘ coord) ⊆ Kc ∧
    tsupport ci ⊆ interior {z | eta z = 1} ∧
    (∀ (j : ℤ) z, eta (ASDAdjoint.deckCoordinates nu j z) = eta z) ∧
    ContDiffOn ℝ ∞ g Uhat ∧ (∀ x ∈ Uhat, (g x).PosDef) ∧
    (∀ x ∈ Vsmall, ∀ i j : Fin 4, |(1 : G4) i j - (g x)⁻¹ i j| ≤ delta) ∧
    ∃ epsilon : ℝ, (epsilon = 1 ∨ epsilon = -1) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart,
        z.val ∈ Metric.ball center radius →
        (if 0 < ASDGeometry.orientationForm S.completion (ASDAdjoint.coverPoint nu C.chart z)
          (fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z
            (L (EuclideanSpace.single i (1 : ℝ)))) then (1 : ℝ) else -1) = epsilon) ∧
      (∀ x ∈ Vsmall, (actualSignedTargetCrossBlock (g x) epsilon).det ≠ 0) ∧
    ∀ (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
      (f : Model 4 → ℝ),
      ASDAdjoint.CoverConnectionCondition S.bundle C S.adjoint
        S.reference.val.val S.nativeAdjoint B →
      ContDiffOn ℝ ∞ f U → (∀ z ∈ U, 0 < f z) →
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart,
        f z.val = S.weight (ASDAdjoint.coverPoint nu C.chart z)) →
    let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    let b := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
    let idx := fun c : Fin 3 => Fin.cast color_dimension.symm c
    let kappa := fun c d l : Fin 3 => b.repr
      (originalModelCommutatorBilinear (b (idx d)) (b (idx l))) (idx c)
    let Gamma := fun (x : Model 4) (j i o : Fin 4) =>
      (L.symm (originalCoverChristoffelLinear gc (coord x) (L (e j)) (L (e i)))).ofLp o
    let Aref := fun (x : Model 4) (c : Fin 3) (j : Fin 4) =>
      b.repr (originalModelAdjointCoefficientRecovery (B (coord x) (L (e j)))) (idx c)
    let phi := fun x => f (coord x)
    ∃ (Aper : Fin 4 → Model 4 → End) (Bper : Model 4 → End),
      ∃ (hAper : ∀ j, ContDiff ℝ ∞ (Aper j)) (hBper : ContDiff ℝ ∞ Bper),
      (∀ (n : Fin 4 → ℤ) x,
        (∀ j, Aper j (x + lattice n) = Aper j x) ∧ Bper (x + lattice n) = Bper x) ∧
      (∀ x ∈ Kc, (∀ j, Aper j x = signedPrincipal (g x) epsilon j) ∧
        Bper x = signedLowerCoefficient kappa g epsilon Gamma Aref phi x) ∧
      (∀ j x, ‖Aper j x - signedPrincipal 1 epsilon j‖ ≤ (1 / 16 : ℝ)) ∧
      let P := actualPeriodicFirstBodyOperator Aper (fun j => (hAper j).continuous)
        Bper hBper.continuous
      ∃ (RL RR : PeriodicBodyL2 →L[ℝ] actualRieszFirstBodyGraph),
        IsCompactOperator (ContinuousLinearMap.id ℝ actualRieszFirstBodyGraph - RL.comp P) ∧
        IsCompactOperator (ContinuousLinearMap.id ℝ PeriodicBodyL2 - P.comp RR) := by
  classical
  obtain ⟨deltaP,hDeltaP,hDeltaP16,hPeriod⟩ :=
    same_retained_inverse_gram_smallness_gives_its_signed_periodic_coefficients
  obtain ⟨deltaT,hDeltaT,_hDeltaT16,hCross⟩ :=
    same_retained_inverse_gram_bound_controls_both_signed_target_cross_blocks
  let delta := min deltaP deltaT
  have hDelta : 0 < delta := lt_min hDeltaP hDeltaT
  have hDelta16 : delta < 1 / 16 := (min_le_left _ _).trans_lt hDeltaP16
  refine ⟨delta,hDelta,hDelta16,?_⟩
  intro K disk nu omega S hGeom
  letI := S.completion.ambientT2
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro chi hAxis
  rcases hAxis with ⟨s,gOld,L,Vsmall,r,R,chi0,eta,ci,h⟩
  rcases h with ⟨hx0,hAxis0,hFx0,hPhysical,hGramSmooth,hGramPos,hUhatOpen,h0Uhat,
    hG0,hGhatSmooth,hGhatPos,hDet,hMap,hVOpen,h0V,hVCompact,hVUbox,hSmall,hr,hrR,
    hQCompact,hQU,hBackQ,hDeckQ,hChiSmooth,hEtaSmooth,h01,hPlateau,hChiEta,hEtaQ,
    hChiQ,hDeckChiEta,hCiSmooth,hDeckCi,hCiPhysical,hCiSupport,hCiCompact,
    hPhysicalSupport,hBackQCompact,hNormalizedSupport⟩
  refine ⟨s,L,R,Vsmall,ci,eta,?_⟩
  intro C U center coord back Uhat Q Kc gc g
  have hR : 0 < R := hr.trans hrR
  have hVsubset : Vsmall ⊆ Uhat := fun x hx => (hVUbox (subset_closure hx)).1
  have hVBox : Vsmall ⊆ openBox := fun x hx => (hVUbox (subset_closure hx)).2
  let oldGram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
    gOld.tensor z ((NormedSpace.fromTangentSpace z).symm (EuclideanSpace.single i (1 : ℝ)))
      ((NormedSpace.fromTangentSpace z).symm (EuclideanSpace.single j (1 : ℝ)))
  let oldNormalized : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun x i j =>
    ∑ a : Fin 4, ∑ b : Fin 4,
      (L (EuclideanSpace.single i (1 : ℝ))).ofLp a * oldGram (coord x) a b *
        (L (EuclideanSpace.single j (1 : ℝ))).ofLp b
  have hEq : EqOn oldNormalized g Uhat :=
    same_retained_axis_metric_has_its_literal_actual_normalized_gram S hGeom s gOld hPhysical center L
  have hNorm : oldNormalized 0 = 1 := by
    ext i j
    simpa only [oldNormalized,oldGram,coord,center,C,Matrix.one_apply] using
      congrFun (congrFun hG0 i) j
  obtain ⟨hActualZero,hActualSmooth,hActualPos,hActualSmall⟩ :=
    same_normalized_gram_equality_retains_the_original_cell_conditions
      oldNormalized g Uhat Vsmall delta hEq h0Uhat hVsubset hNorm hGhatSmooth hGhatPos hSmall
  have hCiBall : tsupport ci ⊆ Metric.ball center R := by
    have h := hCiSupport.trans hChiQ
    change tsupport ci ⊆ interior (Metric.closedBall center R) at h
    rw [interior_closedBall center hR.ne'] at h
    exact h
  have hEtaCompact : HasCompactSupport eta :=
    hQCompact.of_isClosed_subset (isClosed_tsupport eta) (hEtaQ.trans interior_subset)
  have hEtaBall : tsupport eta ⊆ Metric.ball center R := by
    have h := hEtaQ
    change tsupport eta ⊆ interior (Metric.closedBall center R) at h
    rw [interior_closedBall center hR.ne'] at h
    exact h
  have hEtaNormalized : tsupport (eta ∘ coord) ⊆ Kc := by
    intro x hx
    have h := tsupport_comp_subset_preimage eta
      (continuous_const.add L.continuous) hx
    refine ⟨coord x,interior_subset (hEtaQ h),?_⟩
    simp only [back,coord,add_sub_cancel_left,L.symm_apply_apply]
  refine ⟨hR,hQU,hAxis0,hDeckQ,hDet,hMap,hBackQCompact,hBackQ,hVOpen,hVUbox,hCiSmooth,hCiCompact,hCiBall,
    hNormalizedSupport,hCiPhysical,hDeckCi,hEtaSmooth,hEtaCompact,
    (fun z => (h01 z).2),hEtaBall,hEtaNormalized,hCiSupport.trans hChiEta,
    (fun j z => (hDeckChiEta j z).2),hActualSmooth,hActualPos,
    (fun x hx i j => hActualSmall i j x hx),?_⟩
  obtain ⟨epsilon,hEpsilon,hSquare,hSignSmooth,hSign⟩ :=
    same_original_affine_full_axis_hodge_sign_has_its_constant_smooth_extension
      S hGeom s center hAxis0 R hR (Metric.ball_subset_closedBall.trans hQU) L
  refine ⟨epsilon,hEpsilon,hSign,?_,?_⟩
  · intro x hx
    exact hCross (g x) (hActualPos x (hVsubset hx))
      (fun i j => (hActualSmall i j x hx).trans (min_le_right _ _)) epsilon hEpsilon
  intro B f hB hf hPos hValue e b idx kappa Gamma Aref phi
  obtain ⟨hUh,hGamma,hAref,hPhi,hPhiPos,hRecovery⟩ :=
    same_actual_affine_reference_christoffel_and_weight_coefficients_are_smooth
      S hGeom s B hB f hf hPos center L color_dimension
  obtain ⟨theta,hTheta,hThetaCompact,hThetaSupport,hTheta01,hThetaOne,
    Aper,Bper,hAper,hBper,hPeriodic,hLocal,hSmallPer⟩ :=
    hPeriod Vsmall Kc g epsilon kappa Gamma Aref phi hVOpen hBackQCompact hBackQ hVBox
      hEpsilon (hActualSmooth.mono hVsubset) (hGamma.mono hVsubset)
      (hAref.mono hVsubset) (hPhi.mono hVsubset)
      (fun x hx => ⟨hActualPos x (hVsubset hx),
        (fun i j => (hActualSmall i j x hx).trans (min_le_left _ _)),hPhiPos x (hVsubset hx)⟩)
  refine ⟨Aper,Bper,hAper,hBper,hPeriodic,?_,hSmallPer,?_⟩
  · intro x hx
    have hClosed : x ∈ closedBox := by
      intro i
      exact ⟨(hVBox (hBackQ hx) i).1.le,(hVBox (hBackQ hx) i).2.le⟩
    have hOne : theta x = 1 := show x ∈ {z | theta z = 1} from interior_subset (hThetaOne hx)
    obtain ⟨hA,hB⟩ := hLocal x hClosed
    constructor
    · intro j
      rw [hA j,hOne,one_smul]
      abel
    · rw [hB,hOne,one_smul]
  · intro P
    obtain ⟨GS,GT,RL,RR,_,_,_,_,_,_,hLeft,hRight⟩ :=
      same_retained_signed_body_operator_has_two_riesz_parametrices epsilon hEpsilon
        Aper hAper (fun j n x => (hPeriodic n x).1 j)
        Bper hBper (fun n x => (hPeriodic n x).2) hSmallPer
    exact ⟨RL,RR,hLeft,hRight⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002RetainedAxisBodyParametrices

end -- original noncomputable section
end -- isolated fragment
/- END preserved draft OriginalASDMeasuredPRO002RetainedAxisBodyParametrices.lean -/

/- BEGIN preserved draft OriginalASDRegularSourcePRO002HigherFullAxisActualAffineCoreRows.lean -/
section

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002HigherFullAxisCovariantRow
open OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows
open scoped Topology ContDiff Manifold ENNReal BigOperators Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisActualAffineCoreRows
universe u

open private oneSlot oneSlot_value composedTwoSlots from
  KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationHasItsActualPointwiseNativeRows

/-- The original weighted variation on the same InputCore has its actual
full-axis trace, exterior and Hodge rows in the exact unchanged linear L axes. The only scalar inputs are the
original weight's smoothness and orbifold-scalar property. The selected lift
equals the literal original raw read at every off-axis point; the actual
orientation sign is retained. Weight normalization and the completed row
extension are subsequent operations on these same representatives. -/
theorem same_original_weighted_core_has_its_actual_affine_full_axis_trace_exterior_and_hodge_rows
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
    ASDDomains.OrbifoldScalar S.bundle S.atlas S.weight →
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
      ∃ B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel,
        ASDAdjoint.CoverConnectionCondition S.bundle C S.adjoint
          S.reference.val.val S.nativeAdjoint B ∧
      ∀ (L : Model 4 ≃L[ℝ] Model 4),
      ∀ (k : ℕ) (a : ASDAdjoint.CovariantTensor S.bundle 1)
        (b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint k),
        let v := ASDLinearization.physicalVariation S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint k S.weight b
        ∃ (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4)
            ASDAdjoint.AdjointModel)
          (r0 : ASDAdjoint.CovariantTensor S.bundle 0) (F : ASDClosedGraph.TwoForm S.bundle),
          ContDiffOn ℝ ∞ theta (ASDGeometry.uniformizingSource S.completion nu C.chart) ∧
          (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart,
            theta z.val = actualOriginalNativeTensorRawCoverRead S.bundle C 1 v z.val) ∧
          ASDLinearization.ExteriorDerivativeRepresents S.bundle S.adjoint S.metricData.metric
            S.measure S.reference S.nativeAdjoint a v F ∧
          (∀ (q : P) (w : S.bundle.Fiber q),
            ASDAdjoint.AdjointFiber.toEnd _ (r0 q 0) w =
              ASDLinearization.negativeCodifferentialAction S.bundle S.adjoint S.metricData.metric
                S.reference S.nativeAdjoint a v q w) ∧
          ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart,
            let q := ASDAdjoint.coverPoint nu C.chart z
            let dir := fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z ((L (EuclideanSpace.single i (1 : ℝ))))
            let row := fun i j : Fin 4 =>
              actualOriginalCoverFirstJetTensor S hGeom s 1 B theta z.val
                  ![(L (EuclideanSpace.single i (1 : ℝ))),(L (EuclideanSpace.single j (1 : ℝ)))] +
                originalModelCommutatorBilinear
                  (actualOriginalNativeTensorRawCoverRead S.bundle C 1 a z.val
                    ![(L (EuclideanSpace.single i (1 : ℝ)))])
                  (theta z.val ![(L (EuclideanSpace.single j (1 : ℝ)))])
            C.fiberIsometry z (r0 q 0) =
                ∑ i : Fin 4, ∑ j : Fin 4, (affineCoverGram (CovariantSobolev.metricGram gc z.val) L)⁻¹ i j • row i j ∧
            (∀ i j : Fin 4,
              C.fiberIsometry z (F q ![dir i,dir j]) = row i j - row j i) ∧
            (∀ l : Fin 6,
              C.fiberIsometry z (ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q)
                  ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)]) =
                (if 0 < ASDGeometry.orientationForm S.completion q dir then (1 : ℝ) else -1) •
                  ∑ j : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
                    (affineCoverGram (CovariantSobolev.metricGram gc z.val) L) l j •
                      (row (ASDGeometry.pairFirst j) (ASDGeometry.pairSecond j) -
                        row (ASDGeometry.pairSecond j) (ASDGeometry.pairFirst j))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  intro hWeight hOrb s C gc
  obtain ⟨B,hB,hCov⟩ := same_original_rank_one_covariant_row_has_its_actual_full_cover_formula
    S hGeom s hP
  refine ⟨B,hB,?_⟩
  intro L k a b v
  obtain ⟨br,hBracket,_,hRows⟩ :=
    OriginalASDLinearizationHasItsActualPointwiseNativeRows.the_original_weighted_variation_has_actual_trace_and_exterior_rows_on_its_core S
  obtain ⟨_,r0,F,hTrace,hExterior,hF,hR0⟩ := hRows hWeight k a b
  have hv : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel v :=
    actual_original_native_smooth_tensor_scalar_mul S 1 S.weight b.val.val hWeight b.val.property.1
  have hvOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 v :=
    actual_original_orbifold_smooth_tensor_scalar_mul S 1 S.weight hOrb b.val.val b.property
  let theta := originalOrbifoldTensorLift S.bundle C 1 v (hvOrb s)
  have hComm (q : P) (x y : ASDAdjoint.Fiber S.bundle q) :
      br q x y = originalAdjointCommutator (S.bundle.Fiber q) x y := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro w
    exact hBracket q x y w
  let W : ASDAdjoint.CovariantTensor S.bundle 2 :=
    AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint v hv 1
  let block : ASDAdjoint.CovariantTensor S.bundle 2 :=
    fun q => composedTwoSlots (br q) (oneSlot (a q)) (oneSlot (v q))
  let R : ASDAdjoint.CovariantTensor S.bundle 2 := fun q => W q + block q
  have hBlock (q : P) (x y : Fin 1 → TangentSpace (𝓡 4) q) :
      block q (Fin.append x y) =
        originalAdjointCommutator (S.bundle.Fiber q) (a q x) (v q y) := by
    have hx : oneSlot (a q) (x 0) = a q x := by
      rw [oneSlot_value]
      apply congrArg (a q)
      funext i
      have hi := Fin.eq_zero i
      subst i
      rfl
    have hy : oneSlot (v q) (y 0) = v q y := by
      rw [oneSlot_value]
      apply congrArg (v q)
      funext i
      have hi := Fin.eq_zero i
      subst i
      rfl
    change br q (oneSlot (a q) (x 0)) (oneSlot (v q) (y 0)) = _
    rw [hx,hy,hComm]
  have hR (q : P) (x y : TangentSpace (𝓡 4) q) :
      R q ![x,y] = CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val v 1 q ![x,y] + br q (a q ![x]) (v q ![y]) := by
    change W q ![x,y] + br q (oneSlot (a q) x) (oneSlot (v q) y) = _
    rw [oneSlot_value,oneSlot_value]
    exact congrArg (fun t => t + br q (a q ![x]) (v q ![y]))
      (congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
        S.metricData.metric S.reference.val.val S.nativeAdjoint v hv 1 q) ![x,y])
  refine ⟨theta,r0,F,
    original_orbifold_tensor_lift_smooth S.bundle C 1 v (hvOrb s),
    fun z => (actual_original_native_tensor_raw_cover_read_eq_selected_lift
      S.bundle C 1 v (hvOrb s) z).symm,hF,hR0,?_⟩
  intro z q dir row
  have hRead (i j : Fin 4) :
      actualOriginalNativeTensorRawCoverRead S.bundle C 2 R z.val
        ![(L (EuclideanSpace.single i (1 : ℝ))),(L (EuclideanSpace.single j (1 : ℝ)))] = row i j := by
    have h := hCov v a hv (hvOrb s) block hBlock z
      ![(L (EuclideanSpace.single i (1 : ℝ)))] ![(L (EuclideanSpace.single j (1 : ℝ)))]
    have hArgs : Fin.append ![(L (EuclideanSpace.single i (1 : ℝ)))] ![(L (EuclideanSpace.single j (1 : ℝ)))] =
        ![(L (EuclideanSpace.single i (1 : ℝ))),(L (EuclideanSpace.single j (1 : ℝ)))] := by
      funext l
      fin_cases l <;> rfl
    rw [hArgs] at h
    exact h
  have hReadR (i j : Fin 4) : C.fiberIsometry z (R q ![dir i,dir j]) = row i j := by
    have h := hRead i j
    rw [actual_original_native_tensor_raw_cover_read_apply] at h
    have hArgs : (fun l : Fin 2 => ASDAdjoint.coverTangent nu C.chart z
        (![(L (EuclideanSpace.single i (1 : ℝ))),(L (EuclideanSpace.single j (1 : ℝ)))] l)) = ![dir i,dir j] := by
      funext l
      fin_cases l <;> rfl
    rw [hArgs] at h
    exact h
  have hTraceR : r0 q 0 = ∑ i : Fin 4, ∑ j : Fin 4,
      (CovariantSobolev.metricGram S.metricData.metric q)⁻¹ i j •
        R q ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j] := by
    simpa only [hR] using hTrace q
  have hFRead (i j : Fin 4) : C.fiberIsometry z (F q ![dir i,dir j]) = row i j - row j i := by
    have hFRow : F q ![dir i,dir j] = R q ![dir i,dir j] - R q ![dir j,dir i] := by
      simpa only [hR] using hExterior q (dir i) (dir j)
    rw [hFRow,map_sub,hReadR,hReadR]
  refine ⟨?_,hFRead,?_⟩
  · rw [hTraceR]
    have h := same_original_native_trace_has_its_actual_affine_cover_row S hGeom s R z L
    change C.fiberIsometry z (∑ i : Fin 4, ∑ j : Fin 4,
      (CovariantSobolev.metricGram S.metricData.metric q)⁻¹ i j •
        R q ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j]) =
      ∑ i : Fin 4, ∑ j : Fin 4, (affineCoverGram (CovariantSobolev.metricGram gc z.val) L)⁻¹ i j •
        actualOriginalNativeTensorRawCoverRead S.bundle C 2 R z.val
          ![(L (EuclideanSpace.single i (1 : ℝ))),(L (EuclideanSpace.single j (1 : ℝ)))] at h
    simpa only [hRead] using h
  · intro l
    have h := same_original_hodge_has_its_actual_affine_cover_row
      S hGeom s z L (F q) l
    have hc := congrArg (C.fiberIsometry z) h
    simp only [map_smul,map_sum] at hc
    change C.fiberIsometry z (ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q)
        ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)]) =
      (if 0 < ASDGeometry.orientationForm S.completion q dir then (1 : ℝ) else -1) •
        ∑ j : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
          (affineCoverGram (CovariantSobolev.metricGram gc z.val) L) l j •
            C.fiberIsometry z (F q ![dir (ASDGeometry.pairFirst j),dir (ASDGeometry.pairSecond j)]) at hc
    simpa only [hFRead] using hc

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisActualAffineCoreRows

end -- original noncomputable section
end -- isolated fragment
/- END preserved draft OriginalASDRegularSourcePRO002HigherFullAxisActualAffineCoreRows.lean -/

/- BEGIN preserved draft OriginalASDMeasuredPRO002ActualAffineNormalizedGraphRows.lean -/
section

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002RealizationFirstOrderBounds
open OriginalASDRegularSourcePRO002HigherFullAxisActualAffineCoreRows
open OriginalASDRegularSourcePRO002HigherFullAxisWeightNormalization
open OriginalASDRegularSourcePRO002HigherPhysicalRowRepresentatives
open scoped Topology ContDiff Manifold ENNReal BigOperators Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 180000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAffineNormalizedGraphRows
universe u

/-- Every original core graph pair, at every order, has the canonical physical
output representatives with the literal V004 weight normalized affine full-axis
trace, exterior and Hodge rows. The original input, both output Sobolev
vectors, reference connection, bundled metric and actual orientation sign
are retained. No preferred-frame measurability or native return is assumed. -/
theorem same_original_core_graph_has_its_actual_weight_normalized_affine_full_axis_rows
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion))
    (isR : Bool → Prop)
    (hRegular : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource S.completion nu C.chart
      let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
      ∃ f : Model 4 → ℝ,
        ContDiffOn ℝ ∞ f U ∧ (∀ z ∈ U, 0 < f z) ∧
        (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart,
          f z.val = S.weight (ASDAdjoint.coverPoint nu C.chart z)) ∧
      ∃ B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel,
        ASDAdjoint.CoverConnectionCondition S.bundle C S.adjoint
          S.reference.val.val S.nativeAdjoint B ∧
        ∀ (L : Model 4 ≃L[ℝ] Model 4) (k : ℕ) (a : ASDAdjoint.CovariantTensor S.bundle 1)
          (w : ASDLinearization.SourceSpace S.measure k × ASDLinearization.TargetSpace S.measure k),
          w ∈ ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint k S.weight a →
          ∃ (b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference S.nativeAdjoint k)
            (u0 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference.val.val S.nativeAdjoint 0 (k-1))
            (u2 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference.val.val S.nativeAdjoint 2 (k-1))
            (r0 : ASDAdjoint.CovariantTensor S.bundle 0) (F : ASDClosedGraph.TwoForm S.bundle),
            w.1 = ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
              S.reference.val.val S.nativeAdjoint 1 k b ∧
            w.2 = WithLp.toLp 2 (u0.val,u2.val) ∧
            ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference.val.val S.nativeAdjoint 0 (k-1) (fun _ => 1) u0
                (fun q => (S.weight q)⁻¹ • r0 q) ∧
            ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference.val.val S.nativeAdjoint 2 (k-1) (fun _ => 1) u2
                (fun q => (S.weight q)⁻¹ •
                  (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F q).toContinuousMultilinearMap) ∧
            let theta := originalOrbifoldTensorLift S.bundle C 1 b.val.val (b.property s)
            ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart,
              let q := ASDAdjoint.coverPoint nu C.chart z
              let dir := fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z ((L (EuclideanSpace.single i 1)))
              let row := fun i j : Fin 4 =>
                actualOriginalCoverFirstJetTensor S hGeom s 1 B theta z.val
                    ![(L (EuclideanSpace.single i 1)),(L (EuclideanSpace.single j 1))] +
                  originalModelCommutatorBilinear
                    (actualOriginalNativeTensorRawCoverRead S.bundle C 1 a z.val
                      ![(L (EuclideanSpace.single i 1))])
                    (theta z.val ![(L (EuclideanSpace.single j 1))]) +
                  (f z.val)⁻¹ • actualCoverFirstJetScalarSymbol 1
                    (fderiv ℝ f z.val) (theta z.val)
                    ![(L (EuclideanSpace.single i 1)),(L (EuclideanSpace.single j 1))]
              (S.weight q)⁻¹ • C.fiberIsometry z (r0 q 0) =
                  ∑ i : Fin 4, ∑ j : Fin 4, (OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows.affineCoverGram (CovariantSobolev.metricGram gc z.val) L)⁻¹ i j • row i j ∧
              (∀ i j : Fin 4,
                (S.weight q)⁻¹ • C.fiberIsometry z (F q ![dir i,dir j]) = row i j - row j i) ∧
              (∀ l : Fin 6,
                (S.weight q)⁻¹ • C.fiberIsometry z
                    (ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q)
                      ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)]) =
                  (if 0 < ASDGeometry.orientationForm S.completion q dir then (1 : ℝ) else -1) •
                    ∑ j : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
                      (OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows.affineCoverGram (CovariantSobolev.metricGram gc z.val) L) l j •
                      (row (ASDGeometry.pairFirst j) (ASDGeometry.pairSecond j) -
                        row (ASDGeometry.pairSecond j) (ASDGeometry.pairFirst j))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  intro s C U gc
  obtain ⟨f,hf,hPos,hValue,hDeck,hInv,hLog,hNormalize⟩ :=
    same_regular_weight_normalizes_its_actual_full_axis_covariant_row S hGeom isR hRegular s
  obtain ⟨B,hB,hCore⟩ :=
    same_original_weighted_core_has_its_actual_affine_full_axis_trace_exterior_and_hodge_rows
      S hGeom hP hRegular.1.1
      (same_regular_weight_and_reciprocal_are_original_orbifold_scalars S isR hRegular).1 s
  refine ⟨f,hf,hPos,hValue,B,hB,?_⟩
  intro L k a w hw
  have hWeightNe (q : P) : S.weight q ≠ 0 := (hRegular.1.2.1 q).1.ne'
  obtain ⟨b,u0,u2,hIn,hOut,hCanonical⟩ :=
    same_original_core_graph_has_its_canonical_normalized_physical_outputs
      S k S.weight hWeightNe a w hw
  obtain ⟨eta,r0,F,hEta,hEtaRead,hF,hR0,hRows⟩ := hCore L k a b
  have hR0' : ∀ (q : P) (t : S.bundle.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (r0 q Fin.elim0) t =
        ASDLinearization.negativeCodifferentialAction S.bundle S.adjoint S.metricData.metric
          S.reference S.nativeAdjoint a
          (ASDLinearization.physicalVariation S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint k S.weight b) q t := by
    intro q t
    have hEmpty : (Fin.elim0 : Fin 0 → TangentSpace (𝓡 4) q) = 0 := Subsingleton.elim _ _
    simpa only [hEmpty] using hR0 q t
  obtain ⟨hPhys0,hPhys2⟩ := hCanonical r0 F hF hR0'
  refine ⟨b,u0,u2,r0,F,hIn,hOut,hPhys0,hPhys2,?_⟩
  intro theta z q dir row
  let weightedRow := fun i j : Fin 4 =>
    actualOriginalCoverFirstJetTensor S hGeom s 1 B eta z.val
        ![(L (EuclideanSpace.single i 1)),(L (EuclideanSpace.single j 1))] +
      originalModelCommutatorBilinear
        (actualOriginalNativeTensorRawCoverRead S.bundle C 1 a z.val ![(L (EuclideanSpace.single i 1))])
        (eta z.val ![(L (EuclideanSpace.single j 1))])
  have hNormalized (i j : Fin 4) : (f z.val)⁻¹ • weightedRow i j = row i j :=
    hNormalize B b.val.val b.property eta hEta hEtaRead z
      (actualOriginalNativeTensorRawCoverRead S.bundle C 1 a z.val ![(L (EuclideanSpace.single i 1))])
      ![(L (EuclideanSpace.single i 1)),(L (EuclideanSpace.single j 1))] ![(L (EuclideanSpace.single j 1))]
  obtain ⟨hTrace,hExt,hHodge⟩ := hRows z
  change C.fiberIsometry z (r0 q 0) = ∑ i : Fin 4, ∑ j : Fin 4,
    (OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows.affineCoverGram (CovariantSobolev.metricGram gc z.val) L)⁻¹ i j • weightedRow i j at hTrace
  change (∀ i j : Fin 4,
    C.fiberIsometry z (F q ![dir i,dir j]) = weightedRow i j - weightedRow j i) at hExt
  change (∀ l : Fin 6, C.fiberIsometry z
    (ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q)
      ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)]) =
      (if 0 < ASDGeometry.orientationForm S.completion q dir then (1 : ℝ) else -1) •
        ∑ j : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
          (OriginalASDRegularSourcePRO002HigherFullAxisAffineMetricRows.affineCoverGram (CovariantSobolev.metricGram gc z.val) L) l j •
          (weightedRow (ASDGeometry.pairFirst j) (ASDGeometry.pairSecond j) -
            weightedRow (ASDGeometry.pairSecond j) (ASDGeometry.pairFirst j))) at hHodge
  refine ⟨?_,?_,?_⟩
  · rw [← hValue z,hTrace]
    simp only [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_comm,hNormalized]
  · intro i j
    rw [← hValue z,hExt,smul_sub,hNormalized,hNormalized]
  · intro l
    rw [← hValue z,hHodge,smul_comm,Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_comm,smul_sub,hNormalized,hNormalized]

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAffineNormalizedGraphRows

end -- original noncomputable section
end -- isolated fragment
/- END preserved draft OriginalASDMeasuredPRO002ActualAffineNormalizedGraphRows.lean -/

