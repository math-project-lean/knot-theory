import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasBuildsItsSameNativeSphereConnection
import KnotHolonomy.ProofExecution20261113.OriginalCyclicSphereQuotientKeepsItsSameAngularConnection
import KnotHolonomy.ProofExecution20261113.OriginalNativeSphereDeckLiftKeepsItsSameOrderedAxisConnection
import KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationReturnsItsCommonEnergyCoulombGauge
import KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationGaugesHaveTheirActualCompactLimits
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive
import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasHasItsActualSmoothPositiveCocycle
import KnotHolonomy.ProofExecution20261113.OriginalCountableAffineCoulombAtlasBuildsItsActualNativeConnection
import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasSameSphereDeckLiftType

noncomputable section
open Set Filter MeasureTheory Matrix Bundle Manifold KnotHolonomy.FullContracts20261013
open scoped _root_.Topology Manifold ENNReal ContDiff BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasLiftsItsSameDeckActionToTheSphereConnection

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open S4StereographicTransitionPositive (transition jacobian)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace traceNormal metricDelta sameTraceRead)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow actualAd matrixRead)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)
open OriginalMovedRescalingCombinesItsActualMetricAndForcing (nativeChristoffel)

open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)

open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)

open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf NativeCoulombStageBounds stageEnergy)
open OriginalStrongColorLimitRecoversItsActualNativeConnection (recoverNativeColorValue)

open OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit (actualCommonLimitCurvature)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup)

open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapGaugeValue overlapRelativeRow overlapRelativeSecondRow)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixOverlapJet onAmbient)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits (IsActualOverlapCompactExhaustion)

open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows (nativeLimitValue)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence (OverlapWindowLimit OverlapWindowLimitOf)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits (ExhaustedOverlapRowsOf)

set_option maxRecDepth 4096
set_option maxHeartbeats 16000000

open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit (stageCurvature)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows (nativeLimitOrderedJet)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeMatrixCurvature)
open ASDGeometry (pairFirst pairSecond complementaryPair)

open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (actualFiniteDeckLift)

open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy
  (dilatedConnection originalCurvature originalBallCurvatureEnergy)
open OriginalSmallEnergyCoulombDilationBranchIsActuallyClosed (GaugeJet)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (weakJet)
open OriginalBallMetricChoicesShareTheirActualFirstRows (normalFromGram)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualGaugeRows)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)




set_option maxHeartbeats 1300000


open OriginalCyclicSphereQuotientKeepsItsSameAngularConnection
  (the_actual_sphere_deck_action_has_its_native_group_laws_and_fixed_axis)
open OriginalNativeSphereDeckLiftKeepsItsSameOrderedAxisConnection
  (the_same_native_bundle_reads_its_actual_complex_chart_trivialization
    the_actual_deck_lift_preserves_the_same_native_fibers_and_determinant)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
  (normalRotation normalRotation_complex)
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open private spatialRotation spatialRotation_apply normalProjection_apply from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions

set_option backward.isDefEq.respectTransparency false

private abbrev SelectedSphere := RoundS4CyclicGeometry.S4
private abbrev SelectedFiber := ASDSectors.SU2Model
private abbrev SphereModel := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
private abbrev SphereI := 𝓘(ℝ, SphereModel)
private abbrev SphereFiberI := SphereI.prod 𝓘(ℝ, SelectedFiber)

private def selectedDeckAngle (ν : ℕ) (d : DeckGroup ν) : ℝ :=
  2 * Real.pi * ((Multiplicative.toAdd d).val : ℝ) / (ν : ℝ)

private def selectedSphereMove (ν : ℕ) (d : DeckGroup ν) (p : SelectedSphere) : SelectedSphere :=
  RoundS4CyclicGeometry.sphereRotate (selectedDeckAngle ν d) p

private theorem selectedNormalComplex (z : EuclideanSpace ℝ (Fin 2)) :
    (normalComplexCLM z).re = z 0 ∧ (normalComplexCLM z).im = z 1 := by
  change (Complex.orthonormalBasisOneI.repr.symm z).re = z 0 ∧
    (Complex.orthonormalBasisOneI.repr.symm z).im = z 1
  simp [Complex.orthonormalBasisOneI_repr_symm_apply, Complex.mul_re, Complex.mul_im]

private theorem selectedIntegerDeck (ν : ℕ) (k : ℤ) (x : E4) :
    integerDeck ν k x = RoundS4CyclicGeometry.normalRotate
      (2 * Real.pi * (k : ℝ) / (ν : ℝ)) x := by
  let t : ℝ := 2 * Real.pi * (k : ℝ) / (ν : ℝ)
  let z := ASDGeometry.normalProjection x
  let v := normalRotation (Circle.exp t) z
  have hc := normalRotation_complex (Circle.exp t) z
  have hre := congrArg Complex.re hc
  have him := congrArg Complex.im hc
  have hv₀ : v 0 = Real.cos t * x 2 - Real.sin t * x 3 := by
    simpa only [v, Circle.coe_exp, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, selectedNormalComplex, z, normalProjection_apply] using hre
  have hv₁ : v 1 = Real.sin t * x 2 + Real.cos t * x 3 := by
    have h : v 1 = Real.cos t * x 3 + Real.sin t * x 2 := by
      simpa only [v, Circle.coe_exp, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, selectedNormalComplex, z, normalProjection_apply] using him
    rwa [add_comm] at h
  change spatialRotation (Circle.exp t) x = RoundS4CyclicGeometry.normalRotate t x
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · exact (spatialRotation_apply _ x).1
  · exact (spatialRotation_apply _ x).2.1
  · exact (spatialRotation_apply _ x).2.2.1.trans hv₀
  · exact (spatialRotation_apply _ x).2.2.2.trans hv₁

private theorem selectedDeckReads (ν : ℕ) [NeZero ν]
    (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4)
    (hO : ∀ (k : ℤ) x, O (Multiplicative.ofAdd (k : ZMod ν)) x = integerDeck ν k x)
    (d : DeckGroup ν) (x : E4) :
    RoundS4CyclicGeometry.normalRotate (selectedDeckAngle ν d) x = O d x := by
  let a := (Multiplicative.toAdd d).val
  have hCast : (↑(Int.ofNat a) : ZMod ν) = Multiplicative.toAdd d :=
    (Int.cast_natCast _).trans (ZMod.natCast_zmod_val (Multiplicative.toAdd d))
  have hd : Multiplicative.ofAdd ((Int.ofNat a : ℤ) : ZMod ν) = d :=
    congrArg Multiplicative.ofAdd hCast
  rw [← hd, hO, selectedIntegerDeck]
  congr 1
  simp [selectedDeckAngle, a]

private def selectedChartMap (i : Bool) : E4 → SelectedSphere :=
  if i then RoundS4CyclicGeometry.chartInfinity else RoundS4CyclicGeometry.chartZero

private def selectedChartRead (i : Bool) (p : SelectedSphere) : E4 :=
  if i then RoundS4CyclicGeometry.chartInfinityOPH p else RoundS4CyclicGeometry.chartZeroOPH p

private def selectedWindow (R : ℝ) (i : Bool) : Set E4 :=
  if i then Metric.ball (0 : E4) (R * (3 / 32)) else Metric.ball (0 : E4) (32 / R)

private def selectedChartSet (R : ℝ) (i : Bool) : Set SelectedSphere :=
  if i then RoundS4CyclicGeometry.chartInfinity '' Metric.ball (0 : E4) (R * (3 / 32))
  else RoundS4CyclicGeometry.chartZero '' Metric.ball (0 : E4) (32 / R)

private theorem selectedChartSet_image (R : ℝ) (i : Bool) :
    selectedChartSet R i = selectedChartMap i '' selectedWindow R i := by
  cases i <;> rfl

private theorem selectedChart_inverse (i : Bool) (x : E4) :
    selectedChartRead i (selectedChartMap i x) = x := by
  cases i
  · exact RoundS4CyclicGeometry.chartZero_inverse x
  · exact RoundS4CyclicGeometry.chartInfinity_inverse x

private theorem selectedChart_rotate (ν : ℕ) [NeZero ν]
    (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4)
    (hO : ∀ (k : ℤ) x, O (Multiplicative.ofAdd (k : ZMod ν)) x = integerDeck ν k x)
    (d : DeckGroup ν) (i : Bool) (x : E4) :
    selectedSphereMove ν d (selectedChartMap i x) = selectedChartMap i (O d x) := by
  rw [← selectedDeckReads ν O hO d x]
  cases i
  · exact RoundS4CyclicGeometry.chartZero_equivariant (selectedDeckAngle ν d) x
  · exact RoundS4CyclicGeometry.chartInfinity_equivariant (selectedDeckAngle ν d) x

private theorem selectedChart_invariant (ν : ℕ) [NeZero ν]
    (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4)
    (hO : ∀ (k : ℤ) x, O (Multiplicative.ofAdd (k : ZMod ν)) x = integerDeck ν k x)
    (oneMove : ∀ p, selectedSphereMove ν 1 p = p)
    (mulMove : ∀ d e p, selectedSphereMove ν (d * e) p =
      selectedSphereMove ν d (selectedSphereMove ν e p)) (R : ℝ) :
    (∀ d i p, p ∈ selectedChartSet R i ↔ selectedSphereMove ν d p ∈ selectedChartSet R i) ∧
    (∀ d i p, p ∈ selectedChartSet R i →
      selectedChartRead i (selectedSphereMove ν d p) = O d (selectedChartRead i p)) := by
  have hF (d : DeckGroup ν) (i : Bool) (p : SelectedSphere) :
      p ∈ selectedChartSet R i → selectedSphereMove ν d p ∈ selectedChartSet R i := by
    rw [selectedChartSet_image R i]
    rintro ⟨x, hx, rfl⟩
    refine ⟨O d x, ?_, (selectedChart_rotate ν O hO d i x).symm⟩
    cases i <;> simpa only [selectedWindow, ite_true, Bool.false_eq_true, ite_false,
      Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hx
  refine ⟨fun d i p => ⟨hF d i p, ?_⟩, ?_⟩
  · intro h
    have hBack := hF d⁻¹ i _ h
    rwa [← mulMove, inv_mul_cancel, oneMove] at hBack
  · intro d i p hp
    rw [selectedChartSet_image] at hp
    obtain ⟨x, _, rfl⟩ := hp
    rw [selectedChart_rotate ν O hO, selectedChart_inverse, selectedChart_inverse]

private noncomputable def selectedChartIndex (R : ℝ) (p : SelectedSphere) : Bool := by
  classical
  exact if p ∈ selectedChartSet R false then false else true

private def selectedChangeGauge (g : E4 → SU2) (i j : Bool) (p : SelectedSphere) : SU2 :=
  if i = j then 1
  else if i then (g (RoundS4CyclicGeometry.chartInfinityOPH p))⁻¹
  else g (RoundS4CyclicGeometry.chartInfinityOPH p)

private abbrev selectedAnnulus (R : ℝ) : Set E4 :=
  {x | R / 32 < ‖x‖ ∧ ‖x‖ < R * (3 / 32)}

private theorem selectedChangeGauge_rotate (ν ell : ℕ) [NeZero ν]
    (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4) (R : ℝ) (g : E4 → SU2)
    (hOverlap : selectedChartSet R false ∩ selectedChartSet R true =
      RoundS4CyclicGeometry.chartInfinity '' selectedAnnulus R)
    (hRead : ∀ d i p, p ∈ selectedChartSet R i →
      selectedChartRead i (selectedSphereMove ν d p) = O d (selectedChartRead i p))
    (hg : ∀ d y, y ∈ selectedAnnulus R → (g (O d y))⁻¹ =
      actualFiniteDeckLift ν ell d * (g y)⁻¹ * (actualFiniteDeckLift ν ell d)⁻¹) :
    ∀ d i j p, p ∈ selectedChartSet R i → p ∈ selectedChartSet R j →
      selectedChangeGauge g i j (selectedSphereMove ν d p) =
        actualFiniteDeckLift ν ell d * selectedChangeGauge g i j p * (actualFiniteDeckLift ν ell d)⁻¹ := by
  intro d i j p hi hj
  by_cases hij : i = j
  · subst j
    simp [selectedChangeGauge]
  have hTrue : p ∈ selectedChartSet R true := by
    cases i <;> cases j <;> simp_all
  have hFalse : p ∈ selectedChartSet R false := by
    cases i <;> cases j <;> simp_all
  have h := hRead d true p hTrue
  have hy : RoundS4CyclicGeometry.chartInfinityOPH p ∈ selectedAnnulus R := by
    have hp : p ∈ selectedChartSet R false ∩ selectedChartSet R true := ⟨hFalse, hTrue⟩
    rw [hOverlap] at hp
    obtain ⟨y, hy, rfl⟩ := hp
    rwa [RoundS4CyclicGeometry.chartInfinity_inverse]
  have he := hg d _ hy
  change RoundS4CyclicGeometry.chartInfinityOPH (selectedSphereMove ν d p) =
    O d (RoundS4CyclicGeometry.chartInfinityOPH p) at h
  cases i <;> cases j
  · exact (hij rfl).elim
  · simp only [selectedChangeGauge, Bool.false_eq_true, ite_false, h]
    have hinv := congrArg (fun z : SU2 => z⁻¹) he
    simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc] using hinv
  · simpa only [selectedChangeGauge, Bool.true_eq_false, ite_false, ite_true, h] using he
  · exact (hij rfl).elim



private abbrev SelectedBundle := ASDSectors.NativeSU2Bundle.{0} SelectedSphere
private abbrev SelectedRealCore := VectorBundleCore ℝ SelectedSphere SelectedFiber Bool
private abbrev SelectedComplexCore := VectorBundleCore ℂ SelectedSphere SelectedFiber Bool
private abbrev SelectedTotal (N : SelectedBundle) := Bundle.TotalSpace SelectedFiber N.Fiber
private abbrev SelectedReads (N : SelectedBundle) (W : Bool → Set SelectedSphere) :=
  ∀ i p, p ∈ W i → N.Fiber p ≃L[ℂ] SelectedFiber

private def selectedSmoothAtlas (N : SelectedBundle) (W : Bool → Set SelectedSphere)
    (read : SelectedReads N W) : Prop :=
  ∀ i, ∃ tr : OpenPartialHomeomorph (SelectedTotal N) (SelectedSphere × SelectedFiber),
    tr.source = {z | z.1 ∈ W i} ∧ tr.target = W i ×ˢ (Set.univ : Set SelectedFiber) ∧
    (∀ p (hp : p ∈ W i) (v : N.Fiber p), tr ⟨p,v⟩ = (p, read i p hp v)) ∧
    @ContMDiffOn ℝ _ (SphereModel × SelectedFiber) _ _ (ModelProd SphereModel SelectedFiber) _ SphereFiberI
      (SelectedTotal N) _ _ SelectedFiber _ _ SelectedFiber _ 𝓘(ℝ,SelectedFiber)
      SelectedFiber _ (chartedSpaceSelf SelectedFiber) ∞ (fun z => (tr z).2) tr.source ∧
    ∀ p : SelectedSphere, @ContMDiffOn ℝ _ (SphereModel × SelectedFiber) _ _
      (SphereModel × SelectedFiber) _ 𝓘(ℝ,SphereModel × SelectedFiber)
      (SphereModel × SelectedFiber) _ (chartedSpaceSelf (SphereModel × SelectedFiber))
      (SphereModel × SelectedFiber) _ _ (ModelProd SphereModel SelectedFiber) _ SphereFiberI
      (SelectedTotal N) _ _ ∞
      (fun z : SphereModel × SelectedFiber => tr.symm ((extChartAt SphereI p).symm z.1,z.2))
      {z : SphereModel × SelectedFiber | z.1 ∈ (extChartAt SphereI p).target ∧
        (extChartAt SphereI p).symm z.1 ∈ W i}

private theorem selected_read_change (N : SelectedBundle) (Zr : SelectedRealCore)
    (Zc : SelectedComplexCore) (W : Bool → Set SelectedSphere)
    (g : Bool → Bool → SelectedSphere → SU2) (read : SelectedReads N W)
    (hF : N.Fiber = Zr.Fiber) (hBase : Zc.baseSet = W)
    (hCoord : ∀ i j p v, Zc.coordChange i j p v = Matrix.toEuclideanLin (g i j p : Matrix2) v)
    (hRead : ∀ i p (hp : p ∈ W i),
      HEq (fun z : N.Fiber p => read i p hp z)
        (fun z : Zc.Fiber p => ((Zc.localTriv i) (⟨p,z⟩ : Zc.TotalSpace)).2)) :
    ∀ i j p hi hj v, read j p hj v = Matrix.toEuclideanLin (g i j p : Matrix2) (read i p hi v) := by
  rcases N with @⟨V, nV, iV, rV, tower, top, fB, cB, rB, smB, hSq, det, hDetNe, hDetNorm, hDetSmooth⟩
  dsimp only at hF hRead ⊢
  subst V
  intro i j p hi hj v
  have hReadAt (k : Bool) (hk : p ∈ W k) :
      read k p hk v = Zc.coordChange (Zc.indexAt p) k p v :=
    congrFun (eq_of_heq (hRead k p hk)) v
  have hi' : p ∈ Zc.baseSet i := by rw [hBase]; exact hi
  have hj' : p ∈ Zc.baseSet j := by rw [hBase]; exact hj
  have h := Zc.coordChange_comp (Zc.indexAt p) i j p ⟨⟨Zc.mem_baseSet_at p,hi'⟩,hj'⟩ v
  rw [hReadAt j hj, hReadAt i hi, ← hCoord]
  exact h.symm

private theorem selected_det_read (N : SelectedBundle) (Zr : SelectedRealCore)
    (Zc : SelectedComplexCore) (W : Bool → Set SelectedSphere)
    (Δ : SelectedFiber [⋀^Fin 2]→L[ℂ] ℂ) (read : SelectedReads N W)
    (hF : N.Fiber = Zr.Fiber) (hBase : Zc.baseSet = W)
    (hNorm : ∀ p, HEq (N.normedFiber p) (inferInstance : NormedAddCommGroup SelectedFiber))
    (hInner : ∀ p, HEq (N.hermitianFiber p) (inferInstance : InnerProductSpace ℂ SelectedFiber))
    (hDet : ∀ p, HEq (N.determinant p) Δ)
    (hΔ : ∀ v w : SelectedFiber, Δ ![v,w] = v 0 * w 1 - v 1 * w 0)
    (hTransition : ∀ i j p, p ∈ W i → p ∈ W j → ∀ v w : SelectedFiber,
      Δ ![Zc.coordChange i j p v, Zc.coordChange i j p w] = Δ ![v,w])
    (hRead : ∀ i p (hp : p ∈ W i),
      HEq (fun z : N.Fiber p => read i p hp z)
        (fun z : Zc.Fiber p => ((Zc.localTriv i) (⟨p,z⟩ : Zc.TotalSpace)).2)) :
    ∀ i p hp v w, N.determinant p ![v,w] =
      (read i p hp v) 0 * (read i p hp w) 1 - (read i p hp v) 1 * (read i p hp w) 0 := by
  rcases N with @⟨V, nV, iV, rV, tower, top, fB, cB, rB, smB, hSq, det, hDetNe, hDetNorm, hDetSmooth⟩
  dsimp only at hF hNorm hInner hDet hRead ⊢
  subst V
  have hn : nV = fun _ => inferInstanceAs (NormedAddCommGroup SelectedFiber) :=
    funext (fun p => eq_of_heq (hNorm p))
  subst nV
  have hI : iV = fun _ => inferInstanceAs (InnerProductSpace ℂ SelectedFiber) :=
    funext (fun p => eq_of_heq (hInner p))
  subst iV
  intro i p hp v w
  have hi : p ∈ W (Zc.indexAt p) := by
    rw [← hBase]
    exact Zc.mem_baseSet_at p
  have hDetp : det p = Δ := eq_of_heq (hDet p)
  have hReadPoint (s : Zc.Fiber p) :
      read i p hp s = Zc.coordChange (Zc.indexAt p) i p s :=
    congrFun (eq_of_heq (hRead i p hp)) s
  rw [hDetp, hReadPoint v, hReadPoint w, ← hΔ]
  exact (hTransition (Zc.indexAt p) i p hi hp v w).symm

private theorem selected_atlas_read (N : SelectedBundle) (Zr : SelectedRealCore)
    (Zc : SelectedComplexCore) (W : Bool → Set SelectedSphere)
    (read : SelectedReads N W) (sm : Zr.IsContMDiff SphereI ∞)
    (hF : N.Fiber = Zr.Fiber) (hTop : HEq N.totalTopology Zr.toTopologicalSpace)
    (hBundle : HEq N.fiberBundle Zr.fiberBundle)
    (hNorm : ∀ p, HEq (N.normedFiber p) (inferInstance : NormedAddCommGroup SelectedFiber))
    (hBase : Zr.baseSet = W) (hIndex : Zr.indexAt = Zc.indexAt)
    (hRows : ∀ i j p v, Zr.coordChange i j p v = Zc.coordChange i j p v)
    (hRead : ∀ i p (hp : p ∈ W i),
      HEq (fun z : N.Fiber p => read i p hp z)
        (fun z : Zc.Fiber p => ((Zc.localTriv i) (⟨p,z⟩ : Zc.TotalSpace)).2)) :
    selectedSmoothAtlas N W read := by
  rcases N with @⟨V, nV, iV, rV, tower, top, fB, cB, rB, smB, hSq, det, hDetNe, hDetNorm, hDetSmooth⟩
  dsimp only at hF hTop hBundle hNorm hRead ⊢
  subst V
  have hn : nV = fun _ => inferInstanceAs (NormedAddCommGroup SelectedFiber) :=
    funext (fun p => eq_of_heq (hNorm p))
  subst nV
  have ht : top = Zr.toTopologicalSpace := eq_of_heq hTop
  subst top
  have hb : fB = Zr.fiberBundle := eq_of_heq hBundle
  subst fB
  let _ : Zr.IsContMDiff SphereI ∞ := sm
  intro i
  let _ : MemTrivializationAtlas (Zr.localTriv i) := ⟨⟨i, rfl⟩⟩
  let t := Zr.localTriv i
  have hForw : ContMDiffOn SphereFiberI SphereFiberI ∞ t t.source :=
    Bundle.Trivialization.contMDiffOn (IB := SphereI) (n := ∞) (Zr.localTriv i)
  have hInv : ContMDiffOn SphereFiberI SphereFiberI ∞ t.toOpenPartialHomeomorph.symm t.target :=
    Bundle.Trivialization.contMDiffOn_symm (IB := SphereI) (n := ∞) (Zr.localTriv i)
  refine ⟨t.toOpenPartialHomeomorph, ?_, ?_, ?_, fun z hz => (hForw z hz).snd, ?_⟩
  · change {z : Zr.TotalSpace | z.1 ∈ Zr.baseSet i} = _
    rw [hBase]
  · change Zr.baseSet i ×ˢ (Set.univ : Set SelectedFiber) = _
    rw [hBase]
  · intro p hp v
    have hv : read i p hp v = Zc.coordChange (Zc.indexAt p) i p v :=
      congrFun (eq_of_heq (hRead i p hp)) v
    change (p, Zr.coordChange (Zr.indexAt p) i p v) = (p, read i p hp v)
    rw [hIndex, hRows, hv]
  intro p
  let c := extChartAt SphereI p
  let s : Set (SphereModel × SelectedFiber) := {z | z.1 ∈ c.target ∧ c.symm z.1 ∈ W i}
  have hFst : ContMDiffOn 𝓘(ℝ, SphereModel × SelectedFiber) 𝓘(ℝ, SphereModel) ∞ Prod.fst s :=
    (ContinuousLinearMap.fst ℝ SphereModel SelectedFiber).contDiff.contMDiff.contMDiffOn
  have hSnd : ContMDiffOn 𝓘(ℝ, SphereModel × SelectedFiber) 𝓘(ℝ, SelectedFiber) ∞ Prod.snd s :=
    (ContinuousLinearMap.snd ℝ SphereModel SelectedFiber).contDiff.contMDiff.contMDiffOn
  have hC : ContMDiffOn 𝓘(ℝ, SphereModel × SelectedFiber) SphereI ∞
      (fun z => c.symm z.1) s :=
    (contMDiffOn_extChartAt_symm (I := SphereI) (n := ∞) p).comp hFst (fun _ hz => hz.1)
  have hMap : MapsTo (fun z : SphereModel × SelectedFiber => (c.symm z.1,z.2)) s t.target := by
    intro z hz
    change c.symm z.1 ∈ Zr.baseSet i ∧ z.2 ∈ (Set.univ : Set SelectedFiber)
    exact ⟨by rw [hBase]; exact hz.2, Set.mem_univ _⟩
  exact hInv.comp (hC.prodMk hSnd) hMap

private theorem selectedDeck_native (ν ell : ℕ) [NeZero ν]
    (W : Bool → Set SelectedSphere) (idx : SelectedSphere → Bool)
    (g : Bool → Bool → SelectedSphere → SU2) (N : SelectedBundle)
    (Zr : SelectedRealCore) (Zc : SelectedComplexCore) (sm : Zr.IsContMDiff SphereI ∞)
    (Δ : SelectedFiber [⋀^Fin 2]→L[ℂ] ℂ)
    (hOne : ∀ p, selectedSphereMove ν 1 p = p)
    (hMul : ∀ d e p, selectedSphereMove ν (d * e) p = selectedSphereMove ν d (selectedSphereMove ν e p))
    (hSmooth : ∀ d, ContMDiff SphereI SphereI ∞ (selectedSphereMove ν d))
    (hFixed : ∀ p ∈ RoundS4CyclicGeometry.axis, ∀ d, selectedSphereMove ν d p = p)
    (hStable : ∀ d i p, p ∈ W i ↔ selectedSphereMove ν d p ∈ W i)
    (hGauge : ∀ d i j p, p ∈ W i → p ∈ W j →
      g i j (selectedSphereMove ν d p) = actualFiniteDeckLift ν ell d * g i j p * (actualFiniteDeckLift ν ell d)⁻¹)
    (hBC : Zc.baseSet = W) (hBR : Zr.baseSet = W)
    (hIC : Zc.indexAt = idx) (hIR : Zr.indexAt = idx)
    (hCC : ∀ i j p v, Zc.coordChange i j p v = Matrix.toEuclideanLin (g i j p : Matrix2) v)
    (hCR : ∀ i j p v, Zr.coordChange i j p v = Zc.coordChange i j p v)
    (hCore : Zr.toFiberBundleCore = Zc.toFiberBundleCore)
    (hF : N.Fiber = Zr.Fiber) (hTop : HEq N.totalTopology Zr.toTopologicalSpace)
    (hBundle : HEq N.fiberBundle Zr.fiberBundle) (hComplex : HEq N.complexVectorBundle Zc.vectorBundle)
    (hNorm : ∀ p, HEq (N.normedFiber p) (inferInstance : NormedAddCommGroup SelectedFiber))
    (hInner : ∀ p, HEq (N.hermitianFiber p) (inferInstance : InnerProductSpace ℂ SelectedFiber))
    (hDet : ∀ p, HEq (N.determinant p) Δ)
    (hΔ : ∀ v w : SelectedFiber, Δ ![v,w] = v 0 * w 1 - v 1 * w 0)
    (hTransition : ∀ i j p, p ∈ W i → p ∈ W j → ∀ v w : SelectedFiber,
      Δ ![Zc.coordChange i j p v,Zc.coordChange i j p w] = Δ ![v,w]) :
    ∃ (read : SelectedReads N W)
      (lift : ∀ d p, N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (selectedSphereMove ν d p)),
      let totalLift := fun d (q : SelectedTotal N) =>
        (⟨selectedSphereMove ν d q.1, lift d q.1 q.2⟩ : SelectedTotal N)
      (∀ i p (hp : p ∈ W i),
        HEq (fun z : N.Fiber p => read i p hp z)
          (fun z : Zc.Fiber p => ((Zc.localTriv i) (⟨p,z⟩ : Zc.TotalSpace)).2)) ∧
      (∀ d i p (hp : p ∈ W i) (hm : selectedSphereMove ν d p ∈ W i) v,
        read i (selectedSphereMove ν d p) hm (lift d p v) =
          Matrix.toEuclideanLin (actualFiniteDeckLift ν ell d : Matrix2) (read i p hp v)) ∧
      (∀ q, totalLift 1 q = q) ∧ (∀ d d' q, totalLift (d' * d) q = totalLift d' (totalLift d q)) ∧
      (∀ d, ContMDiff SphereFiberI SphereFiberI ∞ (totalLift d)) ∧
      ∀ d p v w, N.determinant (selectedSphereMove ν d p) ![lift d p v,lift d p w] = N.determinant p ![v,w] := by
  have hOpen (i : Bool) : IsOpen (W i) := by rw [← hBC]; exact Zc.isOpen_baseSet i
  have hCover (p : SelectedSphere) : p ∈ W (idx p) := by
    rw [← hBC, ← hIC]
    exact Zc.mem_baseSet_at p
  obtain ⟨read, hRead, hReadNorm⟩ :=
    the_same_native_bundle_reads_its_actual_complex_chart_trivialization W idx g hOpen hCover
      N Zr Zc hCore.symm hCC hBC hBR hIC hIR hF hTop hBundle hComplex hNorm hInner
  have hReadChange := selected_read_change N Zr Zc W g read hF hBC hCC hRead
  have hAtlas := selected_atlas_read N Zr Zc W read sm hF hTop hBundle hNorm hBR (hIR.trans hIC.symm) hCR hRead
  have hDetRead := selected_det_read N Zr Zc W Δ read hF hBC hNorm hInner hDet hΔ hTransition hRead
  obtain ⟨lift, hLift⟩ := the_actual_deck_lift_preserves_the_same_native_fibers_and_determinant
    ν ell hOne (fun d e p => hMul e d p) hSmooth hFixed W idx g hOpen hCover hStable hGauge N read
      hReadNorm hReadChange hAtlas hDetRead
  exact ⟨read, lift, hRead, hLift⟩



set_option maxHeartbeats 16000000

private theorem extend_selected_native_deck_parent
    (parent : OriginalObservedCountableAtlasBuildsItsSameNativeSphereConnection.ExpectedActualObservedCountableAtlasBuildsItsSameNativeSphereConnection) : ExpectedActualObservedCountableAtlasLiftsItsSameDeckActionToTheSphereConnection := by
  classical
  intro m basisColor ν ell _ K₀ O U θ g₀ A J M E₀ raw e d₀ F₀ ξ₀ observed cutoffMeasure
    hK₀ hO hU hUO hOK hθ hθBounds hθOne hgMeas hgRegular hgPositive hWeak hA hE₀ hRawBound
    hM hSource
  obtain ⟨XAtlas, trAtlas, εAtlas, δAtlas, EAtlas, QAtlas, C₃Atlas, C₆Atlas, C_secAtlas,
    hTrace, hClosed, hComplete, hεAtlas, hδAtlas, hEAtlas, hQAtlas, hC₃Atlas, hC₆Atlas,
    hCSecAtlas, hObservation⟩ :=
    parent
      m basisColor ν ell K₀ O U θ g₀ A J M E₀
      hK₀ hO hU hUO hOK hθ hθBounds hθOne hgMeas hgRegular hgPositive hWeak hA hE₀ hRawBound
      hM hSource
  refine ⟨XAtlas, trAtlas, εAtlas, δAtlas, EAtlas, QAtlas, C₃Atlas, C₆Atlas, C_secAtlas,
    hTrace, hClosed, hComplete, hεAtlas, hδAtlas, hEAtlas, hQAtlas, hC₃Atlas, hC₆Atlas,
    hCSecAtlas, ?_⟩
  intro x₀ a₀ budget z₀ radius₀ centered hx₀ hgAt ha₀ hBudget hgDeck hDeckA hz₀ hradius₀ hObserved
  obtain ⟨heRaw, s₀, mass, Nbase, cover, α, R, y, ρ,
    hs₀, hMassFinite, hMassSupport, hMassBound, hAtom, hMassWeak, hα, hαAtlas, hαAtom, hR,
    hCoverSmall, hCoverSub, hCover, hy, hρ, hPlateau, hBaseInt, hBaseChange,
    hBaseWindow, hBaseSmall, hBaseCover, hWindows, hCountable, hCore⟩ :=
    hObservation x₀ a₀ budget z₀ radius₀ hx₀ hgAt ha₀ hBudget hgDeck hDeckA hz₀ hradius₀ hObserved
  refine ⟨heRaw, s₀, mass, Nbase, cover, α, R, y, ρ,
    hs₀, hMassFinite, hMassSupport, hMassBound, hAtom, hMassWeak, hα, hαAtlas, hαAtom, hR,
    hCoverSmall, hCoverSub, hCover, hy, hρ, hPlateau, hBaseInt, hBaseChange,
    hBaseWindow, hBaseSmall, hBaseCover, hWindows, ?_, hCore⟩
  intro r hr hrUpper I K P
  obtain ⟨Odeck, z, offsets, localOrder, hLocalOrder, s, v, Ain, f,
    hDeckInteger, hDeckOne, hDeckMul, hCentersDeck, hCountCover, hEach, hAnchor⟩ :=
    hCountable r hr hrUpper
  refine ⟨Odeck, z, offsets, localOrder, hLocalOrder, s, v, Ain, f,
    hDeckInteger, hDeckOne, hDeckMul, hCentersDeck, hCountCover, hEach, ?_⟩
  obtain ⟨centers, offset, fAtlas, sAtlas, c₀, hc₀, t₀, r₀, β, L₀, v₀, Ain₀,
    localOrder₀, hLocalOrder₀, hCenters, ht₀, hr₀, hLowerPos, hβLower, hβUpper, hLimits₀, hEnergy₀,
    hBounds₀, hScale₀, hMetric₀, hFixed₀, hMoving₀, hEquiv₀, hGaugeDeck₀, hAin₀, hJin₀, hRaw₀,
    hWeakGauge₀, hGaugeSource₀, hChange₀, hCoverAll,
    r₁, start, L, hr₁, hStart, hSame, hDelay, hLimits, hNoneLimit, hMass, hNonflat, hPairs⟩ := hAnchor
  refine ⟨centers, offset, fAtlas, sAtlas, c₀, hc₀, t₀, r₀, β, L₀, v₀, Ain₀,
    localOrder₀, hLocalOrder₀, hCenters, ht₀, hr₀, hLowerPos, hβLower, hβUpper, hLimits₀, hEnergy₀,
    hBounds₀, hScale₀, hMetric₀, hFixed₀, hMoving₀, hEquiv₀, hGaugeDeck₀, hAin₀, hJin₀, hRaw₀,
    hWeakGauge₀, hGaugeSource₀, hChange₀, hCoverAll,
    r₁, start, L, hr₁, hStart, hSame, hDelay, hLimits, hNoneLimit, hMass, hNonflat, ?_⟩
  intro g T Uloc W stored u a Jdel h b jb H₁ H₂ ψ
  obtain ⟨hOpenReverse, hCoordinates, hCompose, hSU, hSelf, hTriple, Kex, C, hExhaust, hJets,
    r₂, startH, Lh, H, DH, hr₂, hNative, hOverlap, hHUnitary, hHSelf, hHTriple, hSmoothA, hSmoothH,
    hMassRefined, hNonflatRefined, hConnectionData⟩ := hPairs
  refine ⟨hOpenReverse, hCoordinates, hCompose, hSU, hSelf, hTriple, Kex, C, hExhaust, hJets,
    r₂, startH, Lh, H, DH, hr₂, hNative, hOverlap, hHUnitary, hHSelf, hHTriple, hSmoothA, hSmoothH,
    hMassRefined, hNonflatRefined, ?_⟩


  obtain ⟨hScale, hClassical, indexAt, hAt, hDensity, hConnection⟩ := hConnectionData
  refine ⟨hScale, hClassical, indexAt, hAt, ?_, hConnection⟩
  obtain ⟨hUphys, hRows, hConjugation, hGlue, hEnergyContinuous, hNonnegative,
    hWeakPullback, hIntegral, hAnchorIntegral, hq, hStage, hLocal, hCompact,
    hGlobal, hβ, hβGlobal, hEGlobal, hStagePlateau, hLimitPlateau, hSmallBalls,
    hαPositive, hαGlobal, hGlobalFrame⟩ := hDensity
  refine ⟨hUphys, hRows, hConjugation, hGlue, hEnergyContinuous, hNonnegative,
    hWeakPullback, hIntegral, hAnchorIntegral, hq, hStage, hLocal, hCompact,
    hGlobal, hβ, hβGlobal, hEGlobal, hStagePlateau, hLimitPlateau, hSmallBalls,
    hαPositive, hαGlobal, ?_⟩
  let centerAll : Option I → E4 := fun i => i.elim c₀ z
  let fChart (i : Option I) (x : E4) := centerAll i + r • x
  let p (i : Option I) (x : E4) := r⁻¹ • (x - centerAll i)
  let Uphys (i : Option I) := fChart i '' Uloc
  let C (i : Option I) : Fin 4 → E4 → V := nativeLimitValue basisColor (L i)
  let Bp (i : Option I) (k : Fin 4) (x : E4) := matrixRead (r⁻¹ • C i k (p i x))
  let h (i j : Option I) (x : E4) := H (i, j) (p i x)
  let Fcl (i : Option I) (x : E4) : Fin 4 → Fin 4 → V :=
    curvatureRow (fun k => C i k x) (fun d k => derivativeRow (C i k) d x)
  let Fv (i : Option I) (x : E4) (k l : Fin 4) : V := r⁻¹ ^ 2 • Fcl i (p i x) k l
  let fEnergy (x : E4) : ℝ := coordinateTwoSquare (Fv (indexAt x) x)
  obtain ⟨Gu, Av, hGu0, hGu, hGuGlue, hAv, hFrame, hFglobal, hFrows, hFenergy, hFintegrable,
    hDeckEnergy⟩ := hGlobalFrame
  refine ⟨Gu, Av, hGu0, hGu, hGuGlue, hAv, hFrame, hFglobal, hFrows, hFenergy, hFintegrable, ?_⟩
  let Fglobal (y : E4) (k l : Fin 4) := actualAd ((Gu (indexAt y) y)⁻¹) (Fv (indexAt y) y k l)
  obtain ⟨Oaxis, hSpatial, hLift, hLiftOne, hLiftMul, hConj, hOne, hMul,
    hTransport, hStageInv, hCases⟩ := hDeckEnergy
  refine ⟨Oaxis, hSpatial, hLift, hLiftOne, hLiftMul, hConj, hOne, hMul, hTransport, hStageInv, ?_⟩
  rcases hCases with hBounded | hFar
  · obtain ⟨sub, b, hSub, hOffTendsto, hLimOne, hLimMul, hLimUniform, hLimPres,
      hLimInv, hLimIntegral, hAxis, hMoving⟩ := hBounded
    refine Or.inl ⟨sub, b, hSub, hOffTendsto, hLimOne, hLimMul, hLimUniform, hLimPres,
      hLimInv, hLimIntegral, hAxis, ?_⟩
    obtain ⟨hPhysical, hSourcePoint, hIdentity, hComposition, hUniformMove, hOpen, hMoves,
      hStarts, hGaugeIdentity, hGaugeProduct, hGaugeRows⟩ := hMoving
    refine ⟨hPhysical, hSourcePoint, hIdentity, hComposition, hUniformMove, hOpen, hMoves,
      hStarts, hGaugeIdentity, hGaugeProduct, ?_⟩
    obtain ⟨hWeakGauge, hCommonRows, hWindow, rDeck, KDeck, startDeck, LDeck, liftLim, liftRows,
      hrDeck, hKDeck, hLDeck, hContDeck, hEqDeck, hSUDeck, hMoveId, hMoveProd,
      hLimId, hLimDiag, hLimProduct, hSmoothRows, hGlobalLift⟩ := hGaugeRows
    refine ⟨hWeakGauge, hCommonRows, hWindow, rDeck, KDeck, startDeck, LDeck, liftLim, liftRows,
      hrDeck, hKDeck, hLDeck, hContDeck, hEqDeck, hSUDeck, hMoveId, hMoveProd,
      hLimId, hLimDiag, hLimProduct, hSmoothRows, ?_⟩
    obtain ⟨Λ, hLiftPhysical, hΛSmooth, hΛOne, hΛMul, hΛRows, hOnAxis⟩ := hGlobalLift
    refine ⟨Λ, hLiftPhysical, hΛSmooth, hΛOne, hΛMul, hΛRows, ?_⟩
    obtain ⟨hAxisA, hAxisMatrix, hAxisOne, hAxisMul, hAxisRows, hAxisCurvature, hAxisASD,
      hAxisCovariance, hAxisEnergy, hCharacter, hRadial⟩ := hOnAxis
    refine ⟨hAxisA, hAxisMatrix, hAxisOne, hAxisMul, hAxisRows, hAxisCurvature, hAxisASD,
      hAxisCovariance, hAxisEnergy, hCharacter, ?_⟩
    obtain ⟨Q, P, Ru, Arad, hConjugator, hODE, hEndValue, hAtZero, hSmoothRu, hEquivariantRu,
      hSmoothRadial, hRadialRead, hRadialRows, hRadialCurvature, hInversion⟩ := hRadial
    refine ⟨Q, P, Ru, Arad, hConjugator, hODE, hEndValue, hAtZero, hSmoothRu, hEquivariantRu,
      hSmoothRadial, hRadialRead, hRadialRows, hRadialCurvature, ?_⟩
    obtain ⟨hInvolutive, hCommute, hInvSmooth, hInvCount, hInvRows, hInvCurv, hInvEnergy, hInvSmall,
      hAnnular⟩ := hInversion
    refine ⟨hInvolutive, hCommute, hInvSmooth, hInvCount, hInvRows, hInvCurv, hInvEnergy, hInvSmall, ?_⟩
    obtain ⟨X, tr, δg, ε, C, hTrace, hClosed, hComplete, hδg, hε, hC, hFamily⟩ := hAnnular
    refine ⟨X, tr, δg, ε, C, hTrace, hClosed, hComplete, hδg, hε, hC, ?_⟩
    intro shellScale hShellScale
    obtain ⟨sPatch, δPatch, centersShell, hsPatch, hsPatchUpper, hδPatch, hδScale,
      hCentersShell, hBand, hBallOuter, RPatch, hRPatch, hRPatchSmall, hDyadicCover,
      hDyadicPatches, hEnergyShell, N₀, Eboot, Zboot, Qboot, Cboot₃, Cboot₆, CbootSec,
      Csup, hEboot, hZboot, hQboot, hCboot₃, hCboot₆, hCbootSec, hCsup,
      Asmall, Usmall, hFixedPatches, hMovePatch, hMovePatchComp, hPatchLiftOne,
      hPatchLiftComp, hPatchJets, hPatchDecay, hOverlapLimits⟩ := hFamily shellScale hShellScale
    refine ⟨sPatch, δPatch, centersShell, hsPatch, hsPatchUpper, hδPatch, hδScale,
      hCentersShell, hBand, hBallOuter, RPatch, hRPatch, hRPatchSmall, hDyadicCover,
      hDyadicPatches, hEnergyShell, N₀, Eboot, Zboot, Qboot, Cboot₃, Cboot₆, CbootSec,
      Csup, hEboot, hZboot, hQboot, hCboot₃, hCboot₆, hCbootSec, hCsup,
      Asmall, Usmall, hFixedPatches, hMovePatch, hMovePatchComp, hPatchLiftOne,
      hPatchLiftComp, hPatchJets, hPatchDecay, ?_⟩
    obtain ⟨tShell, rowLim, htShell, htShellStart, hRowLimit, hRowOne, hRowComp, hRowAxis,
      hFrames⟩ := hOverlapLimits
    refine ⟨tShell, rowLim, htShell, htShellStart, hRowLimit, hRowOne, hRowComp, hRowAxis, ?_⟩
    obtain ⟨inner, outer, frame, hInner, hInnerHalf, hOuterOne, hOuterTwo, hOpenAnn,
      hSimply, hAnnDeck, hAnnCover, hFrameLocal, hFrameGlue, hFrameDeck, hAnnularRows⟩ := hFrames
    refine ⟨inner, outer, frame, hInner, hInnerHalf, hOuterOne, hOuterTwo, hOpenAnn,
      hSimply, hAnnDeck, hAnnCover, hFrameLocal, hFrameGlue, hFrameDeck, ?_⟩
    obtain ⟨Ntail, uAnn, aAnn, hAnnRows, hAnnDecay, hCut⟩ := hAnnularRows
    refine ⟨Ntail, uAnn, aAnn, hAnnRows, hAnnDecay, ?_⟩
    obtain ⟨cutRadius, hSphericalTrace, hTraceDecay, hFill⟩ := hCut
    refine ⟨cutRadius, hSphericalTrace, hTraceDecay, ?_⟩
    obtain ⟨cutoff, unitRead, hCutoffSmooth, hCutoffBounds, hCutoffZero, hCutoffOne,
      hUnitRead, hFillRows, hFillDecay, hExtension⟩ := hFill
    refine ⟨cutoff, unitRead, hCutoffSmooth, hCutoffBounds, hCutoffZero, hCutoffOne,
      hUnitRead, hFillRows, hFillDecay, ?_⟩
    obtain ⟨gap, radiusExt, outerField, hOutsideRows, hJoined⟩ := hExtension
    refine ⟨gap, radiusExt, outerField, hOutsideRows, ?_⟩
    obtain ⟨hPhysicalCut, hPhysicalPos, hMatch, hJoinedWeak, hJoinedDeck, hJoinedCurvature,
      hJoinedDecay, hSobolev⟩ := hJoined
    refine ⟨hPhysicalCut, hPhysicalPos, hMatch, hJoinedWeak, hJoinedDeck, hJoinedCurvature,
      hJoinedDecay, ?_⟩
    obtain ⟨X₂, tr₂, X₃, tr₃, P₃₂, εG, δG, CG, δW, EW, ZW, QW, C₃W, C₆W, CsecW,
      hTrace₂, hTrace₃, hClosed₂, hClosed₃, hComplete₂, hComplete₃, hSameTrace,
      hεG, hδG, hCG, hδW, hEW, hZW, hQW, hC₃W, hC₆W, hCsecW,
      hSmallRadius, hSoftening⟩ := hSobolev
    refine ⟨X₂, tr₂, X₃, tr₃, P₃₂, εG, δG, CG, δW, EW, ZW, QW, C₃W, C₆W, CsecW,
      hTrace₂, hTrace₃, hClosed₂, hClosed₃, hComplete₂, hComplete₃, hSameTrace,
      hεG, hδG, hCG, hδW, hEW, hZW, hQW, hC₃W, hC₆W, hCsecW,
      hSmallRadius, ?_⟩
    intro Rb hRb
    obtain ⟨Nsoft, soft, hSoftStart, hSoftRows, hSoftDecay, hSoftEnergy, hSmallCoulomb⟩ :=
      hSoftening Rb hRb
    refine ⟨Nsoft, soft, hSoftStart, hSoftRows, hSoftDecay, hSoftEnergy, ?_⟩
    intro hRbLe hEnergySmall
    obtain ⟨Ncg, v, U, a, a₄, a₁₂, hCoulombStart, hCoulombRows, hSelfDualDecay, hLimit⟩ :=
      hSmallCoulomb hRbLe hEnergySmall
    refine ⟨Ncg, v, U, a, a₄, a₁₂, hCoulombStart, hCoulombRows, hSelfDualDecay, ?_⟩
    obtain ⟨sC, w, w₄, hsC, hLimitStart, hValueWeak, hValueStrong, hJetWeak, hRead₄,
      hNorm₄, hLimitNormal, hLimitDelta, hLimitASD, hLimitDeck, hLimitCut, hRegular⟩ := hLimit
    refine ⟨sC, w, w₄, hsC, hLimitStart, hValueWeak, hValueStrong, hJetWeak, hRead₄,
      hNorm₄, hLimitNormal, hLimitDelta, hLimitASD, hLimitDeck, hLimitCut, ?_⟩
    intro hSmallW16
    obtain ⟨hNormSmall, hW16, Breg, hRegSmooth, hRegRows, hRegASD, hRegDeck, hCompare⟩ :=
      hRegular hSmallW16
    refine ⟨hNormSmall, hW16, Breg, hRegSmooth, hRegRows, hRegASD, hRegDeck, ?_⟩
    obtain ⟨Ncmp, Ccmp, Bseq, hCcmp, hComparisonJets, hSequenceLimit, hClutchLimit⟩ := hCompare
    refine ⟨Ncmp, Ccmp, Bseq, hCcmp, hComparisonJets, hSequenceLimit, ?_⟩
    obtain ⟨sT, Glim, hsT, hClutchStart, hGContinuous, hGUniform, hGSmooth, hGDeck,
      hGDerivative, hGRow, hGCurvature, hSphereLimit, hHomotopy, hClutchInverse,
      hClutchClass, hSphereData⟩ := hClutchLimit
    refine ⟨sT, Glim, hsT, hClutchStart, hGContinuous, hGUniform, hGSmooth, hGDeck,
      hGDerivative, hGRow, hGCurvature, hSphereLimit, hHomotopy, hClutchInverse,
      hClutchClass, ?_⟩
    obtain ⟨hOut, hInn, hCoverSphere, hOverlapSphere, hTransitionSphere, hInnerSmooth,
      hInnerASD, hGPhysical, hGPhysicalRow, hInnerCurvature, hClutchDeck, hClutchSphere, hBundleData⟩ :=
      hSphereData
    refine ⟨hOut, hInn, hCoverSphere, hOverlapSphere, hTransitionSphere, hInnerSmooth,
      hInnerASD, hGPhysical, hGPhysicalRow, hInnerCurvature, hClutchDeck, hClutchSphere, ?_⟩
    obtain ⟨hClutchSmooth, hClutchRow, Zr, Zc, hBC, hBR, hIC, hIR, hCC, hCR, hTransitionSmooth,
      hTransitionDet, hTransitionUnitary, aForm, hCoeff, hFormSmooth, hFormChange, hCore, sm, Δ,
      hΔ, hΔNe, hΔNorm, hΔTransition, N, hF, hTop, hBundle, hReal, hComplex, hNorm, hInnerProd,
      hRealNorm, hDet, A, hSmoothA, hLeibniz, hAZ⟩ := hBundleData
    refine ⟨hClutchSmooth, hClutchRow, Zr, Zc, hBC, hBR, hIC, hIR, hCC, hCR, hTransitionSmooth,
      hTransitionDet, hTransitionUnitary, aForm, hCoeff, hFormSmooth, hFormChange, hCore, sm, Δ,
      hΔ, hΔNe, hΔNorm, hΔTransition, N, hF, hTop, hBundle, hReal, hComplex, hNorm, hInnerProd,
      hRealNorm, hDet, A, hSmoothA, hLeibniz, hAZ, ?_⟩
    obtain ⟨hMoveOne, hMoveMul, hMoveFixed, _, hMoveSmooth⟩ :=
      the_actual_sphere_deck_action_has_its_native_group_laws_and_fixed_axis ν
    have hOne : ∀ p, selectedSphereMove ν 1 p = p := hMoveOne
    have hMul : ∀ d e p, selectedSphereMove ν (d * e) p =
        selectedSphereMove ν d (selectedSphereMove ν e p) := fun d e p => hMoveMul e d p
    obtain ⟨hStable, hChartRead⟩ := selectedChart_invariant ν Oaxis hSpatial hOne hMul Rb
    have hIndex (d : DeckGroup ν) (p : SelectedSphere) :
        selectedChartIndex Rb (selectedSphereMove ν d p) = selectedChartIndex Rb p := by
      have hh := hStable d false p
      by_cases hp : p ∈ selectedChartSet Rb false
      · simp only [selectedChartIndex, ite_eq_left (hh.mp hp), ite_eq_left hp]
      · simp only [selectedChartIndex, ite_eq_right (fun h => hp (hh.mpr h)), ite_eq_right hp]
    let g : E4 → SU2 := fun y => Glim (Rb⁻¹ • y)
    have hGauge := selectedChangeGauge_rotate ν ell Oaxis Rb g hOverlapSphere hChartRead hClutchDeck
    refine ⟨hOne, hMoveMul, hMoveSmooth, hMoveFixed, hStable, hChartRead, hIndex, hGauge, ?_⟩
    exact selectedDeck_native ν ell (selectedChartSet Rb) (selectedChartIndex Rb)
      (selectedChangeGauge g) N Zr Zc sm Δ hOne hMul hMoveSmooth hMoveFixed hStable hGauge
      hBC hBR hIC hIR hCC hCR hCore hF hTop hBundle hComplex hNorm hInnerProd hDet hΔ
      (fun i j p hi hj v w => (hΔTransition i j p hi hj v w).2)
  · exact Or.inr hFar


theorem the_actual_observed_countable_atlas_lifts_its_same_deck_action_to_the_sphere_connection : ExpectedActualObservedCountableAtlasLiftsItsSameDeckActionToTheSphereConnection :=
  extend_selected_native_deck_parent OriginalObservedCountableAtlasBuildsItsSameNativeSphereConnection.the_actual_observed_countable_atlas_builds_its_same_native_sphere_connection

end KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasLiftsItsSameDeckActionToTheSphereConnection

set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
