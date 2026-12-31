import Lean
import KnotHolonomy.ProofExecution20261113.OriginalSharpInteriorBodyTableCommutesWithItsNativeGaugeArrows
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.OriginalASDSmallGaugeHasItsActualNativeAdjointLogarithm
import KnotHolonomy.ProofExecution20261113.OriginalASDActualIntertwiningGaugeHasBothLiteralEndLimits
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientHasItsActualGaugeCovariance
import KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity
import KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceHasItsActualSpatialEndCurvature

noncomputable section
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
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 950000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalSharpInteriorBodyTableCommutesWithItsNativeGaugeArrows
open KnotHolonomy.Family.KnotComplement
open GaugeGeometry FlatCorrespondence
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act act_apply Gauge)
open scoped Matrix Matrix.Norms.Elementwise
attribute [local instance] LieRing.ofAssociativeRing

namespace KnotHolonomy.ProofExecution20261113.OriginalBothTimedEndLiftsIntertwineTheirActualCoreGauge
universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

open private adjointDirection act_affineLine adjoint_test_support adjointDirection_inv_cancel
  tracePairing_adjoint directionDifference tracePairing_difference inverse_matrix_mul from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientHasItsActualGaugeCovariance
open private endUnitary endUnitary_apply endSlice end_slice_smooth sliceParameter
  slice_off_axis slice_parameter_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
open private smooth_end_section_has_each_value boundary_inclusion_derivative_is_invertible from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
open private modelAction modelAction_apply modelAction_mul endPointExt endPointExt_eq
  endOffAxis_open endPointExt_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceHasItsActualSpatialEndCurvature
open private actual_su_in_unitary_frame from
  KnotHolonomy.ProofExecution20261113.OriginalASDSmallGaugeHasItsActualNativeAdjointLogarithm
open private OriginalSU2 op ofOp op_ofOp operatorMatrix operatorMatrix_comp operatorMatrix_id
  operatorMatrix_adjoint operatorMatrix_injective matrix_entry actual_su2_matrix_conditions from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction
open private actual_matrix_of_operator from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualIntertwiningGaugeHasBothLiteralEndLimits
open private originalFiberSmooth from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private genuine_intertwines physical_fiber_end rowAction_iff from
  KnotHolonomy.ProofExecution20261113.OriginalSharpInteriorBodyTableCommutesWithItsNativeGaugeArrows

/-- Same series, term by term, for arbitrary actual generators and parameters. -/
private theorem same_full_series {K : Representative} (P : WeightedFamily K) («π» : Perturbation)
    (g : SmoothGauge K) (A : SmoothConnection K) :
    seriesValue P «π» (act g A) = seriesValue P «π» A := by
  unfold seriesValue
  apply tsum_congr
  intro i
  unfold seriesTerm
  rw [KnotHolonomy.ProofExecution20261113.SameOutgoingBodyHolonomyHasItsActualGaugeInvariantAxialVelocity.actual_intrinsic_value_is_invariant_under_the_native_gauge (P.generator i) g A]

/- B2546:179–239 adjusted at the series hypothesis and its sole use. -/
private theorem actual_pairings_agree {K : Representative} {n : ℕ}
    {P : WeightedFamily K} (V : SmoothGradientOutput n P)
    (pi : Perturbation) (g : SmoothGauge K) (A T : SmoothConnection K)
    (hT : HasCompactSupport (testNormSquare n T)) :
    (∫ q, tracePairingDensity n (V.gradient pi (act g A)) (adjointDirection g T) q
      ∂patchedConeMeasure K (n : ℝ)) =
      ∫ q, tracePairingDensity n (V.gradient pi A) T q ∂patchedConeMeasure K (n : ℝ) := by
  have hAdj : HasCompactSupport (testNormSquare n (adjointDirection g T)) := by
    change IsCompact (tsupport (testNormSquare n (adjointDirection g T)))
    rw [adjoint_test_support]
    exact hT
  have hGauged := V.derivative pi (act g A) (adjointDirection g T) hAdj
  have hOriginal := V.derivative pi A T hT
  have hEq : ∀ t : ℝ, seriesValue P pi (affineLine A T t) =
      seriesValue P pi (affineLine (act g A) (adjointDirection g T) t) := by
    intro t
    rw [← act_affineLine]
    exact (same_full_series P pi g (affineLine A T t)).symm
  exact (hGauged.congr_of_eventuallyEq (Filter.Eventually.of_forall hEq)).unique hOriginal

private theorem whole_gradient_intertwines {K : Representative} {n : ℕ} (hn : (n : ℝ) ≠ 0)
    {P : WeightedFamily K} (V : SmoothGradientOutput n P)
    (pi : Perturbation) (g : SmoothGauge K) (A : SmoothConnection K) (p : Complement K)
    (u : TangentSpace (𝓡 3) p) :
    (V.gradient pi (act g A)).val p u =
      (g.val p : Matrix2) * (V.gradient pi A).val p u * ((g.val p)⁻¹ : SU2) := by
  let F := V.gradient pi (act g A)
  let G := V.gradient pi A
  let H := adjointDirection g G
  let D := directionDifference F H
  have hTests (T : SmoothConnection K) (hT : HasCompactSupport (testNormSquare n T)) :
      (∫ q, tracePairingDensity n D T q ∂patchedConeMeasure K (n : ℝ)) = 0 := by
    let T₀ := adjointDirection (Gauge.inv g) T
    have hT₀ : HasCompactSupport (testNormSquare n T₀) := by
      change IsCompact (tsupport (testNormSquare n (adjointDirection (Gauge.inv g) T)))
      rw [adjoint_test_support]
      exact hT
    have hT' : adjointDirection g T₀ = T := adjointDirection_inv_cancel g T
    have hTrace (q : Complement K) :
        tracePairingDensity n H T q = tracePairingDensity n G T₀ q := by
      rw [← hT']
      exact tracePairing_adjoint n g G T₀ q
    have hGradient := actual_pairings_agree V pi g A T₀ hT₀
    rw [hT'] at hGradient
    have hIntegral :
        (∫ q, tracePairingDensity n F T q ∂patchedConeMeasure K (n : ℝ)) =
          ∫ q, tracePairingDensity n H T q ∂patchedConeMeasure K (n : ℝ) :=
      hGradient.trans (integral_congr_ae (Filter.Eventually.of_forall fun q => (hTrace q).symm))
    have hFL2 := V.integrable pi (act g A) T hT
    have hGL2 := V.integrable pi A T₀ hT₀
    have hHL2 : Integrable (tracePairingDensity n H T) (patchedConeMeasure K (n : ℝ)) :=
      hGL2.congr (Filter.Eventually.of_forall fun q => (hTrace q).symm)
    have hDiff := funext (tracePairing_difference n F H T)
    change (∫ q, tracePairingDensity n (directionDifference F H) T q
      ∂patchedConeMeasure K (n : ℝ)) = 0
    rw [hDiff, integral_sub hFL2 hHL2, hIntegral, sub_self]
  have hZero :=
    @KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport.smoothForm_eval_zero_of_compact_tracePairings
      K n hn D Set.univ isOpen_univ (fun T hT _ => hTests T hT) p (Set.mem_univ p) u
  change F.val p u - H.val p u = 0 at hZero
  exact sub_eq_zero.mp hZero

private abbrev EndPoint := UnitS3 × Completion.PositiveTime
private abbrev BoundaryAt (K : Representative) (e : Bool) :=
  Complement (ASDGeometry.endKnot (K := K) e)

private theorem matrix_reads (A : SU2Model →L[ℂ] SU2Model) (z : SU2Model) :
    modelAction (operatorMatrix A) z = A z := by
  have hh : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (operatorMatrix A) = A :=
    operatorMatrix_injective (actual_matrix_of_operator (operatorMatrix A))
  exact congrArg (fun f : SU2Model →L[ℂ] SU2Model => f z) hh

private theorem framed_operator_is_special {G : Completion.Geometry disk} (E : FramedSU2Bundle.{u} disk G)
    (u : ASDConfiguration.SmoothGauge E)
    (q : ASDGeometry.Complement G) (L : E.Fiber q ≃ₗᵢ[ℂ] SU2Model)
    (A : SU2Model →L[ℂ] SU2Model) (hA : ∀ z, A z = L (u.map q (L.symm z))) :
    operatorMatrix A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hS := actual_su_in_unitary_frame L (E.bundle.determinant q.val)
    (E.bundle.determinant_nonzero q.val) (fun x => u.map q x) (u.hermitian q) (u.determinant q)
  have h : OriginalSU2 (ofOp A) := by
    constructor
    · intro z z'
      rw [op_ofOp,hA,hA]
      exact hS.1 z z'
    · intro z z'
      rw [op_ofOp,hA,hA]
      exact hS.2 z z'
  obtain ⟨hGram,hDet⟩ := (actual_su2_matrix_conditions (ofOp A)).mp h
  change (operatorMatrix (op (ofOp A))).det = 1 at hDet
  rw [op_ofOp] at hGram hDet
  apply Matrix.mem_specialUnitaryGroup_iff.mpr
  refine ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_,hDet⟩
  have hM := congrArg operatorMatrix hGram
  rw [operatorMatrix_comp,operatorMatrix_adjoint,operatorMatrix_id] at hM
  exact hM

private def ReadsGauge {G : Completion.Geometry disk} (E : FramedSU2Bundle.{u} disk G)
    (u : ASDConfiguration.SmoothGauge E) (side : Bool) (r : Completion.PositiveTime)
    (g : SmoothGauge (ASDGeometry.endKnot (K := K) side)) : Prop :=
  ∀ (p : EndPoint), p.2 = r →
    ∀ (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk))
      (s : E.Fiber (ASDGeometry.endPoint G side p hp)),
      let q := ASDGeometry.endPoint G side p hp
      let x := ASDGeometry.endBoundaryPoint G side p hp
      ASDReference.endCoefficient E side q (u.map q s) =
        modelAction (g.val x : Matrix2) (ASDReference.endCoefficient E side q s)

private theorem genuine_slice_gauge {G : Completion.Geometry disk} (E : FramedSU2Bundle.{u} disk G)
    (u : ASDConfiguration.SmoothGauge E) (side : Bool) (r : Completion.PositiveTime) :
    ∃ g : SmoothGauge (ASDGeometry.endKnot (K := K) side), ReadsGauge E u side r g := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  let B := BoundaryAt K side
  let q (x : B) := endSlice G side r x
  let L (x : B) : E.Fiber (q x) ≃ₗᵢ[ℂ] SU2Model :=
    endUnitary E side (sliceParameter side r x) (slice_off_axis G side r x)
  let A (x : B) : SU2Model →L[ℂ] SU2Model :=
    (L x).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((u.map (q x)).toContinuousLinearMap.comp
        (L x).symm.toContinuousLinearEquiv.toContinuousLinearMap)
  let g (x : B) : SU2 :=
    ⟨operatorMatrix (A x),framed_operator_is_special E u (q x) (L x) (A x) (fun _ => rfl)⟩
  let e := if side then E.outer else E.inner
  letI : e.IsLinear ℂ := by cases side <;> dsimp [e] <;> infer_instance
  letI : MemTrivializationAtlas e := by cases side <;> dsimp [e] <;> infer_instance
  let ep := e.pullback (FramedLine.complementInclusion G)
  letI : MemTrivializationAtlas ep := ⟨⟨e, inferInstance, rfl⟩⟩
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have hbase (x : B) : q x ∈ ep.baseSet := by
    change (q x).val ∈ e.baseSet
    let p := sliceParameter side r x
    let pe : UnitS3 × Completion.EndTime := (p.1, Completion.positiveTimeToEndTime p.2)
    cases side
    · exact E.inner_end ⟨pe, rfl⟩
    · exact E.outer_end ⟨pe, rfl⟩
  have hread (x : B) (w : E.Fiber (q x)) : (ep ⟨q x,w⟩).2 = L x w := by
    change _ = endUnitary E side (sliceParameter side r x) (slice_off_axis G side r x) w
    rw [← endUnitary_apply]
    cases side <;> rfl
  have hcol (x : B) (j : Fin 2) :
      ep.symmL ℂ (q x) (b j) = (L x).symm (b j) := by
    apply (L x).injective
    rw [(L x).apply_symm_apply, ← hread x, ep.symmL_apply (hbase x), ep.apply_mk_symm (hbase x)]
  have hq : ContMDiff (𝓡 3) (𝓡 4) ∞ q := end_slice_smooth G side r
  have heval (i j : Fin 2) : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞
      (fun t : B => (g t : Matrix2) i j) := by
    intro t
    let X (s : B) := ep.symmL ℂ (q s) (b j)
    have hcolSmooth : ContMDiffAt (𝓡 3) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun s : B => (⟨q s, X s⟩ : TotalSpace SU2Model E.Fiber)) t := by
      have hpt : (q t, b j) ∈ ep.target := ep.mem_target.mpr (hbase t)
      have h := (ep.contMDiffOn_symm (IB := 𝓡 4) (n := ∞)).contMDiffAt
        (ep.open_target.mem_nhds hpt)
      apply (h.comp t ((hq t).prodMk contMDiffAt_const)).congr_of_eventuallyEq
      refine .of_forall (fun s => ?_)
      change (⟨q s, X s⟩ : TotalSpace SU2Model E.Fiber) =
        ep.toOpenPartialHomeomorph.symm (q s, b j)
      rw [show X s = ep.symm (q s) (b j) from ep.symmL_apply (R := ℂ) (hbase s) (b j)]
      exact ep.mk_symm (hbase s) (b j)
    let y (s : B) : TotalSpace SU2Model E.Fiber := ⟨q s,u.map (q s) (X s)⟩
    have hy : ContMDiffAt (𝓡 3) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞ y t :=
      (u.smooth _).comp t hcolSmooth
    have hs : y t ∈ ep.source := ep.mem_source.mpr (hbase t)
    have hr := (((ep.contMDiffOn (IB := 𝓡 4) (n := ∞) (y t) hs).contMDiffAt
      (ep.open_source.mem_nhds hs)).comp t hy).snd
    let c := (EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ
    have hc : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun s : B => c (ep (y s)).2) t :=
      c.contDiff.contMDiff.contMDiffAt.comp t hr
    apply hc.congr_of_eventuallyEq
    refine .of_forall (fun s => ?_)
    have he := matrix_entry (ofOp (A s)) i j
    change operatorMatrix (op (ofOp (A s))) i j = op (ofOp (A s)) (b j) i at he
    rw [op_ofOp] at he
    change operatorMatrix (A s) i j = (ep ⟨q s,u.map (q s) (X s)⟩).2 i
    rw [he,hread s, show X s = _ from hcol s j]
    rfl
  have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun x : B => (g x : Matrix2)) := by
    apply contMDiff_pi_space.mpr
    intro i
    apply contMDiff_pi_space.mpr
    exact heval i
  refine ⟨⟨g,hsm⟩,?_⟩
  rintro ⟨y,t⟩ ht hp s
  change t = r at ht
  subst t
  let x := ASDGeometry.endBoundaryPoint G side (y,r) hp
  change ASDReference.endCoefficient E side (q x) (u.map (q x) s) =
    modelAction (operatorMatrix (A x)) (ASDReference.endCoefficient E side (q x) s)
  have hc (v : E.Fiber (q x)) : ASDReference.endCoefficient E side (q x) v = L x v :=
    endUnitary_apply E side (sliceParameter side r x) (slice_off_axis G side r x) v
  rw [hc,hc,matrix_reads]
  change _ = L x (u.map (q x) ((L x).symm (L x s)))
  rw [(L x).symm_apply_apply]

private theorem slice_read_smooth {G : Completion.Geometry disk} (E : FramedSU2Bundle.{u} disk G)
    (side : Bool) (s : ASDConfiguration.Section E) (hs : ASDConfiguration.SmoothSection E s)
    (p : EndPoint) (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)) :
    ContMDiffAt Completion.ambientEndModel 𝓘(ℝ,SU2Model) ∞ (ASDReference.endSection E side s) p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  let e := if side then E.outer else E.inner
  let ep := e.pullback (FramedLine.complementInclusion G)
  have hMem : MemTrivializationAtlas e := by dsimp only [e]; split <;> infer_instance
  letI : MemTrivializationAtlas ep := ⟨⟨e, hMem, rfl⟩⟩
  letI : e.IsLinear ℂ := by cases side <;> dsimp [e] <;> infer_instance
  let q := ASDGeometry.endPoint G side p hp
  have hBase : endPointExt G side q p ∈ ep.baseSet := by
    rw [endPointExt_eq G side q p hp]
    change ASDGeometry.openEndMap (d := disk) side p ∈ e.baseSet
    cases side
    · exact E.inner_end ⟨(p.1, Completion.positiveTimeToEndTime p.2), rfl⟩
    · exact E.outer_end ⟨(p.1, Completion.positiveTimeToEndTime p.2), rfl⟩
  have hFrame := (ep.contMDiffAt_section_iff (IB := 𝓡 4) hBase).mp (hs (endPointExt G side q p))
  apply (hFrame.comp p (endPointExt_smooth G side q p hp)).congr_of_eventuallyEq
  filter_upwards [(endOffAxis_open G side).mem_nhds hp] with j hj
  have hRead : ASDReference.endSection E side s j =
      ASDReference.endCoefficient E side (endPointExt G side q j) (s (endPointExt G side q j)) := by
    unfold ASDReference.endSection
    rw [dite_eq_left hj, endPointExt_eq G side q j hj]
  have hCoords (r : ASDGeometry.Complement G) (t : E.Fiber r) :
      ASDReference.endCoefficient E side r t = (ep ⟨r,t⟩).2 := by cases side <;> rfl
  exact hRead.trans (hCoords _ _)

private theorem column_product_rule {k : Representative} (g : SmoothGauge k)
    (ψ : Complement k → SU2Model) (x : Complement k) (v : TangentSpace (𝓡 3) x)
    (hψ : MDifferentiableAt (𝓡 3) 𝓘(ℝ,SU2Model) ψ x) :
    mvfderiv (𝓡 3) (fun p => modelAction (g.val p : Matrix2) (ψ p)) x v =
    modelAction (mvfderiv (𝓡 3) (fun p => (g.val p : Matrix2)) x v) (ψ x) +
    modelAction (g.val x : Matrix2) (mvfderiv (𝓡 3) ψ x v) := by
  have hg := (g.property x).mdifferentiableAt (by simp)
  have hm : MDifferentiableAt (𝓡 3) 𝓘(ℝ,SU2Model)
      (fun p => modelAction (g.val p : Matrix2) (ψ p)) x :=
    (modelAction.differentiable.comp_mdifferentiableAt hg).clm_apply hψ
  rw [mvfderiv_eq_chart_fderiv (𝓡 3) hm, mvfderiv_eq_chart_fderiv (𝓡 3) hg,
    mvfderiv_eq_chart_fderiv (𝓡 3) hψ]
  have hc := modelAction.fderiv_of_bilinear
    (differentiableAt_chart_of_mdifferentiableAt (𝓡 3) hg)
    (differentiableAt_chart_of_mdifferentiableAt (𝓡 3) hψ)
  have he := congrArg (fun L : Model 3 →L[ℝ] SU2Model => L v) hc
  simp only [add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,extChartAt_to_inv] at he
  first | exact he | exact he.trans (add_comm _ _)

private theorem recover_action (g : SU2) (A B D : Matrix2)
    (h : ∀ z : SU2Model,
      modelAction D z + modelAction B (modelAction (g : Matrix2) z) =
        modelAction (g : Matrix2) (modelAction A z)) :
    B = (g : Matrix2) * A * ((g⁻¹ : SU2) : Matrix2) - D * ((g⁻¹ : SU2) : Matrix2) := by
  have hstep : D + B * (g : Matrix2) = (g : Matrix2) * A := by
    apply Matrix.ext
    intro i j
    let col : SU2Model := WithLp.toLp 2 (fun k : Fin 2 => if k = j then (1 : ℂ) else 0)
    have hh : modelAction (D + B * (g : Matrix2)) col =
        modelAction ((g : Matrix2) * A) col := by
      rw [map_add,modelAction_mul,modelAction_mul]
      exact h col
    have hz := congrArg (fun v : SU2Model => v i) hh
    change (∑ k : Fin 2, (D + B * (g : Matrix2)) i k * col k) =
      (∑ k : Fin 2, ((g : Matrix2) * A) i k * col k) at hz
    simpa [col,mul_ite] using hz
  have hinv : (g : Matrix2) * ((g⁻¹ : SU2) : Matrix2) = 1 := by
    change ((g * g⁻¹ : SU2) : Matrix2) = 1
    simp
  rw [← hstep,add_mul,mul_assoc,hinv,mul_one]
  abel

private theorem slice_intertwining (S : ASDSetup.Raw.{u} disk ν omega)
    (A B : S.bundle.NativeConnection)
    (u : ASDConfiguration.SmoothGauge S.bundle)
    (hAB : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
      ∀ s : ASDConfiguration.Section S.bundle, ASDConfiguration.SmoothSection S.bundle s →
        ∀ q (w : TangentSpace (𝓡 4) q), B (fun y => u.map y (s y)) q w = u.map q (A s q w))
    (R : EndRestrictionOutput S A) (R' : EndRestrictionOutput S B)
    (e : Bool) (r : Completion.PositiveTime) (hr : 1 < r.val)
    (g : SmoothGauge (ASDGeometry.endKnot (K := K) e)) (hg : ReadsGauge S.bundle u e r g) :
    R'.connection e r hr = act g (R.connection e r hr) := by
  let G := S.completion
  let E := S.bundle
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := E.complexVectorBundle
  letI := originalFiberSmooth E
  apply Subtype.ext
  funext x
  apply ContinuousLinearMap.ext
  intro v
  rw [act_apply]
  let p := sliceParameter e r x
  have hp := slice_off_axis G e r x
  let q := ASDGeometry.endPoint G e p hp
  let d := mfderiv (𝓡 3) Completion.ambientEndModel (sliceParameter (K := K) e r) x v
  let inc : BoundaryAt K e → UnitS3 := Subtype.val
  have hi := (contMDiff_subtype_val (I := 𝓡 3)
    (U := complementOpen (ASDGeometry.endKnot (K := K) e)) (n := ∞) x).mdifferentiableAt (by simp)
  have hv : d = (mfderiv (𝓡 3) (𝓡 3) inc x v,0) := by
    unfold d sliceParameter
    rw [mfderiv_prodMk hi (mdifferentiableAt_const (c := r)), mfderiv_const]
    rfl
  have hv0 : d.2 = 0 := by rw [hv]
  have hSp : ASDGeometry.endSpatialVector G e p hp d = v := by
    rw [hv]
    exact (boundary_inclusion_derivative_is_invertible x).inverse_apply_self v
  let X := ASDGeometry.endVector G e p hp d
  let ψ (s : ASDConfiguration.Section E) (y : BoundaryAt K e) :=
    ASDReference.endSection E e s (sliceParameter e r y)
  have hSlice (s : ASDConfiguration.Section E) (hs : ASDConfiguration.SmoothSection E s) :
      MDifferentiableAt (𝓡 3) 𝓘(ℝ,SU2Model) (ψ s) x ∧
      mvfderiv (𝓡 3) (ψ s) x v =
        mvfderiv Completion.ambientEndModel (ASDReference.endSection E e s) p d := by
    have h1 := (slice_read_smooth E e s hs p hp).mdifferentiableAt (by simp)
    have h2 := (slice_parameter_smooth (K := K) e r x).mdifferentiableAt (by simp)
    have hvf : MDifferentiableAt Completion.ambientEndModel 𝓘(ℝ,SU2Model)
        (ASDReference.endSection E e s) (sliceParameter e r x) := h1
    have hd := mvfderiv_comp_apply x hvf h2 v
    exact ⟨hvf.comp x h2,hd⟩
  apply recover_action
  intro z
  obtain ⟨s,hs,hz⟩ := smooth_end_section_has_each_value E e p hp z
  let t : ASDConfiguration.Section E := fun y => u.map y (s y)
  have ht : ASDConfiguration.SmoothSection E t := u.smooth.comp hs
  have hψ : ψ t = fun y => modelAction (g.val y : Matrix2) (ψ s y) := by
    funext y
    unfold ψ ASDReference.endSection
    rw [dite_eq_left (slice_off_axis G e r y), dite_eq_left (slice_off_axis G e r y)]
    exact hg (sliceParameter e r y) rfl (slice_off_axis G e r y) _
  have h₁ := R.equation e r hr s hs p rfl hp d hv0
  have h₂ := R'.equation e r hr t ht p rfl hp d hv0
  rw [hSp] at h₁ h₂
  have hWork : ASDReference.endCoefficient E e q (B t q X) =
      modelAction (g.val x : Matrix2) (ASDReference.endCoefficient E e q (A s q X)) := by
    change ASDReference.endCoefficient E e q (B (fun y => u.map y (s y)) q X) = _
    rw [hAB s hs]
    exact hg p rfl hp _
  change ASDReference.endCoefficient E e q (A s q X) = _ +
    modelAction ((R.connection e r hr).val x v) (ψ s x) at h₁
  change ASDReference.endCoefficient E e q (B t q X) = _ +
    modelAction ((R'.connection e r hr).val x v) (ψ t x) at h₂
  change ψ s x = z at hz
  rw [← (hSlice s hs).2] at h₁
  rw [← (hSlice t ht).2] at h₂
  rw [h₂,h₁,hψ,column_product_rule g (ψ s) x v (hSlice s hs).1,hz,map_add] at hWork
  rw [add_right_comm, add_comm _ (modelAction (g.val x : Matrix2) (mvfderiv (𝓡 3) (ψ s) x v))] at hWork
  simp only [hz] at hWork
  exact add_left_cancel hWork

def ExpectedOriginalRestrictionAndGradientB3029 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    0 < ν → S.GeometryConditions →
    ∀ (u : ArrowCore S) (a a' : ConnCore S), coreArrow S u a a' →
    ∀ R : EndRestrictionOutput S (coreConnection S a),
    ∃ R' : EndRestrictionOutput S (coreConnection S a'),
      ∀ (e : Bool) (r : Completion.PositiveTime) (hr : 1 < r.val),
        ∃ g : SmoothGauge (ASDGeometry.endKnot (K := K) e),
          (∀ (p : UnitS3 × Completion.PositiveTime), p.2 = r →
            ∀ (hp : ASDGeometry.openEndMap (d := disk) e p ∉ range (Completion.surfaceMap disk))
              (s : S.bundle.Fiber (ASDGeometry.endPoint S.completion e p hp)),
              let q := ASDGeometry.endPoint S.completion e p hp
              let x := ASDGeometry.endBoundaryPoint S.completion e p hp
              ASDReference.endCoefficient S.bundle e q (u.val.map q s) =
                WithLp.toLp 2 (fun i => ∑ j : Fin 2,
                  (g.val x : Matrix2) i j * ASDReference.endCoefficient S.bundle e q s j)) ∧
          R'.connection e r hr = act g (R.connection e r hr) ∧
          ∀ (P : WeightedFamily (ASDGeometry.endKnot (K := K) e)) (V : SmoothGradientOutput ν P)
            («π» : Perturbation) (x : Complement (ASDGeometry.endKnot (K := K) e))
            (v : TangentSpace (𝓡 3) x),
            (V.gradient «π» (R'.connection e r hr)).val x v =
              (g.val x : Matrix2) * (V.gradient «π» (R.connection e r hr)).val x v *
                ((g.val x)⁻¹ : SU2)

theorem the_actual_core_gauge_conjugates_both_original_end_restrictions_and_their_whole_gradients :
    ExpectedOriginalRestrictionAndGradientB3029.{u} := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hν hG u a a' hu R
  obtain ⟨A,_,hA,_,_⟩ := actual_core_smooth_cartan_reads_the_same_weak_row S a
  obtain ⟨B,_,hB,_,_⟩ := actual_core_smooth_cartan_reads_the_same_weak_row S a'
  have h := genuine_intertwines S u a a' hu A B hA hB
  obtain ⟨R',_⟩ :=
    OriginalASDPerturbedCoreHasItsActualEndRestrictions.the_original_perturbed_core_has_its_actual_end_restrictions
      S hG a'
  refine ⟨R',?_⟩
  intro e r hr
  obtain ⟨g,hg⟩ := genuine_slice_gauge S.bundle u.val e r
  have hEq : R'.connection e r hr = act g (R.connection e r hr) := by
    apply slice_intertwining S _ _ u.val _ R R' e r hr g hg
    intro s hs q v
    have hRow := h s hs q v
    rw [hA,hB] at hRow
    exact hRow
  refine ⟨g,hg,hEq,?_⟩
  intro P V «π» x v
  rw [hEq]
  exact whole_gradient_intertwines (by exact_mod_cast hν.ne') V «π» g _ x v

private theorem scaled_velocity_intertwines (g : SU2) (A A' B B' : Matrix2) (a b : ℝ)
    (hA : A' = (g : Matrix2) * A * ((g⁻¹ : SU2) : Matrix2))
    (hB : B' = (g : Matrix2) * B * ((g⁻¹ : SU2) : Matrix2))
    (z : SU2Model) :
    modelAction (a • ((2 * Real.pi^2) • A') - b • ((2 * Real.pi^2) • B'))
      (modelAction (g : Matrix2) z) =
    modelAction (g : Matrix2) (modelAction (a • ((2 * Real.pi^2) • A) - b • ((2 * Real.pi^2) • B)) z) := by
  rw [← ContinuousLinearMap.comp_apply,← modelAction_mul,← ContinuousLinearMap.comp_apply,← modelAction_mul]
  simp only [hA,hB, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    mul_assoc, inverse_matrix_mul, mul_one]

private theorem positive_read_intertwines (S : ASDSetup.Raw.{u} disk ν omega)
    (u : ArrowCore S) (W : ASDClosedGraph.TwoForm S.bundle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let W' : ASDClosedGraph.TwoForm S.bundle := fun q =>
      (physicalFiberAction S (arrowRead S u).1 q q).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap (W q)
    ∀ q, readOriginalFullCurvature S
        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric W') q =
      rowAction S (arrowRead S u).1 q (readOriginalFullCurvature S
        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric W) q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro W' q
  apply (rowAction_iff S (arrowRead S u).1 _ _ q).mpr
  intro v
  let L := (physicalFiberAction S (arrowRead S u).1 q q).toContinuousLinearEquiv.toContinuousLinearMap
  have hw (w : Fin 2 → TangentSpace (𝓡 4) q) : W' q w = L (W q w) := rfl
  change _ = L _
  simp only [ASDClosedGraph.selfDualPart, ASDGeometry.hodgeAt, ASDGeometry.raisedCoefficient,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smulRight_apply,
    hw, map_smul,map_add,map_sum]

def ExpectedSignedLiftAndActualPhysicalRowB3029 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions →
    ∀ (u : ArrowCore S) (a a' : ConnCore S), coreArrow S u a a' →
    ∀ (R : EndRestrictionOutput S (coreConnection S a)) («Π₀» : FamilyAt K)
      (V : ∀ e, SmoothGradientOutput ν («Π₀» e)) (path : Bool → ℝ → Perturbation)
      (W : ASDClosedGraph.TwoForm S.bundle),
      actualTimedLift S «Π₀» V path (coreConnection S a) R W →
      ∃ (R' : EndRestrictionOutput S (coreConnection S a')) (W' : ASDClosedGraph.TwoForm S.bundle),
        actualTimedLift S «Π₀» V path (coreConnection S a') R' W' ∧
        (∀ q (v : Fin 2 → TangentSpace (𝓡 4) q) (s : S.bundle.Fiber q),
          ASDAdjoint.AdjointFiber.toEnd _ (W' q v) (u.val.map q s) =
            u.val.map q (ASDAdjoint.AdjointFiber.toEnd _ (W q v) s)) ∧
        ∀ q, readOriginalFullCurvature S
            (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric W') q =
          rowAction S (arrowRead S u).1 q (readOriginalFullCurvature S
            (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric W) q)

theorem the_same_core_gauge_transports_the_actual_timed_end_lift_and_its_native_positive_read :
    ExpectedSignedLiftAndActualPhysicalRowB3029.{u} := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hν hG u a a' hu R «Π₀» V path W hW
  obtain ⟨R',hR⟩ := the_actual_core_gauge_conjugates_both_original_end_restrictions_and_their_whole_gradients S hν hG u a a' hu R
  let W' : ASDClosedGraph.TwoForm S.bundle := fun q =>
    (physicalFiberAction S (arrowRead S u).1 q q).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap (W q)
  have hconj (q : NativeP S) (v : Fin 2 → TangentSpace (𝓡 4) q) (s : S.bundle.Fiber q) :
      ASDAdjoint.AdjointFiber.toEnd _ (W' q v) (u.val.map q s) =
        u.val.map q (ASDAdjoint.AdjointFiber.toEnd _ (W q v) s) := by
    change ASDAdjoint.AdjointFiber.toEnd _
      (physicalFiberAction S (arrowRead S u).1 q q (W q v)) _ = _
    rw [physical_fiber_end]
    change u.val.map q (ASDAdjoint.AdjointFiber.toEnd _ (W q v)
      ((u.val.map q).symm (u.val.map q s))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨R',W',?_,hconj,positive_read_intertwines S u W⟩
  constructor
  · intro q hq
    apply ContinuousAlternatingMap.ext
    intro v
    change physicalFiberAction S (arrowRead S u).1 q q (W q v) = 0
    rw [hW.1 q hq]
    exact map_zero _
  intro e p ht hp v w z
  obtain ⟨g,hg,_,hGrad⟩ := hR e p.2 ht
  let q := ASDGeometry.endPoint S.completion e p hp
  let x := ASDGeometry.endBoundaryPoint S.completion e p hp
  let E := S.bundle
  let ζ := (u.val.map q).symm z
  let vN := ASDGeometry.endVector S.completion e p hp v
  let wN := ASDGeometry.endVector S.completion e p hp w
  let vS := ASDGeometry.endSpatialVector S.completion e p hp v
  let wS := ASDGeometry.endSpatialVector S.completion e p hp w
  let c := (g.val x : Matrix2)
  let F := ((V e).gradient (path e p.2.val) (R.connection e p.2 ht)).val x
  let F' := ((V e).gradient (path e p.2.val) (R'.connection e p.2 ht)).val x
  let j := ASDGeometry.signedEndVelocity e v
  let k := ASDGeometry.signedEndVelocity e w
  let C := j • ((2 * Real.pi^2) • F wS) - k • ((2 * Real.pi^2) • F vS)
  let C' := j • ((2 * Real.pi^2) • F' wS) - k • ((2 * Real.pi^2) • F' vS)
  have hread (s : E.Fiber q) :
      ASDReference.endCoefficient E e q (u.val.map q s) =
        modelAction c (ASDReference.endCoefficient E e q s) := hg p rfl hp s
  have hbase : ASDReference.endCoefficient E e q (ASDAdjoint.AdjointFiber.toEnd _
        (W q ![vN,wN]) ζ) =
      modelAction C (ASDReference.endCoefficient E e q ζ) := hW.2 e p ht hp v w ζ
  have hz : z = u.val.map q ζ := ((u.val.map q).apply_symm_apply z).symm
  change ASDReference.endCoefficient E e q (ASDAdjoint.AdjointFiber.toEnd _
        (W' q ![vN,wN]) z) = modelAction C' (ASDReference.endCoefficient E e q z)
  rw [hz,hconj,hread,hread,hbase]
  exact (scaled_velocity_intertwines (g.val x) (F wS) (F' wS) (F vS) (F' vS) j k
    (hGrad _ (V e) _ x wS) (hGrad _ (V e) _ x vS) _).symm

#print axioms the_actual_core_gauge_conjugates_both_original_end_restrictions_and_their_whole_gradients
#print axioms the_same_core_gauge_transports_the_actual_timed_end_lift_and_its_native_positive_read

end KnotHolonomy.ProofExecution20261113.OriginalBothTimedEndLiftsIntertwineTheirActualCoreGauge
