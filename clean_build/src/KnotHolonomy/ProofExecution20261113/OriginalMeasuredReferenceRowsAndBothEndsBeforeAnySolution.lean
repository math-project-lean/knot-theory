import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredRegularSourceFredholm
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedCarriersSupplyTheirSameFredholmSourceCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDHasItsActualSignedPhysicalEndCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.OriginalTheSelectedPhysicalSolutionEntersItsHighOrbitWithoutNewJetData
import Pro002V004.OriginalActualBodyLowAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedBorelRawSuppliesItsActualFredholmTargetRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open ASDSectors KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
open KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSmallGaugeAndCoulombSlice KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002RealizationHigherWeightCore
open OriginalASDSelectedSourceUsesItsActualFrames

open OriginalASDRegularSourcePRO002RealizationNormalizedRowNorm
open Pro002V004.OriginalActualCutoffLocalSlot
open OriginalASDMeasuredPRO002ActualGlobalAtlas
open OriginalASDMeasuredPRO002ActualOrdinaryRetainedBallCells
open OriginalASDClosedCarriersSupplyTheirSameFredholmSourceCoordinates
open OriginalASDHasItsActualSignedPhysicalEndCoordinates
open OriginalASDRegularSourcePRO002HigherNativeTarget
open OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
open OriginalASDRegularSourcePRO002LowRealizations
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness

namespace KnotHolonomy.ProofExecution20261113.OriginalMeasuredReferenceRowsAndBothEndsBeforeAnySolution

universe u

private theorem both_actual_end_inverses_before_any_solution :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  S.GeometryConditions →
  Measured S →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  let isR : Bool → Prop := fun _ => True;
  ∀ (hν : 0 < (ν : ℝ)) (zEnd : Bool → Circle) (ηEnd : Bool → ℝ),
  let EndK := fun e : Bool => ASDGeometry.endKnot (K := K) e;
  let EndH := fun e : Bool => KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H (EndK e) (ν : ℝ);
  let EndT := fun e : Bool =>
    KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian
      (EndK e) hν (zEnd e) (S.boundary e).val (S.boundary e).property.1 (S.boundary e).property.2;
  (∀ e : Bool,
    (EndT e).adjoint = EndT e ∧ 0 < ηEnd e ∧
    (∀ u : (EndT e).domain,
      (∀ z : (EndT e).domain, EndT e z = 0 → inner ℝ (u : EndH e) (z : EndH e) = 0) →
      ηEnd e * ‖(u : EndH e)‖ ≤ ‖EndT e u‖) ∧
    (isR e ↔ ∃ z : (EndT e).domain, EndT e z = 0 ∧ (z : EndH e) ≠ 0) ∧
    (isR e → S.delta e < ηEnd e / 2)) →
  ∀ (endRegion : Bool → Set P) (rTime : Bool → P → ℝ),
    (∀ e, IsOpen (endRegion e)) →
    (∀ e q, q ∈ endRegion e ↔
      ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
  (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
    (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
    1 < z.2.val → rTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
  Disjoint (endRegion false) (endRegion true) →
  (∀ e p, rTime e p = actualCompletedHeight disk p.val) →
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
  ∀ (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
    (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
    (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
      (fun q => WithLp.toLp 2
        ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
          (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
        =ᵐ[S.measure] fun q => targetFrame q (f q)) →
  let μ := S.measure;
  let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
  let P₀ := IY.symm.toContinuousLinearMap.comp Pref
  ∀ sourceIndex : CovariantSobolev.JetIndex
      (n := 4) (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12,
  let re := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ sourceIndex
  ∀ value : SX →L[ℝ] H,
    (∀ x : SX, ⇑(value x) =ᵐ[μ] fun q => re (x.val 0 q)) →
    Injective value →
  ∀ goal : Prop,
  (let h := fun q : P => actualCompletedHeight disk q.val;
  ∀ (B : Set P), (∃ b : ℝ, ∀ p ∈ B, h p ≤ b) →
  ∀ (χ₀ : Bool → P → ℝ), (∀ p, 3 ≤ h p → ∃ e, χ₀ e p = 1 ∧ χ₀ (!e) p = 0) →
  ∀ (XL YL : Bool → Type)
    [∀ e, NormedAddCommGroup (XL e)] [∀ e, NormedSpace ℝ (XL e)]
    [∀ e, NormedAddCommGroup (YL e)] [∀ e, NormedSpace ℝ (YL e)]
    (Pi : ∀ e, XL e →L[ℝ] YL e) (Ai : ∀ e, YL e →L[ℝ] XL e)
    (sIn : ∀ e, SX →L[ℝ] XL e) (sOut : ∀ e, XL e →L[ℝ] SX)
    (tIn : ∀ e, H →L[ℝ] YL e) (tOut : ∀ e, YL e →L[ℝ] H)
    (readL : ∀ e, XL e →L[ℝ] H) (readN : ∀ e, YL e →L[ℝ] H)
    (Jg : Bool → SX →L[ℝ] H) (Jh : ∀ e, XL e →L[ℝ] H)
    (Dg : ∀ e, H →L[ℝ] YL e) (Dh : Bool → H →L[ℝ] H),
    (∀ e, LocalRows μ value P₀ (χ₀ e) B (Pi e) (sIn e) (sOut e) (tIn e)
      (tOut e) (readL e) (readN e) (Jg e) (Jh e) (Dg e) (Dh e)) →
    (∀ e, (Ai e).comp (Pi e) = ContinuousLinearMap.id ℝ (XL e)) →
  ∀ (n : ℕ) (V : Fin n → Set P) (chi : (Fin n ⊕ Bool) → P → ℝ),
    (∀ i, IsCompact (closure ((fun p : P => p.val) '' V i))) →
    (∀ i, tsupport (chi (.inl i)) ⊆ V i) →
    (∀ p : P, (∑ i : Fin n ⊕ Bool, (chi i p) ^ 2) = 1) →
    (∀ e : Bool, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (chi (.inr e))) →
    (∀ e : Bool, ASDDomains.OrbifoldScalar S.bundle S.atlas (chi (.inr e))) →
  (∀ e, tsupport (chi (.inr e)) ⊆ endRegion e) →
  (∀ e q, q ∈ endRegion e →
    chi (.inr e) q = Real.sin ((Real.pi/2)*Real.smoothTransition (rTime e q-2))) →
  goal) → goal := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro hGeom hMeas hReg
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let b := ASDDomains.coefficientBasis
  let ad := ASDAdjoint.AdjointModel
  let Adj := ASDAdjoint.Fiber E
  let φ := S.weight
  intro isR hν zEnd ηEnd EndK EndH EndT hSpectral
    endRegion rTime hOpen hRegion hTime hDisjoint hHeight
    SX TY hSX hTY Pref hPref IY targetFrame hRead μ H P₀ sourceIndex re value hValue hInject
    goal useRows
  let _ : CompleteSpace SX := hPref.2.2.1.isComplete.completeSpace_coe
  let IX := ContinuousLinearEquiv.refl ℝ SX
  have hp : IY.toContinuousLinearMap.comp (P₀.comp IX.symm.toContinuousLinearMap) = Pref := by
    apply ContinuousLinearMap.ext
    intro x
    exact IY.apply_symm_apply (Pref x)
  let X := originalNativeSobolevSubmodule S 1 S.order
  let a : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order := ⟨(0:X).val,(0:X).property⟩
  have hzero : ⇑(a.val 0) =ᵐ[μ] 0 := Lp.coeFn_zero (NativeCoordinate 1) 2 μ
  have ha : ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ a 0 := by
    unfold ASDDomains.PhysicalRealization
    filter_upwards [hzero] with p hz
    rw [unweighted_tensor_readout b g (0:ASDAdjoint.CovariantTensor E 1) p]
    change CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g p b 0 =
      φ p • a.val 0 p
    rw [map_zero,hz,Pi.zero_apply,smul_zero]
  obtain ⟨δa,hδa,_,hPacking⟩ :=
    same_original_body_and_two_ends_supply_one_actual_global_atlas.{u,0}
  have h0 : (fun p : P => (0:ℝ) • (0:ASDAdjoint.CovariantTensor E 1) p) = 0 := by
    funext p
    exact zero_smul ℝ ((0 : ASDAdjoint.CovariantTensor E 1) p)
  obtain ⟨δo,hδo,hAtlas⟩ :=
    hPacking S hMeas.1 hν hGeom SX TY hSX hTY (↥SX) IX IY value sourceIndex targetFrame
      hInject hValue hRead isR hReg endRegion rTime hOpen hRegion hTime hDisjoint
      0 a ha (fun _ => 0) contMDiff_const (fun _ => ⟨le_rfl,zero_le_one⟩)
      P₀ P₀ 0 (by rw [h0,hp]; exact hPref) (by rw [hp]; exact hPref)
      (sub_self _).symm isCompactOperator_zero zEnd ηEnd hSpectral (fun _ _ _ _ => rfl)
  let delta := min δa δo
  have hDelta := lt_min hδa hδo
  have hDeltaLowAxis : delta ≤ δa := min_le_left _ _
  have hDeltaLowOrd : delta ≤ δo := min_le_right _ _
  have hCellsExist (anchor : P) :=
    OriginalASDMeasuredPRO002ActualOrdinaryRetainedBallCells.same_original_ordinary_point_supplies_its_retained_inverse_small_ball
      S hGeom anchor delta hDelta
  choose L hCenter hGramZero radius hRadius hCellOpen hCellZero hCellCompact
    hCellChart hCellBox hCellSmooth hCellTarget hCellMetric using hCellsExist
  let Uhat := fun anchor : P => Metric.ball (0 : Model 4) (radius anchor)
  have hPacket :=
    hAtlas delta hDelta hDeltaLowAxis hDeltaLowOrd L Uhat (by
      intro anchor
      refine ⟨hCellOpen anchor,hCellZero anchor,hCellCompact anchor,
        hCellChart anchor,hCellBox anchor,hCellTarget anchor,?_⟩
      intro z hz
      have h := hCellMetric anchor z (Metric.closure_ball_subset_closedBall hz)
      exact ⟨h.1,h.2.1,(fun i j => (h.2.2.1 i j).le),h.2.2.2⟩)
  obtain ⟨n,V,chi,hV,_,hChi,hSquare,hBody,hSupp,hTail,hOrb,_,_,hProfile,hOps⟩ := hPacket
  obtain ⟨B,_,_,Dcut,Jsharp,_,hBC,_,_,_,_,_,_,_,_,_,_,_,_,hEnd⟩ := hOps
  obtain ⟨XE,_,Pi,Ai,_,sIn,sOut,tIn,tOut,readL,readN,Jh,Dg,hRows,_,_,hInv⟩ := hEnd
  have hB : ∃ b : ℝ, ∀ p ∈ B, actualCompletedHeight disk p.val ≤ b := by
    obtain ⟨b,hb⟩ := (hBC.image (actualCompletedHeight_continuous disk)).bddAbove
    exact ⟨b,fun p hp => hb ⟨p.val,subset_closure ⟨p,hp,rfl⟩,rfl⟩⟩
  let χ₀ := fun e => chi (.inr e)
  have hχ₀ : ∀ p : P, 3 ≤ actualCompletedHeight disk p.val →
      ∃ e, χ₀ e p = 1 ∧ χ₀ (!e) p = 0 := by
    intro p hp
    obtain ⟨e,z,hz,he⟩ := actual_completed_height_above_core_is_on_an_original_end
      disk 2 (by norm_num) p.val (lt_of_lt_of_le (by norm_num) hp)
    change ASDGeometry.openEndMap (d := disk) e z = p.val at he
    have hoff : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk) :=
      by rw [he]; exact p.property
    have hMem := (hRegion e p).mpr ⟨z,hoff,lt_trans (by norm_num) hz,Subtype.ext he⟩
    have ht := hTail e p hMem (by rw [hHeight];exact hp)
    exact ⟨e,ht.1,ht.2 (.inr (!e)) (by cases e <;> simp)⟩
  let LE := fun e => KnotHolonomy.ProofExecution20261021.Task0606TimeConvolution.TimeL2 (EndH e)
  let XL : Bool → Type := fun e => ULift.{0} (↥(XE e))
  let YL : Bool → Type := fun e => ULift.{0} (LE e)
  let _ : ∀ e, NormedAddCommGroup (XL e) := fun e => by dsimp only [XL]; infer_instance
  let _ : ∀ e, NormedSpace ℝ (XL e) := fun e => by dsimp only [XL]; infer_instance
  let _ : ∀ e, NormedAddCommGroup (YL e) := fun e => by dsimp only [YL]; infer_instance
  let _ : ∀ e, NormedSpace ℝ (YL e) := fun e => by dsimp only [YL]; infer_instance
  exact useRows B hB χ₀ hχ₀ XL YL
    (fun e => Pi (.inr e)) (fun e => Ai (.inr e))
    (fun e => sIn (.inr e)) (fun e => sOut (.inr e))
    (fun e => tIn (.inr e)) (fun e => tOut (.inr e))
    (fun e => readL (.inr e)) (fun e => readN (.inr e))
    (fun e => Jsharp (.inr e)) (fun e => Jh (.inr e))
    (fun e => Dg (.inr e)) (fun e => Dcut (.inr e))
    (fun e => hRows (.inr e)) (fun e => (hInv e).2.1) n V chi (fun i => (hV i).2)
    hBody hSquare (fun e => (hChi (.inr e)).1) (fun e => hOrb (.inr e)) hSupp hProfile

theorem every_measured_source_already_has_its_reference_rows :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  S.GeometryConditions →
  Measured S →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  ∃ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
    (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
    ((SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
      ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1) ∧
    ((TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
      ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1) ∧
  ∃ Pref : SX →L[ℝ] TY,
    ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref ∧
  ∃ (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
    (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
    (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
      (fun q => WithLp.toLp 2
        ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
          (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
        =ᵐ[S.measure] fun q => targetFrame q (f q)) := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro hGeom hMeas hReg
  let E := S.bundle
  let g := S.metricData.metric
  let b := ASDDomains.coefficientBasis
  let ad := ASDAdjoint.AdjointModel
  let Adj := ASDAdjoint.Fiber E
  let μ := S.measure
  obtain ⟨SX,TY,hSX,hTY,_⟩ :=
    the_same_asd_closed_carriers_supply_their_fredholm_source_coordinates S hGeom
  refine ⟨SX 1,TY 1,hSX 1,hTY 1,?_⟩
  let T := S
  have hFrameT := hMeas.1
  obtain ⟨_, _, hSign, _, _, _⟩ :=
    OriginalASDActualSourceFramesMeasureTheirSignedHodgeVolume.the_actual_source_frames_measure_their_signed_hodge_volume
      T hFrameT
  obtain ⟨frame, hRange, hSameSign, hMeasurable, _, hAdjMeasurable, hLeftInverse, hRightInverse⟩ :=
    OriginalASDUsesAnActualMeasurableSelfDualTargetFrame.the_original_asd_uses_an_actual_measurable_self_dual_target_frame
      T hSign
  obtain ⟨Y₀, hMemY₀, hClosedY₀, hCompleteY₀, IY₀, hForward, hBackward, _⟩ :=
    OriginalASDSelfDualTargetFrameLiftsToItsActualL2.the_same_selfdual_target_frame_lifts_to_its_actual_l2
      T frame hRange hMeasurable hAdjMeasurable hLeftInverse hRightInverse
  obtain ⟨pack, hCoordinates, _, hClosedTarget, _, hInclude⟩ :=
    OriginalASDLowTargetHasItsSameIsometricPhysicalPair.the_original_asd_low_target_has_its_same_isometric_physical_pair T
  let TYamb := ASDLinearization.TargetSpace μ 1
  let P₁ := P
  let N := Lp NativeTargetValue 2 μ
  let core := ASDLinearization.TargetCoreSet T.bundle T.adjoint T.atlas T.metricData.metric
    μ T.reference T.nativeAdjoint 1
  let U := fun anchor : P₁ =>
    let e := extChartAt (𝓡 4) anchor
    e.source ∩ e ⁻¹' (AdjointTensorChartReadout.chartDomain T.bundle T.adjoint anchor)
  have hLocal (anchor : P₁) := OriginalASDActualChartProbesSupplyItsOriginalLocalTargetSeparation.the_original_asd_actual_chart_probes_supply_its_original_local_target_separation
    T hFrameT hGeom pack hCoordinates anchor
  have hOpenAnchor (anchor : P₁) : IsOpen (U anchor) ∧ anchor ∈ U anchor :=
    ⟨(hLocal anchor).1, (hLocal anchor).2.1⟩
  obtain ⟨cover, hWindows, hCovers⟩ := OriginalASDOrdinaryChartWindowsGiveItsSameCountableCover.the_actual_asd_ordinary_chart_windows_give_its_same_countable_cover T hOpenAnchor
  have hTests (n : ℕ) (z : Y₀)
      (hOrtho : ∀ y ∈ core, (∀ᵐ q ∂μ, q ∉ cover n → pack y q = 0) →
        (∫ q, inner ℝ ((z : N) q) (pack y q) ∂μ) = 0) :
      ∀ᵐ q ∂μ, q ∈ cover n → (z : N) q = 0 := by
    rcases (hWindows n).2.2 with hEmpty | ⟨anchor, hWindow⟩
    · rw [hEmpty]
      exact Filter.Eventually.of_forall (by simp)
    · rw [hWindow] at hOrtho ⊢
      exact (hLocal anchor).2.2 (z : N) ((hMemY₀ (z : N)).1 z.property) hOrtho
  obtain ⟨read,hReadEq,hClosed,_⟩ := hInclude (TY 1) Y₀ (hTY 1) hMemY₀
  obtain ⟨_,_,IY',hInv,_⟩ :=
    OriginalASDLocalCoreTestsGiveItsExactNativeL2Target.the_original_asd_local_core_tests_give_its_exact_native_l2_target
      S Y₀ (TY 1) pack read hClosedY₀ hClosed (hTY 1) hReadEq cover hCovers hTests
  let IY := (IY₀.trans IY').toContinuousLinearEquiv
  have hRead : ∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 μ,
      (fun q => WithLp.toLp 2
        ((WithLp.ofLp (IY f : TYamb)).1 0 q,(WithLp.ofLp (IY f : TYamb)).2 0 q))
        =ᵐ[μ] fun q => frame q (f q) := by
    intro f
    have hf := hCoordinates (IY' (IY₀ f)).val
    rw [hInv (IY₀ f)] at hf
    exact hf.symm.trans (hForward f)
  obtain ⟨_,endRegion,_,_,_,_,hOpen,_,hRegion,_⟩ :=
    the_original_asd_has_its_actual_signed_physical_end_coordinates S
  let val := fun (a : ASDAdjoint.CovariantTensor E 1) (q : P) =>
    CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g q b (a q)
  have val₀ (q : P) : val 0 q = 0 :=
    map_zero (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g q b)
  have h0 : MemLp (val 0) 4 μ := by
    rw [show val 0 = 0 from funext val₀]
    exact MemLp.zero
  let IX := ContinuousLinearEquiv.refl ℝ (SX 1)
  obtain ⟨Q,hRef,_⟩ :=
    regular_source_constructs_the_same_low_realization_and_exact_dense_core S hGeom
      (fun _ => True) hReg endRegion hOpen hRegion (SX 1) (TY 1) (hSX 1) (hTY 1) (SX 1)
      IX IY frame hRead 0 h0
  exact ⟨IY.toContinuousLinearMap.comp (Q.comp IX.symm.toContinuousLinearMap),hRef,IY,frame,hRead⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  S.GeometryConditions →
  Measured S →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  ∃ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
    (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
    ((SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
      ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1) ∧
    ((TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
      ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1) ∧
  ∃ Pref : SX →L[ℝ] TY,
    ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref ∧
  ∃ (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
    (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
    (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
      (fun q => WithLp.toLp 2
        ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
          (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
        =ᵐ[S.measure] fun q => targetFrame q (f q)) := every_measured_source_already_has_its_reference_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalMeasuredReferenceRowsAndBothEndsBeforeAnySolution
