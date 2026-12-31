import KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa
import KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDAdjointCoreRecodingPreservesPhysicalRealization
import KnotHolonomy.ProofExecution20261113.OriginalSmoothAdjointCorrectionHasItsActualNativeCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceHasItsActualFiniteJetEnergy
import KnotHolonomy.ProofExecution20261113.OriginalPerturbedBodyHasItsSignedFiniteEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDBoundedSelfDualProjectionOnItsNativeEquationSpace

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 500000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces

open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open private actual_affine_curvature_representation from
  KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
open private actual_smooth_step_is_weak from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private zeroJet_ofCore_ae unitRead from
  KnotHolonomy.ProofExecution20261113.OriginalASDAdjointCoreRecodingPreservesPhysicalRealization

universe u

abbrev ActualCore {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :=
  ASDClosedGraph.ConnectionCore S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint S.order

abbrev ActualReadVector :=
  CovariantSobolev.JetValue (n := 4) (r := Module.finrank ℝ ASDAdjoint.AdjointModel) 2 0

def readOriginalFullCurvature {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (F : ASDClosedGraph.TwoForm S.bundle) :
    NativeP S → ActualReadVector := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  exact CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
    ASDDomains.coefficientBasis (fun _ => 1) (fun q => (F q).toContinuousMultilinearMap)

def actualCoreOf {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (a : ActualCore S) : S.Configuration :=
  ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 1 (S.order-1) a

def sameNativeWeakCurvature {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (x : S.Configuration)
    (F : ASDClosedGraph.TwoForm S.bundle) : Prop :=
  ASDClosedGraph.OriginalCurvatureRepresents S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint S.order x F

def sameNativeSmoothPrototype {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega) (a : ActualCore S)
    (Ω : ASDConfiguration.SmoothSU2Connection S.bundle)
    (F : ASDClosedGraph.TwoForm S.bundle) : Prop :=
  Ω.val.val = ASDClosedGraph.coreConnection S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order (fun _ => 1) a ∧
  ASDClosedGraph.CurvatureRepresents S.bundle Ω.val.val F ∧
  sameNativeWeakCurvature S (actualCoreOf S a) F

theorem actual_core_smooth_cartan_reads_the_same_weak_row
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (a : ActualCore S) :
    ∃ Ω : ASDConfiguration.SmoothSU2Connection S.bundle,
      ∃ F : ASDClosedGraph.TwoForm S.bundle, sameNativeSmoothPrototype S a Ω F := by
  let G := S.completion
  let P := NativeP S
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let D := S.nativeAdjoint
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel _
  let α := a.val.val
  let hα := a.val.property.1
  obtain ⟨Fref, hFref, _, hrefCartan⟩ :=
    OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction.the_same_original_reference_curvature_and_affine_connection_have_their_literal_cartan_action S
  obtain ⟨Ω, _, _, hΩ, _, _, _, _⟩ :=
    OriginalSmoothAdjointCorrectionHasItsActualNativeCurvature.the_same_smooth_adjoint_correction_has_its_actual_native_curvature S α hα
  obtain ⟨F, hF, hPoint⟩ :=
    actual_affine_curvature_representation.{u,0} E J g S.reference D Fref α hα (hrefCartan α hα)
  let β := AdjointFirstCovariantTensor.firstTensor E J g D.val α hα
  have hWeakD :
      CovariantWeakSobolev.WeakCovariantDerivative ASDAdjoint.AdjointModel g D.val
        ASDDomains.coefficientBasis α β := actual_smooth_step_is_weak S α hα
  have hβ (q : P) (v : Fin 2 → TangentSpace (𝓡 4) q) :
      β q v = CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val α 1 q v :=
    congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g D.val α hα q) v
  have hNat : Ω.val.val = ASDClosedGraph.coreConnection S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint S.order (fun _ => 1) a := by
    have hDiff : ASDClosedGraph.coreDifference S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint S.order (fun _ => 1) a = α := by
      funext q
      change (1 : ℝ) • α q = α q
      exact one_smul ℝ (α q)
    change Ω.val.val = ASDAdjoint.addToConnection S.bundle S.reference.val.val
      (ASDClosedGraph.coreDifference S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint S.order (fun _ => 1) a)
    rw [hDiff]
    exact hΩ
  refine ⟨Ω, F, hNat, hΩ.symm ▸ hF, ?_⟩
  refine ⟨α, β, Fref, ?_, hWeakD, hFref, ?_⟩
  · change unitRead S α =ᵐ[S.measure] (fun q => (1 : ℝ) •
      (ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 (S.order-1) (actualCoreOf S a)) q)
    filter_upwards [zeroJet_ofCore_ae S 1 (S.order-1) a] with q hq
    rw [one_smul]
    exact hq.symm
  · exact Filter.Eventually.of_forall fun q v w s => by
      have hh := hPoint q v w s
      dsimp only at hh
      rw [← hβ q ![v,w], ← hβ q ![w,v]] at hh
      exact hh

theorem read_original_same_configuration_ae
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) (x : S.Configuration)
    (F H : ASDClosedGraph.TwoForm S.bundle) :
    letI : MeasurableSpace (NativeP S) := borel _
    sameNativeWeakCurvature S x F → sameNativeWeakCurvature S x H →
    readOriginalFullCurvature S F =ᵐ[S.measure] readOriginalFullCurvature S H := by
  letI : MeasurableSpace (NativeP S) := borel _
  rintro ⟨a, da, R, ha, hda, hR, hF⟩ ⟨b, db, Q, hb, hdb, hQ, hH⟩
  have hh :=
    OriginalASDWeakCurvatureIsDeterminedByTheSameConfiguration.the_same_original_weak_curvature_is_determined_by_the_completed_configuration
      S hS x a b da db F H R Q ha hb hda hdb hR hQ hF hH
  filter_upwards [hh] with q hq
  simp only [readOriginalFullCurvature, CovariantWeakSobolev.weightedTensor, hq.2.2]

private theorem core_is_dense
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) : DenseRange (actualCoreOf S) := by
  intro x
  apply closure_subtype.mpr
  have hImg : Subtype.val '' Set.range (actualCoreOf S) =
      Set.range (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 (S.order-1)) := by
    rw [← Set.range_comp]
    rfl
  rw [hImg]
  exact x.property

def ExpectedCoreStrongBridgeB2765 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (x : S.Configuration)
    (Fref F : ASDClosedGraph.TwoForm S.bundle),
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions →
    ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref →
    MemLp (readOriginalFullCurvature S Fref) 2 S.measure →
    sameNativeWeakCurvature S x F →
    ∃ (a : ℕ → ActualCore S) (Ω : ℕ → ASDConfiguration.SmoothSU2Connection S.bundle)
      (Fs : ℕ → ASDClosedGraph.TwoForm S.bundle),
      Tendsto (fun n => actualCoreOf S (a n)) atTop (𝓝 x) ∧
      (∀ n, sameNativeSmoothPrototype S (a n) (Ω n) (Fs n)) ∧
      (∀ n, MemLp (readOriginalFullCurvature S (Fs n)) 2 S.measure) ∧
      MemLp (readOriginalFullCurvature S F) 2 S.measure ∧
      Tendsto (fun n => eLpNorm (fun q =>
        readOriginalFullCurvature S (Fs n) q - readOriginalFullCurvature S F q)
        2 S.measure) atTop (𝓝 0)

theorem the_actual_unweighted_core_supplies_its_full_native_curvature_limit :
    ExpectedCoreStrongBridgeB2765.{u} := by
  classical
  unfold ExpectedCoreStrongBridgeB2765
  intro K disk ν omega S x Fref F hν hS href hFin hRepr
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (NativeP S) := borel _
  let μ := S.measure
  let X := AdjointCoreSubspace.sobolevSubmodule S.bundle S.adjoint S.atlas S.metricData.metric
    μ S.reference.val.val S.nativeAdjoint
  have hX (p k : ℕ) : (X p k : Set (ASDDomains.JetSpace μ p k)) =
      ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
        μ S.reference.val.val S.nativeAdjoint p k :=
    AdjointCoreSubspace.sobolevSubmodule_carrier S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference.val.val S.nativeAdjoint p k
  let A := X 1 (S.order-1)
  let Y := X 2 (S.order-2)
  let toA : S.Configuration → A := fun y => ⟨y.val, by
    change y.val ∈ (X 1 (S.order-1) : Set _)
    rw [hX 1 (S.order-1)]
    exact y.property⟩
  have htoA : Continuous toA := continuous_subtype_val.subtype_mk _
  have hParent :=
    OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa.the_same_original_weak_curvature_has_its_native_finite_energy_and_kappa
      S hν hS
  obtain ⟨inc, hCont, hRows, _⟩ := hParent.2.2.2 X hX Fref href hFin
  have bridge (y : S.Configuration) (T : ASDClosedGraph.TwoForm S.bundle)
      (hT : sameNativeWeakCurvature S y T) :
      MemLp (readOriginalFullCurvature S T) 2 μ ∧
      (readOriginalFullCurvature S T =ᵐ[μ] fun q =>
        readOriginalFullCurvature S Fref q +
          (inc (toA y)).val.ofLp ⟨0, Nat.succ_pos (S.order-2)⟩ q) := by
    obtain ⟨H, hH, hMem, hRead⟩ := hRows (toA y)
    have hH' : sameNativeWeakCurvature S y H := hH
    have hEq := read_original_same_configuration_ae S hS y T H hT hH'
    exact ⟨MemLp.ae_eq hEq.symm hMem, hEq.trans hRead⟩
  obtain ⟨z, hz, hzLim⟩ := mem_closure_iff_seq_limit.mp (core_is_dense S x)
  choose a ha using hz
  have haLim : Tendsto (fun n => actualCoreOf S (a n)) atTop (𝓝 x) :=
    hzLim.congr (fun n => (ha n).symm)
  choose Ω Fs hStage using fun n => actual_core_smooth_cartan_reads_the_same_weak_row S (a n)
  obtain ⟨hf, hfRead⟩ := bridge x F hRepr
  have hEach (n : ℕ) := bridge (actualCoreOf S (a n)) (Fs n) (hStage n).2.2
  have hFs (n : ℕ) : MemLp (readOriginalFullCurvature S (Fs n)) 2 μ := (hEach n).1
  let Z := Lp ActualReadVector 2 μ
  let proj : Y →L[ℝ] Z :=
    (PiLp.proj 2 _ ⟨0, Nat.succ_pos (S.order-2)⟩).comp Y.subtypeL
  let A0 := hFin.toLp (readOriginalFullCurvature S Fref)
  let W := fun y : S.Configuration => A0 + proj (inc (toA y))
  have hWcont : Continuous W := continuous_const.add (proj.continuous.comp (hCont.comp htoA))
  have hToLp (y : S.Configuration) (T : ASDClosedGraph.TwoForm S.bundle)
      (hT : MemLp (readOriginalFullCurvature S T) 2 μ)
      (hT' : readOriginalFullCurvature S T =ᵐ[μ] fun q =>
        readOriginalFullCurvature S Fref q +
          (inc (toA y)).val.ofLp ⟨0, Nat.succ_pos (S.order-2)⟩ q) :
      hT.toLp (readOriginalFullCurvature S T) = W y := by
    apply Lp.ext
    filter_upwards [hT.coeFn_toLp, hFin.coeFn_toLp, Lp.coeFn_add A0 (proj (inc (toA y))), hT']
      with q hTq hRefq hSumq hReadq
    exact hTq.trans (hReadq.trans (hSumq.trans (congrArg (fun r => r + proj (inc (toA y)) q) hRefq)).symm)
  have hLp : Tendsto (fun n => (hFs n).toLp (readOriginalFullCurvature S (Fs n)))
      atTop (𝓝 (hf.toLp (readOriginalFullCurvature S F))) := by
    have hFlow := (hWcont.tendsto x).comp haLim
    rw [hToLp x F hf hfRead]
    exact hFlow.congr (fun n => (hToLp _ _ (hFs n) (hEach n).2).symm)
  refine ⟨a, Ω, Fs, haLim, hStage, hFs, hf, ?_⟩
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun n => readOriginalFullCurvature S (Fs n)) hFs (readOriginalFullCurvature S F) hf).mp hLp

def ActualFlatNormalConvention {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega) : Prop :=
  let G := S.completion
  letI := G.ambientCharts
  letI := G.ambientManifold
  let D := S.metricData;
  letI := G.surfaceCharts;
  letI := G.surfaceManifold;
  let chartNormalFrame := fun (C : ASDGeometry.AdaptedNormalChart G)
      (p : Completion.Surface disk) (i : Fin 2) =>
    mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart
      (C.chart.symm (Completion.surfaceMap disk p))
      (EuclideanSpace.basisFun (Fin 4) ℝ ⟨i.val + 2, by omega⟩);
  let axisCoordinates := fun x : Model 2 =>
    x 0 • EuclideanSpace.basisFun (Fin 4) ℝ 0 +
      x 1 • EuclideanSpace.basisFun (Fin 4) ℝ 1;
  let quarterTurn := fun v : Model 2 =>
    -(v 1) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      v 0 • EuclideanSpace.basisFun (Fin 2) ℝ 1;
  let normalTransition := fun (C C' : ASDGeometry.AdaptedNormalChart G) (x : Model 2) =>
    ASDGeometry.normalProjection.comp
      ((fderiv ℝ (fun z => C'.chart.symm (C.chart z)) (axisCoordinates x)).comp
        ASDGeometry.normalInclusion);
  let baseTransition := fun (C C' : ASDGeometry.AdaptedNormalChart G) (x : Model 2) =>
    ASDGeometry.baseCoordinates (C'.chart.symm (C.chart (axisCoordinates x)));
  let positiveOrthogonal := fun A : Model 2 →L[ℝ] Model 2 =>
    (∀ v w, inner ℝ (A v) (A w) = inner ℝ v w) ∧
    let e := EuclideanSpace.basisFun (Fin 2) ℝ;
    (A (e 0)) 0 * (A (e 1)) 1 - (A (e 0)) 1 * (A (e 1)) 0 = 1;
  (∀ s : Completion.Surface disk,
    let C := D.normalCharts s;
    ∀ p : Completion.Surface disk, Completion.surfaceMap disk p ∈ C.chart.target →
    ∀ v : Fin 2 → TangentSpace (𝓡 2) p,
      0 < G.surfaceOrientation.topForm p v →
      0 < G.ambientOrientation.topForm (Completion.surfaceMap disk p)
        ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap disk) p (v 0),
          mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap disk) p (v 1),
          chartNormalFrame C p 0, chartNormalFrame C p 1]) ∧
  (∀ s t : Completion.Surface disk, ∀ x : Model 2,
    axisCoordinates x ∈ (D.normalCharts s).chart.source →
    (D.normalCharts s).chart (axisCoordinates x) ∈ (D.normalCharts t).chart.target →
    let A := normalTransition (D.normalCharts s) (D.normalCharts t);
    let b := baseTransition (D.normalCharts s) (D.normalCharts t);
    positiveOrthogonal (A x) ∧ ∀ v w : Model 2,
      (fderiv ℝ A x v) w +
        (D.normalConnections t (b x) (fderiv ℝ b x v)) • quarterTurn (A x w) =
      (D.normalConnections s x v) • A x (quarterTurn w))

def ActualNativeFrameBorelInputs {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega) : Prop :=
  let G := S.completion
  let M := NativeP S
  let E := S.bundle
  let W := ASDAdjoint.Fiber E
  let F := ASDAdjoint.AdjointModel
  let FrameZ := Model 4
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let FrameTan := TangentSpace (𝓡 4) (M := M)
  let FiberMap := F →L[ℝ] F
  let TangentMap := FrameZ →L[ℝ] FrameZ
  (∀ a : M,
    @Measurable M FiberMap (borel M) (borel FiberMap)
      (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W a).symmL ℝ q)) ∧
    @Measurable M FiberMap (borel M) (borel FiberMap)
      (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W q).symmL ℝ q)) ∧
    @Measurable M TangentMap (borel M) (borel TangentMap)
      (fun q => ((trivializationAt FrameZ FrameTan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt FrameZ FrameTan a).symmL ℝ q)) ∧
    @Measurable M TangentMap (borel M) (borel TangentMap)
      (fun q => ((trivializationAt FrameZ FrameTan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt FrameZ FrameTan q).symmL ℝ q)))

/-- Retain the actual native metric/bundle comparison inputs of B1643.
This is independent of any assertion that the weak configuration is smooth. -/
def ActualFlatReferenceInputs {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega) : Prop :=
  ActualFlatNormalConvention S ∧ S.BoundaryIsFlat ∧ ActualNativeFrameBorelInputs S

def actualCoreSignedStage {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega) (x : S.Configuration)
    (F : ASDClosedGraph.TwoForm S.bundle) (a : ℕ → ActualCore S)
    (Ω : ℕ → ASDConfiguration.SmoothSU2Connection S.bundle)
    (Fs : ℕ → ASDClosedGraph.TwoForm S.bundle) : Prop :=
  letI : MeasurableSpace (NativeP S) := borel _
  let read := readOriginalFullCurvature S
  let κ := densityOfOriginalWeakCurvature S
  Tendsto (fun n => actualCoreOf S (a n)) atTop (𝓝 x) ∧
  (∀ n, sameNativeSmoothPrototype S (a n) (Ω n) (Fs n)) ∧
  (∀ n, MemLp (read (Fs n)) 2 S.measure ∧ Integrable (κ (Fs n)) S.measure) ∧
  MemLp (read F) 2 S.measure ∧ Integrable (κ F) S.measure ∧
  Tendsto (fun n => eLpNorm (fun q => read (Fs n) q - read F q) 2 S.measure) atTop (𝓝 0) ∧
  Tendsto (fun n => eLpNorm (fun q => κ (Fs n) q - κ F q) 1 S.measure) atTop (𝓝 0)

def ActualFiniteStripLimitRows {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (F : ASDClosedGraph.TwoForm S.bundle)
    (Fs : ℕ → ASDClosedGraph.TwoForm S.bundle) (R : OriginalEndRegionAndTime S)
    (e : Bool) (a b : ℝ) {N : ℕ} (ρ : Fin N → Completion.Ambient disk → ℝ)
    (c : NativeEndCylinder K e ≃ₜ ↥(R.region e)) : Prop :=
  letI : MeasurableSpace (NativeP S) := borel _
  let κ := densityOfOriginalWeakCurvature S
  let T := nativeStripCut R e a b
  let scalarOnProduct := fun (H : ASDClosedGraph.TwoForm S.bundle) (i : Fin N)
      (y : ℝ × EndBase K e) =>
    ρ i (canonicalStripPoint (disk := disk) e y) * κ H (c (endTimeCylinder K e y)).val
  ∀ i : Fin N,
    (∀ n, (∫ q in T, ρ i q.val * κ (Fs n) q ∂S.measure) =
      ∫ y, scalarOnProduct (Fs n) i y ∂closedStripProduct K ν e a b) ∧
    (∫ q in T, ρ i q.val * κ F q ∂S.measure) =
      (∫ y, scalarOnProduct F i y ∂closedStripProduct K ν e a b) ∧
    Tendsto (fun n => ∫ q in T, ρ i q.val * κ (Fs n) q ∂S.measure) atTop
      (𝓝 (∫ q in T, ρ i q.val * κ F q ∂S.measure)) ∧
    Tendsto (fun n => ∫ y, scalarOnProduct (Fs n) i y ∂closedStripProduct K ν e a b) atTop
      (𝓝 (∫ y, scalarOnProduct F i y ∂closedStripProduct K ν e a b))

def ActualUncutLimitRows {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (F : ASDClosedGraph.TwoForm S.bundle)
    (Fs : ℕ → ASDClosedGraph.TwoForm S.bundle)
    (c : ∀ e, NativeEndCylinder K e ≃ₜ
      ↥(OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds.nativeEndRegion S.completion e)) : Prop :=
  letI : MeasurableSpace (NativeP S) := borel _
  let κ := densityOfOriginalWeakCurvature S
  let nativeEnd := OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds.nativeEndRegion S.completion
  let pVol := OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds.uncutRealTimeProduct K ν
  let scalar := fun (H : ASDClosedGraph.TwoForm S.bundle) (e : Bool) (y : ℝ × EndBase K e) =>
    κ H (c e (endTimeCylinder K e y)).val
  ∀ e,
    OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds.ActualUncutEndRead S e (c e) ∧
    (∀ n, (∫ q in nativeEnd e, κ (Fs n) q ∂S.measure) = ∫ y, scalar (Fs n) e y ∂pVol e) ∧
    (∫ q in nativeEnd e, κ F q ∂S.measure) = (∫ y, scalar F e y ∂pVol e) ∧
    Tendsto (fun n => ∫ q in nativeEnd e, κ (Fs n) q ∂S.measure) atTop
      (𝓝 (∫ q in nativeEnd e, κ F q ∂S.measure)) ∧
    Tendsto (fun n => ∫ y, scalar (Fs n) e y ∂pVol e) atTop
      (𝓝 (∫ y, scalar F e y ∂pVol e))

def ExpectedWholeB2765 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : Fin 3 → ASDSetup.Raw.{u} disk ν omega) (G : Completion.Geometry disk)
    (sameCompletion : ∀ j, (S j).completion = G) (x : ∀ j, (S j).Configuration)
    (F : ∀ j, ASDClosedGraph.TwoForm (S j).bundle)
    (R : ∀ j, OriginalEndRegionAndTime (S j)),
    0 < ν → (∀ j, (S j).GeometryConditions) → (∀ j, ActualFlatReferenceInputs (S j)) →
    (∀ j, sameNativeWeakCurvature (S j) (x j) (F j)) →
    ∀ (e : Bool) (a b : ℝ), 1 < a → a ≤ b →
    ∀ (A U : Set (Completion.Ambient disk)), IsCompact A → IsOpen U → A ⊆ U →
    (∀ t : NativeEndCylinder K e, t.2.val ∈ Set.Icc a b →
      canonicalEndPoint (disk := disk) e t ∈ A) →
    ∃ (core : ∀ j, ℕ → ActualCore (S j))
      (Ω : ∀ j, ℕ → ASDConfiguration.SmoothSU2Connection (S j).bundle)
      (Fs : ∀ j, ℕ → ASDClosedGraph.TwoForm (S j).bundle),
      (∀ j, actualCoreSignedStage (S j) (x j) (F j) (core j) (Ω j) (Fs j)) ∧
    ∃ (N : ℕ) (W : Fin N → Set (Completion.Ambient disk))
      (ρ : Fin N → Completion.Ambient disk → ℝ)
      (finite : ∀ j, NativeEndCylinder K e ≃ₜ ↥((R j).region e))
      (uncut : ∀ (j : Fin 3) (d : Bool), NativeEndCylinder K d ≃ₜ
        ↥(OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds.nativeEndRegion (S j).completion d)),
      OriginalMixedCompactStripWeights A U W ρ ∧
      (∀ j, ExactActualEndStripRead (S j) (R j) e a b (finite j)) ∧
      (∀ j, ActualFiniteStripLimitRows (S j) (F j) (Fs j) (R j) e a b ρ (finite j)) ∧
      (∀ j, ActualUncutLimitRows (S j) (F j) (Fs j) (uncut j)) ∧
      (∀ j t, (finite j t).val.val = (uncut j e t).val.val)

open private pointwise_original_signed_split from
  KnotHolonomy.ProofExecution20261113.OriginalPerturbedBodyHasItsSignedFiniteEnergy
open private original_weak_selfdual_readout projectSlot projectSlotFun projectSlotFun_ae
  projectSlot_norm metricOrientationSign_norm metricOrientationSign_measurable from
  KnotHolonomy.ProofExecution20261113.OriginalASDBoundedSelfDualProjectionOnItsNativeEquationSpace
open private metricOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout
open private norm_sq_integrable norm_sq_l1_limit from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa
open private integral_tendsto_of_l1 from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy

private theorem actual_full_vector_signed_kappa_has_L1_limit
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hν : 0 < ν) (hGeom : S.GeometryConditions)
    (Fs : ℕ → ASDClosedGraph.TwoForm S.bundle) (F : ASDClosedGraph.TwoForm S.bundle) :
    letI : MeasurableSpace (NativeP S) := borel _
    Measurable (metricOrientationSign S.completion) →
    (∀ n, MemLp (readOriginalFullCurvature S (Fs n)) 2 S.measure) →
    MemLp (readOriginalFullCurvature S F) 2 S.measure →
    Tendsto (fun n => eLpNorm (fun q =>
      readOriginalFullCurvature S (Fs n) q - readOriginalFullCurvature S F q) 2 S.measure)
      atTop (𝓝 0) →
    (∀ n, Integrable (densityOfOriginalWeakCurvature S (Fs n)) S.measure) ∧
    Integrable (densityOfOriginalWeakCurvature S F) S.measure ∧
    Tendsto (fun n => eLpNorm (fun q => densityOfOriginalWeakCurvature S (Fs n) q -
      densityOfOriginalWeakCurvature S F q) 1 S.measure) atTop (𝓝 0) := by
  let G := S.completion
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (NativeP S) := borel _
  intro hσ hFs hF hL
  let μ := S.measure
  let R := readOriginalFullCurvature S
  let plus := ASDClosedGraph.selfDualPart E g
  let r := ASDDomains.coefficientDimension
  let Z := Lp ActualReadVector 2 μ
  let hB := metricOrientationSign_norm G
  let Q : Z →L[ℝ] Z := (projectSlot hσ.aemeasurable hB 0 r).mkContinuous 1 (fun z => by
    simpa only [one_mul] using projectSlot_norm hσ.aemeasurable hB 0 r z)
  have hPlusAE (T : ASDClosedGraph.TwoForm E) (hT : MemLp (R T) 2 μ) :
      (fun q => Q (hT.toLp (R T)) q) =ᵐ[μ] R (plus T) := by
    filter_upwards [projectSlotFun_ae hσ.aemeasurable hB 0 r (hT.toLp (R T)), hT.coeFn_toLp]
      with q hslot hc
    have hpoint := original_weak_selfdual_readout E J g T q
    change Q (hT.toLp (R T)) q = _
    change Q (hT.toLp (R T)) q = _ at hslot
    rw [hslot, hc]
    exact hpoint.symm
  have hPlusMem (T : ASDClosedGraph.TwoForm E) (hT : MemLp (R T) 2 μ) :
      MemLp (R (plus T)) 2 μ := MemLp.ae_eq (hPlusAE T hT) (Lp.memLp _)
  have hPlusLp (T : ASDClosedGraph.TwoForm E) (hT : MemLp (R T) 2 μ) :
      (hPlusMem T hT).toLp (R (plus T)) = Q (hT.toLp (R T)) := by
    apply Lp.ext
    exact (hPlusMem T hT).coeFn_toLp.trans (hPlusAE T hT).symm
  have hTL : Tendsto (fun n => (hFs n).toLp (R (Fs n))) atTop (𝓝 (hF.toLp (R F))) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => R (Fs n)) hFs (R F) hF).mpr hL
  have hPlusLim : Tendsto (fun n => eLpNorm (fun q => R (plus (Fs n)) q - R (plus F) q) 2 μ)
      atTop (𝓝 0) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => R (plus (Fs n)))
      (fun n => hPlusMem (Fs n) (hFs n)) (R (plus F)) (hPlusMem F hF)).mp
    have ht : Tendsto (fun n => Q ((hFs n).toLp (R (Fs n)))) atTop
        (𝓝 (Q (hF.toLp (R F)))) := (Q.continuous.tendsto _).comp hTL
    rw [hPlusLp F hF]
    exact ht.congr (fun n => (hPlusLp (Fs n) (hFs n)).symm)
  let density := densityOfOriginalWeakCurvature S
  let M : ℝ := (8 * Real.pi ^ 2)⁻¹
  let energy (T : ASDClosedGraph.TwoForm E) (q : NativeP S) := ‖R T q‖ ^ 2
  let dE n : NativeP S → ℝ := fun q => energy (Fs n) q - energy F q
  let dP n : NativeP S → ℝ := fun q => energy (plus (Fs n)) q - energy (plus F) q
  have hK (T : ASDClosedGraph.TwoForm E) :
      density T = M • (energy T - (2 : ℝ) • energy (plus T)) := by
    funext q
    have h := pointwise_original_signed_split S hν hGeom T q
    simpa only [density, M, energy, R, plus, E, g, densityOfOriginalWeakCurvature,
      readOriginalFullCurvature, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_inv_mul] using h
  have hKInt (T : ASDClosedGraph.TwoForm E) (hT : MemLp (R T) 2 μ) :
      Integrable (density T) μ := by
    rw [hK]
    exact ((norm_sq_integrable hT).sub ((norm_sq_integrable (hPlusMem T hT)).const_mul 2)).const_mul M
  have hA : Tendsto (fun n => eLpNorm (dE n) 1 μ) atTop (𝓝 0) :=
    norm_sq_l1_limit hFs hF hL
  have hB' : Tendsto (fun n => eLpNorm (dP n) 1 μ) atTop (𝓝 0) :=
    norm_sq_l1_limit (fun n => hPlusMem (Fs n) (hFs n)) (hPlusMem F hF) hPlusLim
  have hd n : density (Fs n) - density F = M • (dE n - (2 : ℝ) • dP n) := by
    funext q
    rw [Pi.sub_apply, hK (Fs n), hK F]
    simp only [dE, dP, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  refine ⟨fun n => hKInt _ (hFs n), hKInt _ hF, ?_⟩
  have hMajor :
      Tendsto (fun n => eLpNorm (dE n) 1 μ + ‖(2 : ℝ)‖ₑ * eLpNorm (dP n) 1 μ)
        atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => ‖(2 : ℝ)‖ₑ * eLpNorm (dP n) 1 μ)
        atTop (𝓝 (‖(2 : ℝ)‖ₑ * 0)) :=
      ENNReal.Tendsto.const_mul hB' (Or.inr enorm_ne_top)
    simpa only [mul_zero, add_zero] using hA.add h2
  have hSmall : Tendsto (fun n => eLpNorm (dE n - (2 : ℝ) • dP n) 1 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hMajor
      (fun _ => zero_le) ?_
    intro n
    simpa only [eLpNorm_const_smul] using
      (eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 1) :
        eLpNorm (dE n - (2 : ℝ) • dP n) 1 μ ≤
          eLpNorm (dE n) 1 μ + eLpNorm ((2 : ℝ) • dP n) 1 μ)
  have hMs : Tendsto (fun n => ‖M‖ₑ * eLpNorm (dE n - (2 : ℝ) • dP n) 1 μ)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hSmall (Or.inr enorm_ne_top)
  refine hMs.congr (fun n => ?_)
  change ‖M‖ₑ * eLpNorm (dE n - (2 : ℝ) • dP n) 1 μ =
    eLpNorm (density (Fs n) - density F) 1 μ
  rw [hd n, eLpNorm_const_smul]

/-- A single fixed multiplier, on the actual retained restriction or one piece
of the end partition, costs no more than the original global L¹ error. -/
private theorem original_bounded_multiplier_tends_in_l1
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (ρ : P → ℝ) (hρ : Measurable ρ) (hBound : ∀ x, ‖ρ x‖ ≤ 1)
    (f : ℕ → P → ℝ) (g : P → ℝ)
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hL : Tendsto (fun n => eLpNorm (f n - g) 1 μ) atTop (𝓝 0)) :
    (∀ n, Integrable (fun x => ρ x * f n x) μ) ∧
    Integrable (fun x => ρ x * g x) μ ∧
    Tendsto (fun n => eLpNorm (fun x => ρ x * f n x - ρ x * g x) 1 μ) atTop (𝓝 0) := by
  have bounded (u : P → ℝ) (hu : Integrable u μ) :
      Integrable (fun x => ρ x * u x) μ := by
    refine hu.norm.mono' (hρ.aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hBound x)
  refine ⟨fun n => bounded _ (hf n), bounded _ hg, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL (fun _ => zero_le) ?_
  intro n
  refine eLpNorm_mono_ae ((bounded _ (hf n)).sub (bounded _ hg)).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by
    change ‖ρ x * f n x - ρ x * g x‖ ≤ ‖f n x - g x‖
    rw [← mul_sub, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hBound x)


open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open private transport_weighted_actual_strip_integral from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open private uncut_signed_curvature_transport from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

private theorem literal_signed_integral_tendsto_on_its_fixed_restriction
    {P : Type*} [MeasurableSpace P] {μ : Measure P} (D : Set P)
    (ρ : P → ℝ) (hρ : Measurable ρ) (hBound : ∀ x, ‖ρ x‖ ≤ 1)
    (f : ℕ → P → ℝ) (g : P → ℝ) (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (h : Tendsto (fun n => eLpNorm (f n - g) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ q in D, ρ q * f n q ∂μ) atTop (𝓝 (∫ q in D, ρ q * g q ∂μ)) := by
  have hRest : Tendsto (fun n => eLpNorm (f n - g) 1 (μ.restrict D)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self)
  obtain ⟨hi, hj, hlim⟩ := original_bounded_multiplier_tends_in_l1
    (μ := μ.restrict D) ρ hρ hBound f g (fun n => (hf n).integrableOn) hg.integrableOn hRest
  exact integral_tendsto_of_l1 hi hj hlim

private theorem same_B2752_strip_row_keeps_actual_signed_limit
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (F : ASDClosedGraph.TwoForm S.bundle)
    (Fs : ℕ → ASDClosedGraph.TwoForm S.bundle)
    (R : OriginalEndRegionAndTime S) (e : Bool) (a b : ℝ)
    {N : ℕ} (ρ : Fin N → Completion.Ambient disk → ℝ)
    (c : NativeEndCylinder K e ≃ₜ ↥(R.region e))
    (hc : ExactActualEndStripRead S R e a b c) :
    letI : MeasurableSpace (NativeP S) := borel _
    (∀ i, Continuous (ρ i) ∧ ∀ x, 0 ≤ ρ i x ∧ ρ i x ≤ 1) →
    (∀ n, Integrable (densityOfOriginalWeakCurvature S (Fs n)) S.measure) →
    Integrable (densityOfOriginalWeakCurvature S F) S.measure →
    Tendsto (fun n => eLpNorm (fun q => densityOfOriginalWeakCurvature S (Fs n) q -
      densityOfOriginalWeakCurvature S F q) 1 S.measure) atTop (𝓝 0) →
    ActualFiniteStripLimitRows S F Fs R e a b ρ c := by
  letI : MeasurableSpace (NativeP S) := borel _
  letI : BorelSpace (NativeP S) := ⟨rfl⟩
  letI : MeasurableSpace (Completion.Ambient disk) := borel _
  letI : BorelSpace (Completion.Ambient disk) := ⟨rfl⟩
  intro hρ hFs hF hL
  unfold ActualFiniteStripLimitRows
  dsimp only
  intro i
  let f := fun n => densityOfOriginalWeakCurvature S (Fs n)
  let g := densityOfOriginalWeakCurvature S F
  let T := nativeStripCut R e a b
  let m := fun q : NativeP S => ρ i q.val
  have hm : Measurable m := by
    have hcM : Continuous m := (hρ i).1.comp continuous_subtype_val
    exact hcM.measurable
  have hb (q : NativeP S) : ‖m q‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg ((hρ i).2 q.val).1]
    exact ((hρ i).2 q.val).2
  have hcut := literal_signed_integral_tendsto_on_its_fixed_restriction T m hm hb f g hFs hF hL
  have ht (H : ASDClosedGraph.TwoForm S.bundle) :=
    transport_weighted_actual_strip_integral S R e a b c hc (densityOfOriginalWeakCurvature S H) (ρ i)
  refine ⟨fun n => ht (Fs n), ht F, hcut, ?_⟩
  rw [← ht F]
  exact hcut.congr (fun n => ht (Fs n))

private theorem same_B2762_uncut_rows_keep_actual_signed_limit
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (F : ASDClosedGraph.TwoForm S.bundle)
    (Fs : ℕ → ASDClosedGraph.TwoForm S.bundle)
    (c : ∀ e, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (hc : ∀ e, ActualUncutEndRead S e (c e)) :
    letI : MeasurableSpace (NativeP S) := borel _
    (∀ n, Integrable (densityOfOriginalWeakCurvature S (Fs n)) S.measure) →
    Integrable (densityOfOriginalWeakCurvature S F) S.measure →
    Tendsto (fun n => eLpNorm (fun q => densityOfOriginalWeakCurvature S (Fs n) q -
      densityOfOriginalWeakCurvature S F q) 1 S.measure) atTop (𝓝 0) →
    ActualUncutLimitRows S F Fs c := by
  letI : MeasurableSpace (NativeP S) := borel _
  intro hFs hF hL
  unfold ActualUncutLimitRows
  dsimp only
  intro d
  let f := fun n => densityOfOriginalWeakCurvature S (Fs n)
  let g := densityOfOriginalWeakCurvature S F
  let T := nativeEndRegion S.completion d
  have hl :
      Tendsto (fun n => ∫ q in T, f n q ∂S.measure) atTop (𝓝 (∫ q in T, g q ∂S.measure)) := by
    simpa only [one_mul] using
      literal_signed_integral_tendsto_on_its_fixed_restriction T (fun _ => (1 : ℝ))
        measurable_const (fun _ => by simp) f g hFs hF hL
  have hf (n : ℕ) := (uncut_signed_curvature_transport S d (c d) (hc d) (f n) (hFs n)).2
  have hg := (uncut_signed_curvature_transport S d (c d) (hc d) g hF).2
  refine ⟨hc d, hf, hg, hl, ?_⟩
  rw [← hg]
  exact hl.congr hf

theorem the_original_unweighted_core_curvatures_converge_on_their_actual_signed_end_pieces :
    ExpectedWholeB2765.{u} := by
  classical
  unfold ExpectedWholeB2765
  intro K disk ν omega S G hSame x F R hν hGeom hFlat hWeak e a b ha hab A U hA hU hAU hContained
  have hSelect (j : Fin 3) :
      ∃ (core : ℕ → ActualCore (S j)) (Ω : ℕ → ASDConfiguration.SmoothSU2Connection (S j).bundle)
        (Fs : ℕ → ASDClosedGraph.TwoForm (S j).bundle),
        actualCoreSignedStage (S j) (x j) (F j) core Ω Fs := by
    let Sj := S j
    letI : MeasurableSpace (NativeP Sj) := borel _
    obtain ⟨Fref, hRef, _, _, _, _, hRefL2, _⟩ :=
      OriginalASDFlatReferenceHasItsActualFiniteJetEnergy.the_same_original_flat_reference_curvature_has_all_native_finite_jets
        Sj hν (hGeom j) (hFlat j).1 (hFlat j).2.1 (hFlat j).2.2
    obtain ⟨core, Ω, Fs, hCon, hStage, hLs, hL, hLim⟩ :=
      the_actual_unweighted_core_supplies_its_full_native_curvature_limit
        Sj (x j) Fref (F j) hν (hGeom j) hRef hRefL2 (hWeak j)
    have hσ := metricOrientationSign_measurable Sj.completion
      (fun q => ((hFlat j).2.2 q).2.2.2)
    obtain ⟨hIs, hI, hSigned⟩ :=
      actual_full_vector_signed_kappa_has_L1_limit Sj hν (hGeom j) Fs (F j) hσ hLs hL hLim
    exact ⟨core, Ω, Fs, hCon, hStage, (fun n => ⟨hLs n, hIs n⟩), hL, hI, hLim, hSigned⟩
  choose core Ω Fs hStage using hSelect
  have hIs (j : Fin 3) (n : ℕ) :
      letI : MeasurableSpace (NativeP (S j)) := borel _
      Integrable (densityOfOriginalWeakCurvature (S j) (Fs j n)) (S j).measure :=
    ((hStage j).2.2.1 n).2
  have hI (j : Fin 3) : letI : MeasurableSpace (NativeP (S j)) := borel _
      Integrable (densityOfOriginalWeakCurvature (S j) (F j)) (S j).measure :=
    (hStage j).2.2.2.2.1
  have hSigned (j : Fin 3) :
      letI : MeasurableSpace (NativeP (S j)) := borel _
      Tendsto (fun n => eLpNorm (fun q => densityOfOriginalWeakCurvature (S j) (Fs j n) q -
         densityOfOriginalWeakCurvature (S j) (F j) q) 1 (S j).measure) atTop (𝓝 0) :=
    (hStage j).2.2.2.2.2.2
  have hWeakRows : ExactOriginalWeakRows S x F := fun j => ⟨hWeak j, hI j⟩
  obtain ⟨N, W, ρ, finite, hWeights, hFinite, _, _, _⟩ :=
    OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip.the_same_three_native_weak_curvatures_read_one_actual_finite_end_strip
      S G hSame x F R hν hGeom hWeakRows e a b ha hab A U hA hU hAU hContained
  let κ (j : Fin 3) : ℝ := by
    letI : MeasurableSpace (NativeP (S j)) := borel _
    exact ∫ q, densityOfOriginalWeakCurvature (S j) (F j) q ∂(S j).measure
  have hUncut (j : Fin 3) :
      ∃ uc : ∀ d, NativeEndCylinder K d ≃ₜ ↥(nativeEndRegion (S j).completion d),
        ∀ d, ActualUncutEndRead (S j) d (uc d) := by
    obtain ⟨_, _, _, _, _, uc, hu, _, _⟩ :=
      OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds.the_three_original_signed_curvatures_split_over_the_same_core_and_two_uncut_ends
        S G hSame x F κ hGeom hWeakRows (fun k => rfl) j
    exact ⟨uc, hu⟩
  choose uncut hu using hUncut
  refine ⟨core, Ω, Fs, hStage, N, W, ρ, finite, uncut, hWeights, hFinite, ?_, ?_, ?_⟩
  · intro j
    exact same_B2752_strip_row_keeps_actual_signed_limit (S j) (F j) (Fs j)
      (R j) e a b ρ (finite j) (hFinite j)
      (fun i => ⟨(hWeights.2.2.1 i).1, (hWeights.2.2.1 i).2.2.2⟩) (hIs j) (hI j) (hSigned j)
  · intro j
    exact same_B2762_uncut_rows_keep_actual_signed_limit (S j) (F j) (Fs j) (uncut j) (hu j)
      (hIs j) (hI j) (hSigned j)
  · intro j t
    exact ((hFinite j).1 t).trans ((hu j e).1 t).symm

end KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
