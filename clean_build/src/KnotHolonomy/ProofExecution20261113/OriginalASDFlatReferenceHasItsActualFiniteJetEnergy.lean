import KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped Bundle

namespace KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceHasItsActualFiniteJetEnergy
universe u

set_option Elab.async false
set_option debug.skipKernelTC false

open private boundedBody boundedBody_isCompact point_outside_boundedBody_on_long_end
  original_curvature_has_smooth_cover_lift actual_reference_curvature_is_smooth
  ambient_compact_smooth_lift_has_all_actual_finite_jets smoothJetTensor_eq_zero_on_open
  from KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
open private smooth_native_cover_read_is_actual_deck_equivariant
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

set_option linter.style.haveILetI false in
theorem the_same_original_flat_reference_curvature_has_all_native_finite_jets :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  let J := S.adjoint;
  let F := ASDAdjoint.AdjointModel;
  let W := ASDAdjoint.Fiber E;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  letI : MeasurableSpace M := borel M;
  let Aref := S.reference;
  let Dref := S.nativeAdjoint;
  let g := S.metricData.metric;
  let μ := S.measure;
  let normalConvention : Prop :=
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
        (D.normalConnections s x v) • A x (quarterTurn w));
  0 < ν → S.GeometryConditions → normalConvention →
  S.BoundaryIsFlat →
  let FrameZ := Model 4;
  let FrameTan := TangentSpace (𝓡 4) (M := M);
  let FiberMap := F →L[ℝ] F;
  let TangentMap := FrameZ →L[ℝ] FrameZ;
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
        ((trivializationAt FrameZ FrameTan q).symmL ℝ q))) →
  let V2 := ASDClosedGraph.TwoForm E;
  let T := fun (Fref : V2) (q : M) => (Fref q).toContinuousMultilinearMap;
  let read0 := fun (Fref : V2) =>
    CovariantWeakSobolev.weightedTensor F g ASDDomains.coefficientBasis (fun _ => 1) (T Fref);
  ∃ Fref : V2, ASDClosedGraph.CurvatureRepresents E Aref.val.val Fref ∧
    (∀ B : V2, ASDClosedGraph.CurvatureRepresents E Aref.val.val B → B = Fref) ∧
    CovariantSobolev.SmoothTensor F (T Fref) ∧
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 2 (T Fref) ∧
    (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      ∀ hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk),
        Fref (ASDGeometry.endPoint G side p hp) = 0) ∧
    MemLp (read0 Fref) 2 μ ∧
    (∀ k : ℕ, MemLp
      (CovariantSobolev.weightedJet F g Dref.val ASDDomains.coefficientBasis
        (fun _ => 1) (T Fref) k) 2 μ) := by
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  let μ := S.measure
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  dsimp only
  intro hν hGeom hNormal hFlat hBorel
  obtain ⟨Fref, _, hFref, hFUnique, hFlatEnd, _, _⟩ :=
    OriginalASDFlatReferenceGivesItsActualAffineCurvature.the_original_flat_end_reference_supplies_the_same_affine_curvature_and_equation_offset
      S hν hGeom hNormal hFlat hBorel
  let T : ASDAdjoint.CovariantTensor E 2 := fun q => (Fref q).toContinuousMultilinearMap
  have hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T :=
    actual_reference_curvature_is_smooth E J A Fref hFref
  have hFOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 2 T := by
    intro s
    let C := S.atlas.charts s
    obtain ⟨B,gc,hB,hMetric,_⟩ :=
      OriginalASDDataToCoulombQuotient.same_original_raw_supplies_all_native_cover_tensor_jet_families S hGeom s
    obtain ⟨θ,hθ,_,hRead⟩ :=
      original_curvature_has_smooth_cover_lift E J g gc A D Fref hFref C B hB hMetric
    exact smooth_native_cover_read_is_actual_deck_equivariant E C 2 T θ hθ hRead
  let C₀ := boundedBody disk
  have hC₀ : IsCompact C₀ := boundedBody_isCompact disk
  let O : Set P := (Subtype.val : P → Completion.Ambient disk) ⁻¹' C₀ᶜ
  have hO : IsOpen O := hC₀.isClosed.isOpen_compl.preimage continuous_subtype_val
  have hZero : ∀ q ∈ O, T q = 0 := by
    intro q hq
    obtain ⟨side,p,ht,hEq⟩ := point_outside_boundedBody_on_long_end disk q.val hq
    have hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk) := by
      rw [hEq]
      exact q.property
    have hqp : ASDGeometry.endPoint G side p hp = q := Subtype.ext hEq
    have hFq := hFlatEnd side p ht hp
    rw [hqp] at hFq
    change (Fref q).toContinuousMultilinearMap = 0
    rw [hFq, ContinuousAlternatingMap.toContinuousMultilinearMap_zero]
  have hL2 (k : ℕ) : MemLp
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
        (fun _ => 1) T k) 2 μ := by
    have hMeas :=
      OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
        S (fun a => (hBorel a).1) (fun a => (hBorel a).2.2.2) 2 T hT
        (fun _ => 1) measurable_const k
    let Y := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 k
    letI : MeasurableSpace Y := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    apply ambient_compact_smooth_lift_has_all_actual_finite_jets S hν hGeom 2 k T C₀ hC₀
      hT hFOrb hMeas.aestronglyMeasurable
    intro q hq
    let Tj := AdjointHigherCovariantJets.smoothJetTensor E J g A.val.val D T hT k
    have hZ := smoothJetTensor_eq_zero_on_open E J g A.val.val D T hT hO hZero k q hq
    have hR := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
      ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis (fun _ => 1) T k q (Tj q)
      (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A.val.val D T hT k q).symm
    rw [hR, one_smul, show Tj q = 0 from hZ]
    exact map_zero _
  have hRead0 :
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
        (fun _ => 1) T 0 =
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis
        (fun _ => 1) T := by
    funext q
    unfold CovariantSobolev.weightedJet CovariantWeakSobolev.weightedTensor
    simp only [CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
      FiberBundle.extend_apply_self]
    rfl
  have hL20 := hL2 0
  rw [hRead0] at hL20
  exact ⟨Fref, hFref, hFUnique, hT, hFOrb, hFlatEnd, hL20, hL2⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceHasItsActualFiniteJetEnergy
