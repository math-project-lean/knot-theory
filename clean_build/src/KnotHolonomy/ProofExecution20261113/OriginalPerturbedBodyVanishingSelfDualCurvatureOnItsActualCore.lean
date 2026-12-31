import KnotHolonomy.ProofExecution20261113.OriginalPerturbedBodyHasItsSignedFiniteEnergy
import KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedPerturbedZeroHasItsActualCoreResidualSequence
import KnotHolonomy.ProofExecution20261113.OriginalASDUnweightedCurvatureIncrementOnItsNativeClosures
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureIsDeterminedByTheSameConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
import KnotHolonomy.ProofExecution20261113.OriginalASDHasItsActualSignedPhysicalEndCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceHasItsActualFiniteJetEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDBoundedSelfDualProjectionOnItsNativeEquationSpace
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSourceFramesMeasureTheirSignedHodgeVolume
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa
noncomputable section
open Set Filter MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113 PhysicalTangentMetric PhysicalTangent
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 950000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalPerturbedBodyVanishingSelfDualCurvatureOnItsActualCore
universe u

def ExpectedWholeB2766 : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let μ := S.measure
  let ad := ASDAdjoint.AdjointModel
  let TForm := ASDClosedGraph.TwoForm E
  let VRead := CovariantSobolev.JetValue (n := 4) (r := Module.finrank ℝ ad) 2 0
  let read : TForm → P → VRead := fun F => CovariantWeakSobolev.weightedTensor ad g
    ASDDomains.coefficientBasis (fun _ => 1) (fun q => (F q).toContinuousMultilinearMap)
  let density := fun F q => ‖read F q‖ ^ 2 / (2 : ℝ)
  let plus := ASDClosedGraph.selfDualPart E g
  let κDensity := ASDClosedGraph.curvatureKappaDensity E g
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
  S.BoundaryIsFlat → OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ (Pert : CobordismPerturbations.Data K)
    (V : ∀ side, CobordismPerturbations.SmoothGradientOutput ν (Pert.family side)),
    ∀ a : CobordismPerturbations.Solution S Pert V,
      let R := OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds.nativeEndRegion G
      let C := OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds.nativeCore G
      ∃ (F : TForm) (κ : ℝ),
        ASDClosedGraph.OriginalCurvatureRepresents E J S.atlas g μ S.reference Dref S.order a.val F ∧
        ASDClosedGraph.OriginalKappaRelation E J S.atlas g μ S.reference Dref S.order a.val κ ∧
        κ = (∫ q, κDensity F q ∂μ) ∧
        Integrable (density F) μ ∧ Integrable (density (plus F)) μ ∧ Integrable (κDensity F) μ ∧
        (∀ e, MeasurableSet (R e)) ∧ Disjoint (R false) (R true) ∧ MeasurableSet C ∧
        (∀ q, q ∈ C ↔ ¬ CobordismPerturbations.ActiveEnd S q) ∧
        μ = μ.restrict C + (μ.restrict (R false) + μ.restrict (R true)) ∧
        (∀ᵐ q ∂(μ.restrict C), plus F q = 0) ∧
        eLpNorm (read (plus F)) 2 (μ.restrict C) = 0 ∧
        (∫ q in C, density (plus F) q ∂μ) = 0 ∧
        (∀ T : Set P, MeasurableSet T → T ⊆ C →
          (∫ q in T, density F q ∂μ) = (4 * Real.pi ^ 2) * (∫ q in T, κDensity F q ∂μ)) ∧
        (∫ q, density (plus F) q ∂μ) =
          (∫ q in R false, density (plus F) q ∂μ) + (∫ q in R true, density (plus F) q ∂μ) ∧
        ∃ c : ∀ e : Bool, OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip.NativeEndCylinder K e ≃ₜ ↥(R e),
          (∀ e, OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds.ActualUncutEndRead S e (c e)) ∧
          ∀ e,
            let readPlus := fun x => density (plus F) (c e
              (OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip.endTimeCylinder K e x)).val
            let endμ := OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds.uncutRealTimeProduct K ν e
            Integrable readPlus endμ ∧
            (∫ q in R e, density (plus F) q ∂μ) = ∫ x, readPlus x ∂endμ


open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private pair_eta alternatingPair from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa
open private metricOrientationSign_norm projectedRead projectSlot projectSlot_norm
  projectSlotFun_ae original_weak_selfdual_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDBoundedSelfDualProjectionOnItsNativeEquationSpace
open private metricOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout
open private measured_tensor_readout_injective from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
open private mem_nativeEndRegion uncut_signed_curvature_transport from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

private theorem restricted_zero_from_same_two_limits
    {M Z : Type*} [MeasurableSpace M] [NormedAddCommGroup Z] (μ : Measure M) (C : Set M)
    (f : M → Z) (fn gn : ℕ → M → Z)
    (hf : MemLp f 2 μ) (hfn : ∀ n, MemLp (fn n) 2 μ)
    (heq : ∀ n, fn n =ᵐ[μ.restrict C] gn n)
    (hF : Tendsto (fun n => eLpNorm (fn n - f) 2 μ) atTop (𝓝 0))
    (hG : Tendsto (fun n => eLpNorm (gn n) 2 μ) atTop (𝓝 0)) :
    eLpNorm f 2 (μ.restrict C) = 0 := by
  have hUpper (n : ℕ) : eLpNorm f 2 (μ.restrict C) ≤
      eLpNorm (fn n - f) 2 μ + eLpNorm (gn n) 2 μ := by
    calc
      eLpNorm f 2 (μ.restrict C) =
          eLpNorm ((f - fn n) + fn n) 2 (μ.restrict C) := by
        congr 1
        funext x
        simp
      _ ≤ eLpNorm (f - fn n) 2 (μ.restrict C) + eLpNorm (fn n) 2 (μ.restrict C) :=
        eLpNorm_add_le (p := 2) (by norm_num)
      _ = eLpNorm (fn n - f) 2 (μ.restrict C) + eLpNorm (gn n) 2 (μ.restrict C) := by
        rw [eLpNorm_congr_ae (heq n)]
        congr 1
        apply eLpNorm_congr_norm_ae
        · exact (((hf.sub (hfn n)).mono_measure Measure.restrict_le_self).aestronglyMeasurable)
        · exact ((((hfn n).sub hf).mono_measure Measure.restrict_le_self).aestronglyMeasurable)
        · exact Eventually.of_forall fun q => norm_sub_rev _ _
      _ ≤ _ := add_le_add (eLpNorm_mono_measure _ Measure.restrict_le_self)
        (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have ht : Tendsto (fun n => eLpNorm (fn n - f) 2 μ + eLpNorm (gn n) 2 μ)
      atTop (𝓝 0) := by simpa only [zero_add] using hF.add hG
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds ht
    (Eventually.of_forall hUpper)) bot_le


/-- The actual weak curvature of the same original perturbed solution is anti-self-dual on the retained physical region. All residual estimates are applied to actual original smooth graph witnesses. -/
theorem the_same_original_perturbed_weak_body_has_zero_selfdual_curvature_on_its_actual_core : ExpectedWholeB2766.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref μ ad TForm VRead read density plus κDensity normalConvention hν hGeom hNormal hFlat hFrames Pert V a R C
  obtain ⟨F, κ, hFRepr, _hFMem, hPMem, hDF, hDP, hDκ, hκ, hκRel, _, hPoint, _⟩ :=
    (OriginalPerturbedBodyHasItsSignedFiniteEnergy.the_same_original_perturbed_body_has_its_signed_finite_energy
      S hν hGeom hNormal hFlat hFrames Pert V).2 a
  let S3 : Fin 3 → ASDSetup.Raw.{u} disk ν omega := fun _ => S
  let cfg3 : ∀ j, (S3 j).Configuration := fun _ => a.val
  let F3 : ∀ j, ASDClosedGraph.TwoForm (S3 j).bundle := fun _ => F
  have hWeak3 : ExactOriginalWeakRows S3 cfg3 F3 :=
    fun _ => ⟨hFRepr, hDκ⟩
  obtain ⟨hRMeas, hSep, hCMeas, _, hMeasure, endc, hendc, _, _⟩ :=
    OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds.the_three_original_signed_curvatures_split_over_the_same_core_and_two_uncut_ends
      S3 G (fun _ => rfl) cfg3 F3 (fun _ => κ) (fun _ => hGeom) hWeak3 (fun _ => hκ) 0
  have hCexact (q : P) : q ∈ C ↔ ¬ CobordismPerturbations.ActiveEnd S q := by
    have ha : CobordismPerturbations.ActiveEnd S q ↔ q ∈ R false ∪ R true := by
      constructor
      · rintro ⟨side, z, ht, hz, he⟩
        have hr : q ∈ R side := (mem_nativeEndRegion G side q).mpr ⟨z, hz, ht, he.symm⟩
        cases side
        · exact Or.inl hr
        · exact Or.inr hr
      · rintro (hl | hr)
        · obtain ⟨z, hz, ht, he⟩ := (mem_nativeEndRegion G false q).mp hl
          exact ⟨false, z, ht, hz, he.symm⟩
        · obtain ⟨z, hz, ht, he⟩ := (mem_nativeEndRegion G true q).mp hr
          exact ⟨true, z, ht, hz, he.symm⟩
    change q ∉ R false ∪ R true ↔ _
    rw [ha]
  obtain ⟨_, R₀, timeRead, _, _, _, hOpen, _, hSet, hTime, _⟩ :=
    OriginalASDHasItsActualSignedPhysicalEndCoordinates.the_original_asd_has_its_actual_signed_physical_end_coordinates S
  have hRegion : R₀ = R := by
    funext e
    ext q
    exact (hSet e q).trans (mem_nativeEndRegion G e q).symm
  subst R₀
  obtain ⟨y, hy, hGraph⟩ := a.property
  obtain ⟨pseq, _, hSeq, hZeroSlot, _cyl, _hCyl, _hTime, _hMap, _hCut, ac, _bc, Fn, Wn, _Rn, hRows, _hEnds⟩ :=
    OriginalASDClosedPerturbedZeroHasItsActualCoreResidualSequence.the_same_original_closed_perturbed_zero_has_its_actual_core_residual_sequence.{u,0}
      S hGeom R timeRead hOpen hSet hTime Pert V a.val y hGraph hy
  obtain ⟨Fref, hFref, _, _, _, _, hFref2, _⟩ :=
    OriginalASDFlatReferenceHasItsActualFiniteJetEnergy.the_same_original_flat_reference_curvature_has_all_native_finite_jets
      S hν hGeom hNormal hFlat hFrames
  obtain ⟨Fref', _, _, hRefUnique, _, _, hCartan⟩ :=
    OriginalASDFlatReferenceGivesItsActualAffineCurvature.the_original_flat_end_reference_supplies_the_same_affine_curvature_and_equation_offset
      S hν hGeom hNormal hFlat hFrames
  have hRef : Fref = Fref' := hRefUnique Fref hFref
  rw [← hRef] at hCartan
  let X := AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ Aref Dref
  have hX (p k : ℕ) : (X p k : Set (ASDDomains.JetSpace μ p k)) =
      ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k :=
    AdjointCoreSubspace.sobolevSubmodule_carrier E J S.atlas g μ Aref Dref p k
  obtain ⟨D, Alt, B, _CB, _, _, _, _, hInc, _, _, hSmooth, hWeakInc⟩ :=
    OriginalASDUnweightedCurvatureIncrementOnItsNativeClosures.the_same_original_unweighted_connection_has_its_bounded_weak_curvature_increment
      S hGeom X hX
  let Y := X 2 (S.order-2)
  let A := X 1 (S.order-1)
  let xof (x : S.Configuration) : A := ⟨x.val, by
    change x.val ∈ (X 1 (S.order-1) : Set (ASDDomains.JetSpace μ 1 (S.order-1)))
    rw [hX]
    exact x.property⟩
  have hxof : Continuous xof := continuous_subtype_val.subtype_mk _
  let inc : A → Y := fun x => Alt (D x) + B x x
  let j0 : Fin (S.order-2+1) := 0
  let slot : ASDDomains.JetSpace μ 2 (S.order-2) →L[ℝ] Lp VRead 2 μ :=
    PiLp.proj 2 _ j0
  let sl (v : Y) : Lp VRead 2 μ := slot v.val
  have hsl : Continuous sl := slot.continuous.comp continuous_subtype_val
  let raw (x : S.Configuration) : Lp VRead 2 μ := hFref2.toLp (read Fref) + sl (inc (xof x))
  have hRaw : Continuous raw := continuous_const.add (hsl.comp (hInc.comp hxof))
  have hCfgSeq : Tendsto (fun n => (pseq n).1) atTop (𝓝 a.val) :=
    (continuous_fst.tendsto (a.val,y)).comp hSeq
  have hRawLim : Tendsto (fun n => raw (pseq n).1) atTop (𝓝 (raw a.val)) :=
    (hRaw.tendsto a.val).comp hCfgSeq
  let CT := ASDAdjoint.CovariantTensor E 2
  let reader (q : P) := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
    (p := 2) ad g q ASDDomains.coefficientBasis
  let rd : CT → P → VRead := CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis (fun _ => 1)
  have hRd (T : CT) (q : P) : rd T q = reader q (T q) :=
    unweighted_tensor_readout ASDDomains.coefficientBasis g T q
  have hRead (H : TForm) (q : P) : read H q = reader q (H q).toContinuousMultilinearMap := hRd _ q
  have hAddRead (H : TForm) (T : CT) (q : P)
      (h : (H q).toContinuousMultilinearMap = (Fref q).toContinuousMultilinearMap + T q) :
      read H q = read Fref q + rd T q := by
    rw [hRead H q, h, map_add, ← hRead Fref q, ← hRd T q]
  have hCoreRead (c : CobordismPerturbations.EquationCore S) (z : Y)
      (hc : z.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 2 (S.order-2) c) :
      rd c.val.val =ᵐ[μ] fun q => sl z q := by
    let w : P → VRead := CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
      (fun _ => 1) c.val.val 0
    have hw (q : P) : w q = rd c.val.val q := by
      rw [hRd]
      have hj : CovariantSobolev.jetAt ad g Dref.val c.val.val 0 q =
          fun v => c.val.val q v := by
        funext v
        simp only [CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet, FiberBundle.extend_apply_self]
      have h := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout ad g Dref.val
        ASDDomains.coefficientBasis (fun _ => 1) c.val.val 0 q (c.val.val q) hj
      change w q = (1 : ℝ) • reader q (c.val.val q) at h
      simpa only [one_smul] using h
    have hW : MemLp w 2 μ := c.val.property.2 j0
    have hslot : sl z = hW.toLp w :=
      congrArg (fun v : ASDDomains.JetSpace μ 2 (S.order-2) => v.ofLp j0) hc
    rw [hslot]
    have hw' : w =ᵐ[μ] rd c.val.val := Eventually.of_forall hw
    exact hw'.symm.trans hW.coeFn_toLp.symm
  have hSmoothRaw (n : ℕ) : read (Fn n) =ᵐ[μ] fun q => raw (pseq n).1 q := by
    let x := xof (pseq n).1
    obtain ⟨c, hc, hVal⟩ := hSmooth (ac n) x (hRows n).1
    obtain ⟨Fa, _, hUnique, hFa⟩ := hCartan (ac n)
    have hEq : Fn n = Fa := hUnique (Fn n) (hRows n).2.2.1
    have hForm (q : P) :
        (Fn n q).toContinuousMultilinearMap = (Fref q).toContinuousMultilinearMap + c.val.val q := by
      apply ContinuousMultilinearMap.ext
      intro v
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro s
      have hLeft := hFa q (v 0) (v 1) s
      have hRight := hVal q (v 0) (v 1)
      have hEnds (z w : ASDAdjoint.Fiber E q) :
          ASDAdjoint.AdjointFiber.toEnd _ (z + w) s =
            ASDAdjoint.AdjointFiber.toEnd _ z s + ASDAdjoint.AdjointFiber.toEnd _ w s := rfl
      have hSum : ASDAdjoint.AdjointFiber.toEnd _ (Fn n q ![v 0,v 1]) s =
          ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![v 0,v 1] + c.val.val q ![v 0,v 1]) s := by
        rw [hEq, hLeft, hEnds, hRight, hEnds, original_adjoint_commutator_toEnd_apply]
        abel
      change ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (Fn n q v) s =
        ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (Fref q v + c.val.val q v) s
      simpa only [pair_eta] using hSum
    filter_upwards [hCoreRead c (inc x) hc, hFref2.coeFn_toLp,
      Lp.coeFn_add (hFref2.toLp (read Fref)) (sl (inc x))] with q h1 h2 h3
    change hFref2.toLp (read Fref) q = read Fref q at h2
    rw [hAddRead _ _ q (hForm q), h1, ← h2]
    exact h3.symm

  have hWeakRaw : read F =ᵐ[μ] fun q => raw a.val q := by
    obtain ⟨α, dα, c, hα, _, hWeak, hc, hDiag, hFormula⟩ := hWeakInc (xof a.val)
    let Q : TForm := fun q => alternatingPair (c q) (hDiag q)
    let FF : TForm := fun q => Fref q + Q q
    have hId : ASDClosedGraph.WeakCurvatureIdentity E μ α dα Fref FF := by
      change ∀ᵐ q ∂μ, ∀ (v w : TangentSpace (𝓡 4) q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (FF q ![v,w]) s =
          ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![v,w]) s +
          ASDAdjoint.AdjointFiber.toEnd _ (dα q ![v,w] - dα q ![w,v]) s +
          ASDAdjoint.AdjointFiber.toEnd _ (α q ![v])
            (ASDAdjoint.AdjointFiber.toEnd _ (α q ![w]) s) -
          ASDAdjoint.AdjointFiber.toEnd _ (α q ![w])
            (ASDAdjoint.AdjointFiber.toEnd _ (α q ![v]) s)
      filter_upwards [hFormula] with q hq
      intro v w s
      have hEndAdd (x y : ASDAdjoint.Fiber E q) :
          ASDAdjoint.AdjointFiber.toEnd _ (x + y) s =
            ASDAdjoint.AdjointFiber.toEnd _ x s + ASDAdjoint.AdjointFiber.toEnd _ y s := rfl
      change ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![v,w] + c q ![v,w]) s = _
      rw [hq v w, hEndAdd, hEndAdd, original_adjoint_commutator_toEnd_apply]
      abel
    have hα' : ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref
        1 (S.order-1) (fun _ => 1) a.val α := by simpa only using hα
    obtain ⟨β, dβ, Rβ, hβ, hB, hR, hIdF⟩ := hFRepr
    have hUniq :=
      OriginalASDWeakCurvatureIsDeterminedByTheSameConfiguration.the_same_original_weak_curvature_is_determined_by_the_completed_configuration
        S hGeom a.val α β dα dβ FF F Fref Rβ hα' hβ hWeak hB hFref hR hId hIdF
    have hc' : rd c =ᵐ[μ] fun q => sl (inc (xof a.val)) q := by
      change rd c =ᵐ[μ] fun q => (1 : ℝ) • sl (inc (xof a.val)) q at hc
      simpa only [one_smul] using hc
    filter_upwards [hUniq, hc', hFref2.coeFn_toLp,
      Lp.coeFn_add (hFref2.toLp (read Fref)) (sl (inc (xof a.val)))] with q hu hcq href hraw
    have hForm : (F q).toContinuousMultilinearMap =
        (Fref q).toContinuousMultilinearMap + c q := by
      rw [← hu.2.2]
      rfl
    change hFref2.toLp (read Fref) q = read Fref q at href
    rw [hAddRead _ _ q hForm, hcq, ← href]
    exact hraw.symm
  have hOrientation :=
    OriginalASDActualSourceFramesMeasureTheirSignedHodgeVolume.the_actual_source_frames_measure_their_signed_hodge_volume
      S hFrames
  have hSign : AEMeasurable (metricOrientationSign G) μ := hOrientation.2.2.1.aemeasurable
  let Pplus : Lp VRead 2 μ →L[ℝ] Lp VRead 2 μ :=
    (projectSlot hSign (metricOrientationSign_norm G) 0 ASDDomains.coefficientDimension).mkContinuous 1
      (fun z => by simpa only [one_mul] using
        projectSlot_norm hSign (metricOrientationSign_norm G) 0 ASDDomains.coefficientDimension z)
  have hProjected (H : TForm) (z : Lp VRead 2 μ)
      (hz : read H =ᵐ[μ] fun q => z q) :
      read (plus H) =ᵐ[μ] fun q => Pplus z q := by
    filter_upwards [hz, projectSlotFun_ae hSign (metricOrientationSign_norm G) 0 ASDDomains.coefficientDimension z] with q hq hP
    have h := original_weak_selfdual_readout E J g H q
    exact h.trans ((congrArg (projectedRead (metricOrientationSign G q) 0 ASDDomains.coefficientDimension) hq).trans hP.symm)
  let f := read (plus F)
  let fn := fun n => read (plus (Fn n))
  have hf' : f =ᵐ[μ] fun q => Pplus (raw a.val) q := hProjected _ _ hWeakRaw
  have hfn' (n : ℕ) : fn n =ᵐ[μ] fun q => Pplus (raw (pseq n).1) q :=
    hProjected _ _ (hSmoothRaw n)
  have hnMem (n : ℕ) : MemLp (fn n) 2 μ :=
    (Lp.memLp (Pplus (raw (pseq n).1))).ae_eq (hfn' n).symm
  have hFLimit : Tendsto (fun n => eLpNorm (fn n - f) 2 μ) atTop (𝓝 0) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' fn hnMem f hPMem).mp
    have hEq1 (n : ℕ) : (hnMem n).toLp (fn n) = Pplus (raw (pseq n).1) :=
      Lp.ext ((hnMem n).coeFn_toLp.trans (hfn' n))
    have hEq2 : hPMem.toLp f = Pplus (raw a.val) :=
      Lp.ext (hPMem.coeFn_toLp.trans hf')
    rw [hEq2, funext hEq1]
    exact (Pplus.continuous.tendsto _).comp hRawLim
  let gn (n : ℕ) : P → VRead := fun q =>
    reader q (plus (Fn n + Wn n) q).toContinuousMultilinearMap
  have hGN (n : ℕ) : ∃ h : MemLp (gn n) 2 μ, h.toLp (gn n) = (pseq n).2.val.ofLp 0 := by
    obtain ⟨h, hh, _⟩ := (hRows n).2.2.2.2.2
    exact ⟨h,hh⟩
  choose hg hRepGn using hGN
  have hGLimit : Tendsto (fun n => eLpNorm (gn n) 2 μ) atTop (𝓝 0) := by
    have hz : MemLp (0 : P → VRead) 2 μ := MemLp.zero
    have ht : Tendsto (fun n => (hg n).toLp (gn n)) atTop (𝓝 (hz.toLp 0)) := by
      rw [funext hRepGn, MemLp.toLp_zero]
      exact hZeroSlot
    simpa only [sub_zero] using (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' gn hg 0 hz).mp ht
  have hLocalSame (n : ℕ) : fn n =ᵐ[μ.restrict C] gn n := by
    filter_upwards [ae_restrict_mem hCMeas] with q hq
    have hW : Wn n q = 0 := (hRows n).2.2.2.1.1 q ((hCexact q).mp hq)
    have he : plus (Fn n + Wn n) q = plus (Fn n) q := by
      change ASDClosedGraph.selfDualPart E g (Fn n + Wn n) q =
        ASDClosedGraph.selfDualPart E g (Fn n) q
      simp only [ASDClosedGraph.selfDualPart, Pi.add_apply, hW, add_zero]
    change read (plus (Fn n)) q = reader q (plus (Fn n + Wn n) q).toContinuousMultilinearMap
    rw [hRead, he]
  have hZeroNorm : eLpNorm (read (plus F)) 2 (μ.restrict C) = 0 :=
    restricted_zero_from_same_two_limits μ C f fn gn hPMem hnMem hLocalSame hFLimit hGLimit
  have hReadZero (H : TForm) (q : P) (hq : H q = 0) : read H q = 0 := by
    rw [hRead H q, hq]
    simp
  have hPlusZero : ∀ᵐ q ∂(μ.restrict C), plus F q = 0 := by
    filter_upwards [(eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hZeroNorm] with q hq
    apply ContinuousAlternatingMap.toContinuousMultilinearMap_injective
    apply measured_tensor_readout_injective ad g ASDDomains.coefficientBasis q
    change reader q (plus F q).toContinuousMultilinearMap = _
    rw [← hRead (plus F) q, hq]
    simp
  have hIntZero : (∫ q in C, density (plus F) q ∂μ) = 0 := by
    calc
      (∫ q in C, density (plus F) q ∂μ) = ∫ _q, (0 : ℝ) ∂(μ.restrict C) := by
        apply integral_congr_ae
        filter_upwards [hPlusZero] with q hq
        change ‖read (plus F) q‖ ^ 2 / (2 : ℝ) = 0
        simp [hReadZero _ q hq]
      _ = 0 := by simp
  have hCut (T : Set P) (_hTm : MeasurableSet T) (hT : T ⊆ C) :
      (∫ q in T, density F q ∂μ) = (4 * Real.pi ^ 2) * (∫ q in T, κDensity F q ∂μ) := by
    calc
      (∫ q in T, density F q ∂μ) = ∫ q in T, (4 * Real.pi ^ 2) * κDensity F q ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_mono (Measure.restrict_mono_set μ hT) hPlusZero] with q hq
        have hPoint' : density F q = (4 * Real.pi ^ 2) * κDensity F q + 2 * density (plus F) q :=
          hPoint q
        rw [hPoint']
        have hz : density (plus F) q = 0 := by
          change ‖read (plus F) q‖ ^ 2 / (2 : ℝ) = 0
          simp [hReadZero _ q hq]
        simp [hz]
      _ = _ := integral_const_mul _ _
  have hEndInt : (∫ q, density (plus F) q ∂μ) =
      (∫ q in R false, density (plus F) q ∂μ) + (∫ q in R true, density (plus F) q ∂μ) := by
    let f := density (plus F)
    have h0 : Integrable f (μ.restrict C) := hDP.integrableOn
    have h1 : Integrable f (μ.restrict (R false)) := hDP.integrableOn
    have h2 : Integrable f (μ.restrict (R true)) := hDP.integrableOn
    calc
      (∫ q, f q ∂μ) = ∫ q, f q ∂(μ.restrict C + (μ.restrict (R false)+μ.restrict (R true))) :=
        congrArg (fun μ' => ∫ q, f q ∂μ') hMeasure
      _ = _ := by
        rw [integral_add_measure h0 (h1.add_measure h2), integral_add_measure h1 h2, hIntZero, zero_add]
  refine ⟨F,κ,hFRepr,hκRel,hκ,hDF,hDP,hDκ,fun e => (hRMeas e).2,hSep,hCMeas,hCexact,hMeasure,
    hPlusZero,hZeroNorm,hIntZero,hCut,hEndInt,endc,hendc,?_⟩
  intro e
  exact uncut_signed_curvature_transport S e (endc e) (hendc e) (density (plus F)) hDP



open Lean in
run_cmd do
  let env ← getEnv
  let std := #[``Classical.choice, ``Quot.sound, ``propext]
  let decls := env.constants.map₂.toList.map (·.2)
  for ci in decls do
    let axs ← collectAxioms ci.name
    unless (env.getModuleIdxFor? ci.name).isNone && !ci.isUnsafe && !ci.isPartial && !ci.isAxiom &&
        !ci.type.hasSorry && !ci.type.hasMVar &&
        !(ci.value? (allowOpaque := true)).any (fun v => v.hasSorry || v.hasMVar) &&
        axs.all std.contains do
      throwError "Nonstandard B2766 declaration {ci.name}: {axs}"
  unless !(← getOptions).getBool `debug.skipKernelTC false do
    throwError "Real kernel must be enabled for actual B2766 core"
  let child := ``the_same_original_perturbed_weak_body_has_zero_selfdual_curvature_on_its_actual_core
  let some c := env.find? child | throwError "Missing actual retained-core theorem"
  let some v := c.value? (allowOpaque := true) | throwError "Missing actual retained-core proof"
  for (parent, mod) in #[(``OriginalPerturbedBodyHasItsSignedFiniteEnergy.the_same_original_perturbed_body_has_its_signed_finite_energy,
      `KnotHolonomy.ProofExecution20261113.OriginalPerturbedBodyHasItsSignedFiniteEnergy),
    (``OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds.the_three_original_signed_curvatures_split_over_the_same_core_and_two_uncut_ends,
      `KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds),
    (``OriginalASDClosedPerturbedZeroHasItsActualCoreResidualSequence.the_same_original_closed_perturbed_zero_has_its_actual_core_residual_sequence,
      `KnotHolonomy.ProofExecution20261113.OriginalASDClosedPerturbedZeroHasItsActualCoreResidualSequence),
    (``OriginalASDUnweightedCurvatureIncrementOnItsNativeClosures.the_same_original_unweighted_connection_has_its_bounded_weak_curvature_increment,
      `KnotHolonomy.ProofExecution20261113.OriginalASDUnweightedCurvatureIncrementOnItsNativeClosures),
    (``OriginalASDFlatReferenceGivesItsActualAffineCurvature.the_original_flat_end_reference_supplies_the_same_affine_curvature_and_equation_offset,
      `KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature),
    (``OriginalASDFlatReferenceHasItsActualFiniteJetEnergy.the_same_original_flat_reference_curvature_has_all_native_finite_jets,
      `KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceHasItsActualFiniteJetEnergy),
    (``OriginalASDWeakCurvatureIsDeterminedByTheSameConfiguration.the_same_original_weak_curvature_is_determined_by_the_completed_configuration,
      `KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureIsDeterminedByTheSameConfiguration),
    (``OriginalASDHasItsActualSignedPhysicalEndCoordinates.the_original_asd_has_its_actual_signed_physical_end_coordinates,
      `KnotHolonomy.ProofExecution20261113.OriginalASDHasItsActualSignedPhysicalEndCoordinates),
    (``OriginalASDActualSourceFramesMeasureTheirSignedHodgeVolume.the_actual_source_frames_measure_their_signed_hodge_volume,
      `KnotHolonomy.ProofExecution20261113.OriginalASDActualSourceFramesMeasureTheirSignedHodgeVolume)] do
    let origin := (env.getModuleIdxFor? parent).map (fun idx => env.header.moduleNames[idx]!)
    unless origin == some mod && c.isTheorem && v.getUsedConstants.contains parent do
      throwError "Missing actual fixed original parent {parent} in {child} (origin {origin})"
    let info ← IO.mkRef (#[] : Array Nat)
    let scan : BaseIO Unit := v.forEach fun e => do
      if e.isApp && e.getAppFn.isConstOf parent then info.modify (·.push e.getAppNumArgs')
    liftM scan
    let counts ← info.get
    let maxArity := counts.foldl max 0
    let n := (counts.filter (· == maxArity)).size
    unless maxArity > 0 && n > 0 do throwError "Missing actual application to exact original parent {parent}"
    logInfo m!"B2766_ACTUAL_ORIGINAL_APPLICATION {parent} origin={mod} argc={maxArity} count={n}"
  logInfo m!"B2766_RECURSIVE_DECLARATIONS {decls.length}"
  logInfo "B2766_RECURSIVE_STD3"

#print axioms the_same_original_perturbed_weak_body_has_zero_selfdual_curvature_on_its_actual_core

end KnotHolonomy.ProofExecution20261113.OriginalPerturbedBodyVanishingSelfDualCurvatureOnItsActualCore
