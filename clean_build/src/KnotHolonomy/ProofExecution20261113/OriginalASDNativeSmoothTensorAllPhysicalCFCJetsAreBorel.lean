import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000
set_option maxHeartbeats 17000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1152:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_31f059a125c0_B1152_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.style.haveILetI false in
/-- Evaluate the same native tensor in the preferred frame, using fixed smooth
chart fields on each countable patch. -/
theorem the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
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
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor E p),
    CovariantSobolev.SmoothTensor ad T →
    ∀ (w : P → ℝ), @Measurable P ℝ (borel P) (borel ℝ) w →
    ∀ (j : ℕ),
      let Jet := CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) p j;
      @Measurable P Jet (borel P) (borel Jet)
        (CovariantSobolev.weightedJet ad g Dref.val b w T j) := by
  intro K disk ν omega S G P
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
  intro E J g Aref Dref b ad Adj Tan AdjMap TanMap hAdj hTan p T hT w hw j Jet
  classical
  letI : BorelSpace P := ⟨rfl⟩
  letI : MeasurableSpace ad := borel ad
  letI : BorelSpace ad := ⟨rfl⟩
  letI : MeasurableSpace AdjMap := borel AdjMap
  letI : BorelSpace AdjMap := ⟨rfl⟩
  letI : MeasurableSpace (Model 4) := borel (Model 4)
  letI : BorelSpace (Model 4) := ⟨rfl⟩
  letI : MeasurableSpace (TangentBundle (𝓡 4) P) := borel (TangentBundle (𝓡 4) P)
  letI : BorelSpace (TangentBundle (𝓡 4) P) := ⟨rfl⟩
  let Q := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT j
  have hQ : CovariantSobolev.SmoothTensor ad Q :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref T hT j
  have hFrame (i : Fin 4) : Measurable
      (fun q : P => (⟨q, CovariantSobolev.metricFrame g q i⟩ : TangentBundle (𝓡 4) P)) :=
    original_actual_preferred_CFC_metric_frame_measurable g hTan i
  let fromJet (α : Fin (CovariantSobolev.tensorRank p j) → Fin 4) (q : P) :=
    Q q (fun k => CovariantSobolev.metricFrame g q (α k))
  have hPreferred (α : Fin (CovariantSobolev.tensorRank p j) → Fin 4) :
      Measurable (fun q => CovariantSobolev.fiberCoordinates ad q (fromJet α q)) := by
    let U := CountableChartCover.patches (H := Model 4) (F := ad) (V := Adj)
    let f := fun q => CovariantSobolev.fiberCoordinates ad q (fromJet α q)
    have hcover : ∀ q, ∃ n, q ∈ U n := CountableChartCover.patches_cover
    have hU : ∀ n, MeasurableSet (U n) := CountableChartCover.patches_measurable
    have hlocal (n : ℕ) : CountableBorelPatch.LocalMeasurable (U n) f := by
      change Measurable (fun q : U n => f q.val)
      cases hc : CountableChartCover.centers (H := Model 4) (F := ad) (V := Adj) n with
      | none =>
        intro B _
        have he : (fun q : U n => f q.val) ⁻¹' B = ∅ := by
          ext q
          have hq := q.property
          simp [U, CountableChartCover.patches, hc] at hq
        rw [he]
        exact MeasurableSet.empty
      | some a =>
        let ea := trivializationAt ad Adj a
        let et := trivializationAt (Model 4) Tan a
        have hbase (q : U n) : q.val ∈ et.baseSet ∩ ea.baseSet := by
          simpa only [U, CountableChartCover.patches, hc, CountableChartCover.neighborhood,
            ea, et, TangentBundle.trivializationAt_baseSet] using q.property
        let V (i : Fin 4) (q : P) := et.symmL ℝ q (EuclideanSpace.basisFun (Fin 4) ℝ i)
        let c (k : Fin (CovariantSobolev.tensorRank p j)) (q : U n) : Model 4 :=
          et.continuousLinearMapAt ℝ q.val (CovariantSobolev.metricFrame g q.val (α k))
        have hcMeas (k : Fin (CovariantSobolev.tensorRank p j)) : Measurable (c k) := by
          let z (q : U n) : TangentBundle (𝓡 4) P :=
            ⟨q.val, CovariantSobolev.metricFrame g q.val (α k)⟩
          have hz (q : U n) : z q ∈ et.source := et.mem_source.mpr (hbase q).1
          have hzMeas : Measurable z := (hFrame (α k)).comp measurable_subtype_coe
          have hRead : Continuous (fun z : et.source => (et z.val).2) :=
            (continuousOn_iff_continuous_domRestrict.mp et.continuousOn).snd
          have hValue (q : U n) : c k q = (et (z q)).2 :=
            et.continuousLinearMapAt_apply_of_mem ℝ (hbase q).1 _
          rw [show c k = (fun q : U n => (et (z q)).2) from funext hValue]
          simpa only [Function.comp_def] using
            hRead.measurable.comp (hzMeas.subtype_mk (h := hz))
        let m (β : Fin (CovariantSobolev.tensorRank p j) → Fin 4) (q : U n) : ad :=
          ea.continuousLinearMapAt ℝ q.val (Q q.val (fun k => V (β k) q.val))
        have hm (β : Fin (CovariantSobolev.tensorRank p j) → Fin 4) : Measurable (m β) := by
          have hSmooth := AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J Q hQ
            et.baseSet et.open_baseSet (fun k => V (β k))
            (fun k => original_fixed_tangent_model_field_smooth_on a
              (EuclideanSpace.basisFun (Fin 4) ℝ (β k)))
          have hTotal := hSmooth.continuousOn.comp_continuous
            (continuous_subtype_val : Continuous (Subtype.val : U n → P)) (fun q => (hbase q).1)
          have hmContinuous : Continuous (m β) := by
            have he : m β = (fun q : U n =>
                (ea (⟨q.val, Q q.val (fun k => V (β k) q.val)⟩ : TotalSpace ad Adj)).2) := by
              funext q
              exact ea.continuousLinearMapAt_apply_of_mem ℝ (hbase q).2 _
            rw [he]
            exact (ea.continuousOn.comp_continuous hTotal
              (fun q => ea.mem_source.mpr (hbase q).2)).snd
          exact hmContinuous.measurable
        let fFixed (q : U n) := ea.continuousLinearMapAt ℝ q.val (fromJet α q.val)
        have hFixed : Measurable fFixed := by
          have he : fFixed = fun q : U n =>
              ∑ β : Fin (CovariantSobolev.tensorRank p j) → Fin 4,
                (∏ k, c k q (β k)) • m β q := by
            funext q
            have hExpand (k : Fin (CovariantSobolev.tensorRank p j)) :
                CovariantSobolev.metricFrame g q.val (α k) =
                  ∑ i : Fin 4, (c k q i) • V i q.val := by
              have he := congrArg (et.symmL ℝ q.val)
                ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (c k q))
              simpa only [EuclideanSpace.basisFun_repr, map_sum, map_smul, V, c,
                et.symmL_continuousLinearMapAt (hbase q).1] using he.symm
            have hTuple : (fun k => CovariantSobolev.metricFrame g q.val (α k)) =
                (fun k => ∑ i : Fin 4, (c k q i) • V i q.val) := funext hExpand
            dsimp only [fFixed, fromJet]
            rw [hTuple]
            change ea.continuousLinearMapAt ℝ q.val
              ((Q q.val).toMultilinearMap (fun k => ∑ i : Fin 4, (c k q i) • V i q.val)) = _
            rw [MultilinearMap.map_sum, map_sum]
            apply Finset.sum_congr rfl
            intro β _
            rw [(Q q.val).toMultilinearMap.map_smul_univ, map_smul]
            rfl
          rw [he]
          exact Finset.measurable_sum _ (fun β _ =>
            (Finset.measurable_prod _ (fun k _ =>
              (EuclideanSpace.proj (β k)).continuous.measurable.comp (hcMeas k))).smul (hm β))
        let readOp (q : U n) :=
          ((trivializationAt ad Adj q.val).continuousLinearMapAt ℝ q.val).comp (ea.symmL ℝ q.val)
        have hOp : Measurable readOp := (hAdj a).comp measurable_subtype_coe
        have hApplied : Measurable (fun q : U n => readOp q (fFixed q)) :=
          (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ad) (F := ad)).continuous.measurable.comp
            (hOp.prodMk hFixed)
        have he : (fun q : U n => f q.val) = (fun q : U n => readOp q (fFixed q)) := by
          funext q
          dsimp only [f, readOp, fFixed, ContinuousLinearMap.comp_apply]
          rw [ea.symmL_continuousLinearMapAt (hbase q).2]
          exact congrFun ((trivializationAt ad Adj q.val).coe_continuousLinearEquivAt_eq
            (R := ℝ) (mem_baseSet_trivializationAt ad Adj q.val)) (fromJet α q.val)
        rw [he]
        exact hApplied
    exact CountableBorelPatch.patch_measurable U hcover hU (fun _ => f) hlocal
  let modelRead := originalModelCFCCoefficientEquiv ASDDomains.coefficientDimension b
  let Index := CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) p j
  letI : MeasurableSpace (EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension)) := borel _
  letI : BorelSpace (EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension)) := ⟨rfl⟩
  letI : MeasurableSpace Jet := borel Jet
  letI : BorelSpace Jet := ⟨rfl⟩
  let uRead (q : P) (idx : Index) := w q * modelRead (CovariantSobolev.fiberCoordinates ad q
    (fromJet idx.1 q)) idx.2
  have hRead : Measurable uRead := Measurable.of_eval fun idx =>
    hw.mul ((EuclideanSpace.proj idx.2).continuous.measurable.comp
      (modelRead.continuous.measurable.comp (hPreferred idx.1)))
  have hVector : Measurable (fun q => (WithLp.toLp 2 (uRead q) : Jet)) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Index => ℝ)).symm.continuous.measurable).comp hRead
  have hValue : CovariantSobolev.weightedJet ad g Dref.val b w T j =
      (fun q => (WithLp.toLp 2 (uRead q) : Jet)) := by
    funext q
    apply PiLp.ext
    intro idx
    have hJet := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value
      E J g Aref Dref T hT j q) (fun k => CovariantSobolev.metricFrame g q (idx.1 k))
    have hCoeff := congrArg (fun v : EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension) => v idx.2)
      (original_actual_native_CFC_fiber_coefficients_equal_fixed_model_CFC
        E J ASDDomains.coefficientDimension b q (fromJet idx.1 q))
    change w q * CovariantSobolev.metricFiberCoefficient ad b q
      (CovariantSobolev.jetAt ad g Dref.val T j q (fun k =>
        CovariantSobolev.metricFrame g q (idx.1 k))) idx.2 = uRead q idx
    rw [← hJet]
    exact congrArg (w q * ·) hCoeff
  rw [hValue]
  exact hVector

run_cmd recordBoundary "NATIVE_WEIGHTED_JET_PROVED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel
