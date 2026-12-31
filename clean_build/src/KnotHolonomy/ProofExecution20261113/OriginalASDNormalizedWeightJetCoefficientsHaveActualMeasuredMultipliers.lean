import KnotHolonomy.ProofExecution20261113.OriginalASDWeightHasGlobalNormalizedPhysicalCovariantJetBounds
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeReferenceLaplacianCommutesWithItsHigherTrace

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open private scalar_jets_pullback scalar_jet_step from KnotHolonomy.ProofExecution20261113.OriginalASDCompactBodyWeightHasAllItsNormalizedPhysicalJetBounds

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedWeightJetCoefficientsHaveActualMeasuredMultipliers

universe u

set_option backward.isDefEq.respectTransparency false

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1493:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_91c511daf1a3_B1493_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS"


section MeasurableTensorEvaluation

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

set_option linter.style.haveILetI false in
/-- Evaluate a smooth real covariant tensor on measurable native tangent sections. -/
private theorem measurable_tensor_evaluation {d : ℕ}
    (T : CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial M ℝ) d)
    (hT : CovariantSobolev.SmoothTensor ℝ T)
    (X : Fin d → (q : M) → TangentSpace (𝓡 4) q)
    (hX : ∀ i, @Measurable M (TangentBundle (𝓡 4) M) ‹MeasurableSpace M› (borel _)
      (fun q => ⟨q, X i q⟩)) :
    Measurable (fun q => T q (fun i => X i q)) := by
  classical
  letI : MeasurableSpace (Model 4) := borel _
  letI : BorelSpace (Model 4) := ⟨rfl⟩
  letI : MeasurableSpace (TangentBundle (𝓡 4) M) := borel _
  letI : BorelSpace (TangentBundle (𝓡 4) M) := ⟨rfl⟩
  let Tan := TangentSpace (𝓡 4) (M := M)
  let U := CountableChartCover.patches (H := Model 4) (F := Model 4) (V := Tan)
  let value : M → ℝ := fun q => T q (fun i => X i q)
  have hcover : ∀ q, ∃ n, q ∈ U n := CountableChartCover.patches_cover
  have hU : ∀ n, MeasurableSet (U n) := CountableChartCover.patches_measurable
  have hlocal (n : ℕ) : CountableBorelPatch.LocalMeasurable (U n) value := by
    change Measurable (fun q : U n => value q.val)
    cases hc : CountableChartCover.centers (H := Model 4) (F := Model 4) (V := Tan) n with
    | none =>
      intro B _
      have he : (fun q : U n => value q.val) ⁻¹' B = ∅ := by
        ext q
        have hq := q.property
        simp [U, CountableChartCover.patches, hc] at hq
      rw [he]
      exact MeasurableSet.empty
    | some a =>
      let e := trivializationAt (Model 4) Tan a
      have hbase (q : U n) : q.val ∈ e.baseSet := by
        have hq' : q.val ∈ (chartAt (Model 4) a).source ∩ e.baseSet := by
          simpa only [U, CountableChartCover.patches, hc, CountableChartCover.neighborhood]
            using q.property
        exact hq'.2
      let b := EuclideanSpace.basisFun (Fin 4) ℝ
      let x (i : Fin d) (q : U n) : Model 4 := (e ⟨q.val, X i q.val⟩).2
      let coord : TangentBundle (𝓡 4) M → Model 4 :=
        e.source.piecewise (fun y => (e y).2) (fun _ => 0)
      have hcoord : Measurable coord :=
        (e.continuousOn.snd).measurable_piecewise continuousOn_const e.open_source.measurableSet
      have hx (i : Fin d) : Measurable (x i) := by
        have heq : coord ∘ (fun q : M => (⟨q, X i q⟩ : TangentBundle (𝓡 4) M)) ∘
            (Subtype.val : U n → M) = x i := by
          funext q
          have hmem : (⟨q.val, X i q.val⟩ : TangentBundle (𝓡 4) M) ∈ e.source :=
            e.mem_source.mpr (hbase q)
          simp only [Function.comp_apply, coord, x, Set.piecewise_eq_of_mem _ _ _ hmem]
        rw [← heq]
        exact hcoord.comp ((hX i).comp measurable_subtype_coe)
      have hexpand (i : Fin d) (q : U n) :
          (∑ k : Fin 4, (x i q) k • e.symmL ℝ q.val (b k)) = X i q.val := by
        have hb : (∑ k : Fin 4, (x i q) k • b k) = x i q := b.sum_repr (x i q)
        calc
          _ = e.symmL ℝ q.val (∑ k : Fin 4, (x i q) k • b k) := by
            rw [map_sum]
            simp only [map_smul]
          _ = X i q.val := by
            rw [hb]
            change e.symmL ℝ q.val (e ⟨q.val, X i q.val⟩).2 = X i q.val
            rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) (hbase q)]
            exact e.symmL_continuousLinearMapAt (hbase q) (X i q.val)
      let c (β : Fin d → Fin 4) (q : M) : ℝ :=
        T q (fun i => e.symmL ℝ q (b (β i)))
      have hcMeas (β : Fin d → Fin 4) : Measurable (fun q : U n => c β q.val) := by
        have htotal := OriginalRealTensorSmooth.tensorEvaluation_contMDiffOn ℝ T hT
          e.baseSet e.open_baseSet (fun i q => e.symmL ℝ q (b (β i)))
          (fun i => original_fixed_tangent_model_field_smooth_on a (b (β i)))
        have hs : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (c β) e.baseSet := by
          intro q hq
          exact ((KnotHolonomy.Dots.Development.GaugeGeometry.contMDiffAt_trivial_section_iff
              (𝓡 4) ℝ (c β) q).mp
            ((htotal q hq).contMDiffAt (e.open_baseSet.mem_nhds hq))).contMDiffWithinAt
        exact (hs.continuousOn.comp_continuous continuous_subtype_val hbase).measurable
      have he : (fun q : U n => value q.val) = fun q : U n =>
          ∑ β : Fin d → Fin 4, (∏ i, (x i q) (β i)) * c β q.val := by
        funext q
        change T q.val (fun i => X i q.val) =
          ∑ β : Fin d → Fin 4, (∏ i, (x i q) (β i)) * c β q.val
        calc
          _ = T q.val (fun i => ∑ k : Fin 4,
              (x i q) k • e.symmL ℝ q.val (b k)) :=
            congrArg (T q.val) (funext fun i => (hexpand i q).symm)
          _ = ∑ β : Fin d → Fin 4,
              T q.val (fun i => (x i q) (β i) • e.symmL ℝ q.val (b (β i))) :=
            (T q.val).toMultilinearMap.map_sum _
          _ = _ := by
            apply Finset.sum_congr rfl
            intro β _
            exact (T q.val).toMultilinearMap.map_smul_univ
              (fun i => (x i q) (β i)) (fun i => e.symmL ℝ q.val (b (β i)))
      rw [he]
      exact Finset.measurable_sum _ (fun β _ =>
        (Finset.measurable_prod _ (fun i _ =>
          (EuclideanSpace.proj (β i)).continuous.measurable.comp (hx i))).mul (hcMeas β))
  exact CountableBorelPatch.patch_measurable U hcover hU (fun _ => value) hlocal

end MeasurableTensorEvaluation

run_cmd recordBoundary "MEASURABLE_TENSOR_EVALUATION"

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
theorem the_same_all_order_normalized_weight_coefficients_act_boundedly_on_the_actual_measured_slots :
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
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  S.GeometryConditions →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ∀ reducible : Bool → Prop,
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
    ∀ region : Bool → Set P,
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    let μ := S.measure;
    let g := S.metricData.metric;
    let r := ASDDomains.coefficientDimension;
    let Z := fun p k : ℕ => CovariantSobolev.JetValue (n := 4) (r := r) p k;
    ∃ (hw : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight)
      (hwi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => (S.weight q)⁻¹)),
      let J := originalRealScalarJet g S.weight hw;
      let Ji := originalRealScalarJet g (fun q : P => (S.weight q)⁻¹) hwi;
      ∀ j : ℕ, ∃ C > (0 : ℝ),
        ∀ i : Fin (CovariantSobolev.tensorRank 0 j) → Fin 4,
          let plus := fun q : P => (S.weight q)⁻¹ *
            J j q (fun l => CovariantSobolev.metricFrame g q (i l));
          let minus := fun q : P => S.weight q *
            Ji j q (fun l => CovariantSobolev.metricFrame g q (i l));
          Measurable plus ∧ Measurable minus ∧
          (∀ q, ‖plus q‖ ≤ C ∧ ‖minus q‖ ≤ C) ∧
          ∀ p k : ℕ,
            ∃ (M₁ M₂ : Lp (Z p k) 2 μ →L[ℝ] Lp (Z p k) 2 μ),
              ‖M₁‖ ≤ C ∧ ‖M₂‖ ≤ C ∧
              ∀ x : Lp (Z p k) 2 μ,
                (fun q : P => M₁ x q) =ᵐ[μ] (fun q => plus q • x q) ∧
                (fun q : P => M₂ x q) =ᵐ[μ] (fun q => minus q • x q) := by
  classical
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
  letI := G.ambientSecondCountable
  letI : BorelSpace P := ⟨rfl⟩
  intro Tan TanMap hGeom hframe reducible hWeight region hRegionOpen hRegion μ g r Z
  have hb :=
    OriginalASDWeightHasGlobalNormalizedPhysicalCovariantJetBounds.the_actual_weight_and_reciprocal_have_all_global_normalized_physical_covariant_bounds
      S hGeom reducible hWeight region hRegionOpen hRegion
  obtain ⟨_, _, hw, hwi, hBounds⟩ := hb
  let J := originalRealScalarJet g S.weight hw
  let Ji := originalRealScalarJet g (fun q : P => (S.weight q)⁻¹) hwi
  refine ⟨hw, hwi, ?_⟩
  dsimp only
  intro j
  obtain ⟨C, hC, hCbound⟩ := hBounds j
  refine ⟨C, hC, ?_⟩
  intro i
  let X (l : Fin (CovariantSobolev.tensorRank 0 j)) (q : P) :=
    CovariantSobolev.metricFrame g q (i l)
  have hX (l : Fin (CovariantSobolev.tensorRank 0 j)) :
      @Measurable P (TangentBundle (𝓡 4) P) (borel P) (borel _)
        (fun q => ⟨q, X l q⟩) :=
    original_actual_preferred_CFC_metric_frame_measurable g hframe (i l)
  let plus : P → ℝ := fun q => (S.weight q)⁻¹ * J j q (fun l => X l q)
  let minus : P → ℝ := fun q => S.weight q * Ji j q (fun l => X l q)
  have hPlus : Measurable plus := hwi.continuous.measurable.mul
    (measurable_tensor_evaluation (J j) (original_real_scalar_jet_smooth g S.weight hw j) X hX)
  have hMinus : Measurable minus := hw.continuous.measurable.mul
    (measurable_tensor_evaluation (Ji j)
      (original_real_scalar_jet_smooth g (fun q : P => (S.weight q)⁻¹) hwi j) X hX)
  have hBound (q : P) : ‖plus q‖ ≤ C ∧ ‖minus q‖ ≤ C :=
    hCbound q (fun l => X l q) (fun l =>
      (original_preferred_metric_frame_has_native_unit_length g q (i l)).le)
  refine ⟨hPlus, hMinus, hBound, ?_⟩
  intro p k
  obtain ⟨M₁, hM₁, hval₁⟩ := bounded_real_scalar_L2_multiplier μ (F := Z p k)
    plus hPlus C hC.le (fun q => (hBound q).1)
  obtain ⟨M₂, hM₂, hval₂⟩ := bounded_real_scalar_L2_multiplier μ (F := Z p k)
    minus hMinus C hC.le (fun q => (hBound q).2)
  exact ⟨M₁, M₂, hM₁, hM₂, fun x => ⟨hval₁ x, hval₂ x⟩⟩

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_all_order_normalized_weight_coefficients_act_boundedly_on_the_actual_measured_slots

end KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedWeightJetCoefficientsHaveActualMeasuredMultipliers
