import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure
import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryColumns
import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryCoordinateSmooth
import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
open Set Bundle Manifold Module KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4StereographicMetric KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory Function MeasureTheory Filter KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
open scoped BigOperators Manifold ContDiff TensorProduct InnerProductSpace MeasureTheory ENNReal _root_.Topology Bundle KnotHolonomy.ProofExecution20261113.S4RoundVolume

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4NativePairedWeightedSpectralCoordinateNorm
universe u

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B595:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2de8438d5f02_B595_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B595" then
    IO.FS.withFile "B595_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"




private abbrev S4 := S4StereographicMetric.S4
private abbrev μ := S4RoundVolume.roundVolume
private abbrev ν := (volume : Measure E4).withDensity
  (fun x : E4 => ENNReal.ofReal (conformalFactor x ^ 4))
private abbrev Index := Fin 2 × Fin 2
private abbrev Coordinates := EuclideanSpace ℂ Index
private theorem chart_preserves_round_measure (chart : Bool) :
    MeasurePreserving (sphereMap chart) ν μ where
  measurable := (sphereMap_smooth chart ∞).continuous.measurable
  map_eq := (S4OutwardRoundVolumeMeasure.roundVolume_stereographic_integral chart).1.symm

private def columnReadout {V : S4 → Type u}
    [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
    (c : Index → (p : S4) → V p) (p : S4) : V p →ₗ[ℂ] Coordinates where
  toFun z := WithLp.toLp 2 (fun i => inner ℂ (c i p) z)
  map_add' z w := by
    apply PiLp.ext
    intro i
    simp only [PiLp.add_apply, PiLp.toLp_apply, inner_add_right]
  map_smul' a z := by
    apply PiLp.ext
    intro i
    simp only [PiLp.smul_apply, PiLp.toLp_apply, RingHom.id_apply, inner_smul_right, smul_eq_mul]

section RawCoordinates

variable {V : S4 → Type u}
variable [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
variable [TopologicalSpace (Bundle.TotalSpace TensorModel V)] [FiberBundle TensorModel V]
variable [VectorBundle ℝ TensorModel V]

private def extendedReadout (U : Set S4) (L : (p : S4) → V p →ₗ[ℝ] Coordinates) :
    Bundle.TotalSpace TensorModel V → Coordinates := by
  classical
  exact (Bundle.TotalSpace.proj ⁻¹' U).piecewise
    (fun q => L q.proj q.snd) (fun _ => 0)

private theorem extendedReadout_on_base (U : Set S4) (L : (p : S4) → V p →ₗ[ℝ] Coordinates)
    (p : S4) (v : V p) (hp : p ∈ U) :
    extendedReadout U L (Bundle.TotalSpace.mk' TensorModel p v) = L p v := by
  classical
  unfold extendedReadout
  exact Set.piecewise_eq_of_mem _ _ _ hp


private theorem integral_lp_norm_sq (m : Measure E4) (f : MeasureTheory.Lp Coordinates 2 m) :
    (∫ x : E4, ‖f x‖ ^ 2 ∂m) = ‖f‖ ^ 2 := by
  calc
    (∫ x : E4, ‖f x‖ ^ 2 ∂m) = ∫ x : E4, RCLike.re (inner ℂ (f x) (f x)) ∂m :=
      integral_congr_ae (Eventually.of_forall fun x =>
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (f x))
    _ = RCLike.re (∫ x : E4, inner ℂ (f x) (f x) ∂m) :=
      integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) f f)
    _ = ‖f‖ ^ 2 := by
      rw [← MeasureTheory.L2.inner_def]
      exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) f).symm

run_cmd recordBoundary "BOCHNER_NORM_SQUARE_READY"

private theorem weighted_chart_readout_norm (U : Set S4) (L : (p : S4) → V p →ₗ[ℝ] Coordinates)
    (hU : IsOpen U)
    (hContinuous : ContinuousOn (fun q : Bundle.TotalSpace TensorModel V => L q.proj q.snd)
      (Bundle.TotalSpace.proj ⁻¹' U))
    (hIso : ∀ p ∈ U, ∀ z : V p, ‖L p z‖ = ‖z‖)
    (s : RoundL2Raw V) (chart : Bool) :
    let O := sphereMap chart ⁻¹' U
    let f := fun x : E4 => L (sphereMap chart x) (s.1 (sphereMap chart x))
    ∃ h : MemLp f 2 (ν.restrict O), ‖h.toLp f‖ ^ 2 ≤ ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ := by
  classical
  letI : MeasurableSpace (Bundle.TotalSpace TensorModel V) := borel _
  letI : BorelSpace (Bundle.TotalSpace TensorModel V) := ⟨rfl⟩
  intro O f
  let g := fun p : S4 => extendedReadout U L (Bundle.TotalSpace.mk' TensorModel p (s.1 p))
  have hOpen : IsOpen ((Bundle.TotalSpace.proj : Bundle.TotalSpace TensorModel V → S4) ⁻¹' U) :=
    hU.preimage (FiberBundle.continuous_proj TensorModel V)
  have hm : Measurable (extendedReadout U L) :=
    hContinuous.measurable_piecewise continuousOn_const hOpen.measurableSet
  have hLift : AEMeasurable (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) μ := s.2.1
  have hg : AEStronglyMeasurable g μ := (hm.comp_aemeasurable hLift).aestronglyMeasurable
  have hSq : AEStronglyMeasurable (fun p => ‖g p‖ ^ 2) μ :=
    (continuous_pow (M := ℝ) 2).comp_aestronglyMeasurable hg.norm
  have hEnergy (p : S4) : ‖g p‖ ^ 2 ≤ ‖s.1 p‖ ^ 2 := by
    by_cases hp : p ∈ U
    · change ‖extendedReadout U L (Bundle.TotalSpace.mk' TensorModel p (s.1 p))‖ ^ 2 ≤ ‖s.1 p‖ ^ 2
      rw [extendedReadout_on_base U L p (s.1 p) hp, hIso p hp]
    · have hZero : g p = 0 := by
        unfold g extendedReadout
        apply Set.piecewise_eq_of_notMem
        exact hp
      rw [hZero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact sq_nonneg _
  have hgInt : Integrable (fun p => ‖g p‖ ^ 2) μ :=
    s.2.2.mono_nonneg hSq (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hEnergy)
  have hgLp : MemLp g 2 μ := (memLp_two_iff_integrable_sq_norm hg).2 hgInt
  let G := fun x : E4 => g (sphereMap chart x)
  have hPush := chart_preserves_round_measure chart
  have hGLp : MemLp G 2 ν := hgLp.comp_measurePreserving hPush
  have hGInt : Integrable (fun x => ‖G x‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hGLp.aestronglyMeasurable).1 hGLp
  have hO : MeasurableSet O := (hU.preimage (sphereMap_smooth chart ∞).continuous).measurableSet
  have hAE : G =ᵐ[ν.restrict O] f := by
    filter_upwards [ae_restrict_mem hO] with x hx
    exact extendedReadout_on_base U L (sphereMap chart x) (s.1 (sphereMap chart x)) hx
  have h : MemLp f 2 (ν.restrict O) :=
    MemLp.ae_eq hAE (hGLp.mono_measure Measure.restrict_le_self)
  have hMapped : AEStronglyMeasurable (fun p => ‖g p‖ ^ 2) (Measure.map (sphereMap chart) ν) :=
    hPush.map_eq.symm ▸ hSq
  have hChange : (∫ x : E4, ‖G x‖ ^ 2 ∂ν) = ∫ p : S4, ‖g p‖ ^ 2 ∂μ := by
    calc
      (∫ x : E4, ‖G x‖ ^ 2 ∂ν) = ∫ p : S4, ‖g p‖ ^ 2 ∂Measure.map (sphereMap chart) ν :=
        (integral_map hPush.measurable.aemeasurable hMapped).symm
      _ = _ := by rw [hPush.map_eq]
  refine ⟨h, ?_⟩
  calc
    ‖h.toLp f‖ ^ 2 = ∫ x : E4, ‖h.toLp f x‖ ^ 2 ∂(ν.restrict O) :=
      (integral_lp_norm_sq (ν.restrict O) (h.toLp f)).symm
    _ = ∫ x : E4, ‖G x‖ ^ 2 ∂(ν.restrict O) := by
      apply integral_congr_ae
      filter_upwards [h.coeFn_toLp, hAE] with x hf hG
      rw [hf, hG]
    _ ≤ ∫ x : E4, ‖G x‖ ^ 2 ∂ν :=
      integral_mono_measure Measure.restrict_le_self
        (Eventually.of_forall fun _ => sq_nonneg _) hGInt
    _ = ∫ p : S4, ‖g p‖ ^ 2 ∂μ := hChange
    _ ≤ ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ :=
      integral_mono_ae hgInt s.2.2 (Eventually.of_forall hEnergy)

end RawCoordinates

run_cmd recordBoundary "ORIGINAL_WEIGHTED_CHART_RAW_NORM_READY"

set_option synthInstance.maxHeartbeats 60000 in
theorem native_plus_weighted_chart_coordinate_norm_le_original_round_norm :
  let S4 := S4StereographicMetric.S4;
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
      letI := (plusRealPrebundle E).totalSpaceTopology;
      letI := (minusRealPrebundle E).totalSpaceTopology;
      letI := (plusRealPrebundle E).toFiberBundle;
      letI := (minusRealPrebundle E).toFiberBundle;
      letI := (plusRealPrebundle E).toVectorBundle;
      letI := (minusRealPrebundle E).toVectorBundle;
      letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
      letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
      let V := TwistedPlus E;
      let μ := S4RoundVolume.roundVolume;
      ∀ s : RoundL2Raw V,
      ∀ (a b : S4) (chart : Bool),
      let U := S4LocalTwistedCharts.plusBase E a b;
      let e := S4LocalTwistedCharts.plusChart a;
      let c := fun (ij : Fin 2 × Fin 2) (p : S4) =>
        (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ ij.1)) ⊗ₜ[ℂ]
          (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b ij.2 p);
      let model := EuclideanSpace ℂ (Fin 2 × Fin 2);
      let coord := fun (p : S4) (z : V p) =>
        (WithLp.toLp 2 (fun ij : Fin 2 × Fin 2 => inner ℂ (c ij p) z) : model);
      let O := Set.preimage (sphereMap chart) (S4LocalTwistedCharts.plusBase E a b ∩ S4LocalTwistedCharts.minusBase E a b);
      let μw := (volume : Measure E4).withDensity (fun x : E4 => ENNReal.ofReal (conformalFactor x ^ 4));
      let f := fun x : E4 => coord (sphereMap chart x) (s.1 (sphereMap chart x));
      (∀ x : E4, x ∈ O → ‖f x‖ = ‖s.1 (sphereMap chart x)‖) ∧
      ∃ h : MemLp f 2 (μw.restrict O), ‖h.toLp f‖ ^ 2 ≤ ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ := by
  intro S4' E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  let fiberProof := @weighted_chart_readout_norm (TwistedPlus E)
  let normedProof := @fiberProof (fun p => inferInstanceAs (NormedAddCommGroup (TwistedPlus E p)))
  let realProof := @normedProof (fun p => inferInstanceAs (NormedSpace ℝ (TwistedPlus E p)))
  let topologicalProof := @realProof (plusRealPrebundle E).totalSpaceTopology
  let bundleProof := @topologicalProof (plusRealPrebundle E).toFiberBundle
  let vectorBundleProof := @bundleProof (plusRealPrebundle E).toVectorBundle
  intro V μ' s a b chart U e c model coord O μw f
  let L (p : S4) : TwistedPlus E p →ₗ[ℝ] Coordinates := (columnReadout c p).restrictScalars ℝ
  let common := plusBase E a b ∩ minusBase E a b
  have hPlusOpen : IsOpen (plusBase E a b) :=
    (plusChart a).open_baseSet.inter (fundamentalChart E b).open_baseSet
  have hMinusOpen : IsOpen (minusBase E a b) :=
    (minusChart a).open_baseSet.inter (fundamentalChart E b).open_baseSet
  have hCommon : IsOpen common := hPlusOpen.inter hMinusOpen
  have hOriginalCont : ContinuousOn
      (fun q : Bundle.TotalSpace TensorModel (TwistedPlus E) => L q.proj q.snd)
      (Bundle.TotalSpace.proj ⁻¹' U) :=
    (S4TwistedUnitaryCoordinateSmooth.twistedPlus_unitary_coordinate_smooth E a b).1.continuousOn
  have hCont : ContinuousOn
      (fun q : Bundle.TotalSpace TensorModel (TwistedPlus E) => L q.proj q.snd)
      (Bundle.TotalSpace.proj ⁻¹' common) :=
    hOriginalCont.mono fun _ h => h.1
  have hIso (p : S4) (hp : p ∈ common) (z : TwistedPlus E p) : ‖L p z‖ = ‖z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    calc
      ‖L p z‖ ^ 2 = ∑ ij : Index, ‖inner ℂ (c ij p) z‖ ^ 2 :=
        EuclideanSpace.norm_sq_eq (L p z)
      _ = _ := (((S4TwistedUnitaryColumns.twistedPlus_unitary_columns E a b).2 p hp.1).2 z).2
  refine ⟨fun x hx => hIso (sphereMap chart x) hx (s.1 (sphereMap chart x)), ?_⟩
  let readoutProof := vectorBundleProof common L hCommon hCont hIso
  exact readoutProof s chart

run_cmd recordBoundary "ORIGINAL_PLUS_PARSEVAL_AND_WEIGHTED_NORM_READY"

set_option synthInstance.maxHeartbeats 60000 in
theorem native_minus_weighted_chart_coordinate_norm_le_original_round_norm :
  let S4 := S4StereographicMetric.S4;
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
      letI := (plusRealPrebundle E).totalSpaceTopology;
      letI := (minusRealPrebundle E).totalSpaceTopology;
      letI := (plusRealPrebundle E).toFiberBundle;
      letI := (minusRealPrebundle E).toFiberBundle;
      letI := (plusRealPrebundle E).toVectorBundle;
      letI := (minusRealPrebundle E).toVectorBundle;
      letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
      letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
      let V := TwistedMinus E;
      let μ := S4RoundVolume.roundVolume;
      ∀ s : RoundL2Raw V,
      ∀ (a b : S4) (chart : Bool),
      let U := S4LocalTwistedCharts.minusBase E a b;
      let e := S4LocalTwistedCharts.minusChart a;
      let c := fun (ij : Fin 2 × Fin 2) (p : S4) =>
        (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ ij.1)) ⊗ₜ[ℂ]
          (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b ij.2 p);
      let model := EuclideanSpace ℂ (Fin 2 × Fin 2);
      let coord := fun (p : S4) (z : V p) =>
        (WithLp.toLp 2 (fun ij : Fin 2 × Fin 2 => inner ℂ (c ij p) z) : model);
      let O := Set.preimage (sphereMap chart) (S4LocalTwistedCharts.plusBase E a b ∩ S4LocalTwistedCharts.minusBase E a b);
      let μw := (volume : Measure E4).withDensity (fun x : E4 => ENNReal.ofReal (conformalFactor x ^ 4));
      let f := fun x : E4 => coord (sphereMap chart x) (s.1 (sphereMap chart x));
      (∀ x : E4, x ∈ O → ‖f x‖ = ‖s.1 (sphereMap chart x)‖) ∧
      ∃ h : MemLp f 2 (μw.restrict O), ‖h.toLp f‖ ^ 2 ≤ ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ := by
  intro S4' E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  let fiberProof := @weighted_chart_readout_norm (TwistedMinus E)
  let normedProof := @fiberProof (fun p => inferInstanceAs (NormedAddCommGroup (TwistedMinus E p)))
  let realProof := @normedProof (fun p => inferInstanceAs (NormedSpace ℝ (TwistedMinus E p)))
  let topologicalProof := @realProof (minusRealPrebundle E).totalSpaceTopology
  let bundleProof := @topologicalProof (minusRealPrebundle E).toFiberBundle
  let vectorBundleProof := @bundleProof (minusRealPrebundle E).toVectorBundle
  intro V μ' s a b chart U e c model coord O μw f
  let L (p : S4) : TwistedMinus E p →ₗ[ℝ] Coordinates := (columnReadout c p).restrictScalars ℝ
  let common := plusBase E a b ∩ minusBase E a b
  have hPlusOpen : IsOpen (plusBase E a b) :=
    (plusChart a).open_baseSet.inter (fundamentalChart E b).open_baseSet
  have hMinusOpen : IsOpen (minusBase E a b) :=
    (minusChart a).open_baseSet.inter (fundamentalChart E b).open_baseSet
  have hCommon : IsOpen common := hPlusOpen.inter hMinusOpen
  have hOriginalCont : ContinuousOn
      (fun q : Bundle.TotalSpace TensorModel (TwistedMinus E) => L q.proj q.snd)
      (Bundle.TotalSpace.proj ⁻¹' U) :=
    (S4TwistedUnitaryCoordinateSmooth.twistedMinus_unitary_coordinate_smooth E a b).1.continuousOn
  have hCont : ContinuousOn
      (fun q : Bundle.TotalSpace TensorModel (TwistedMinus E) => L q.proj q.snd)
      (Bundle.TotalSpace.proj ⁻¹' common) :=
    hOriginalCont.mono fun _ h => h.2
  have hIso (p : S4) (hp : p ∈ common) (z : TwistedMinus E p) : ‖L p z‖ = ‖z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    calc
      ‖L p z‖ ^ 2 = ∑ ij : Index, ‖inner ℂ (c ij p) z‖ ^ 2 :=
        EuclideanSpace.norm_sq_eq (L p z)
      _ = _ := (((S4TwistedUnitaryColumns.twistedMinus_unitary_columns E a b).2 p hp.2).2 z).2
  refine ⟨fun x hx => hIso (sphereMap chart x) hx (s.1 (sphereMap chart x)), ?_⟩
  let readoutProof := vectorBundleProof common L hCommon hCont hIso
  exact readoutProof s chart

run_cmd recordBoundary "ORIGINAL_MINUS_PARSEVAL_AND_WEIGHTED_NORM_READY"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativePairedWeightedSpectralCoordinateNorm
