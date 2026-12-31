import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure
import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryColumns
import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryCoordinateSmooth
import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
import KnotHolonomy.ProofExecution20261113.S4NativeMeasuredJetQuotient
import KnotHolonomy.ProofExecution20261113.S4ExtendingCoordinateVectorTests
import KnotHolonomy.ProofExecution20261113.S4RoundDivergenceOfProjectedCoefficients
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open scoped _root_.Topology
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4NativeLocalSobolevCoordinatesL2

universe u

open Set
open Bundle
open Manifold
open Module
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
open KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
open Function
open MeasureTheory
open Filter
open KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
open KnotHolonomy.ProofExecution20261113.S4NativeMeasuredJetQuotient
open scoped BigOperators
open scoped Manifold
open scoped ContDiff
open scoped TensorProduct
open scoped InnerProductSpace
open scoped MeasureTheory
open scoped ENNReal
open scoped Bundle

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B259:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_ce309ca9516c_B259_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B259" then
    IO.FS.withFile "B259_RESIDENT_BOUNDARIES.log" .append fun out => do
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
private abbrev X (p : S4) (i : Fin 5) : TangentSpace (𝓡 4) p :=
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))

private theorem chart_preserves_round_measure (chart : Bool) :
    MeasurePreserving (sphereMap chart) ν μ where
  measurable := (sphereMap_smooth chart ∞).continuous.measurable
  map_eq := (S4OutwardRoundVolumeMeasure.roundVolume_stereographic_integral chart).1.symm

private theorem compact_restrict_weighted_bound (K : Set E4) (hK : IsCompact K) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ (volume : Measure E4).restrict K ≤ C • ν := by
  rcases K.eq_empty_or_nonempty with hEmpty | hNonempty
  · refine ⟨1, ENNReal.one_ne_top, ?_⟩
    rw [hEmpty, Measure.restrict_empty]
    exact bot_le
  let ρ (x : E4) := conformalFactor x ^ 4
  have hρ : Continuous ρ := by
    have hDen : Continuous (fun x : E4 => 1 + ‖x‖ ^ 2) := by fun_prop
    have hBound (x : E4) : (1 + ‖x‖ ^ 2 : ℝ) ≠ 0 :=
      ne_of_gt (S4StereographicMetric.denominator_positive x)
    exact (continuous_const.div hDen hBound).pow 4
  obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMinOn hNonempty hρ.continuousOn
  let d := ENNReal.ofReal (ρ x₀)
  let μK := (volume : Measure E4).restrict K
  have hd₀ : d ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos (conformalFactor_positive x₀) 4)).ne'
  have hdTop : d ≠ ⊤ := ENNReal.ofReal_ne_top
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  have hDensity : ∀ᵐ x ∂μK, d ≤ ENNReal.ofReal (ρ x) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hKmeas] with x hx
    exact ENNReal.ofReal_le_ofReal (hx₀ hx)
  have hDom : d • μK ≤ ν := by
    calc
      d • μK = μK.withDensity (fun _ => d) := (withDensity_const d).symm
      _ ≤ μK.withDensity (fun x => ENNReal.ofReal (ρ x)) := withDensity_mono hDensity
      _ = ν.restrict K := (restrict_withDensity hKmeas (fun x => ENNReal.ofReal (ρ x))).symm
      _ ≤ ν := Measure.restrict_le_self
  have hScaled : d⁻¹ • (d • μK) ≤ d⁻¹ • ν := by
    intro S
    simpa only [Measure.smul_apply, smul_eq_mul] using
      mul_le_mul_of_nonneg_left (hDom S) bot_le
  exact ⟨d⁻¹, ENNReal.inv_ne_top.2 hd₀,
    by simpa only [smul_smul, ENNReal.inv_mul_cancel hd₀ hdTop, one_smul] using hScaled⟩

private theorem smooth_scalar_memLp_top (f : S4 → ℝ)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) :
    MemLp f ∞ μ := by
  obtain ⟨M, hM⟩ := (isCompact_range hf.continuous.norm).bddAbove
  exact memLp_top_of_bound hf.continuous.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun p => hM (Set.mem_range_self p))

run_cmd recordBoundary "TRUE_CHART_MEASURE_AND_COMPACT_DENSITY_END"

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

private theorem raw_readout_memLp (U : Set S4) (L : (p : S4) → V p →ₗ[ℝ] Coordinates)
    (hU : IsOpen U)
    (hContinuous : ContinuousOn (fun q : Bundle.TotalSpace TensorModel V => L q.proj q.snd)
      (Bundle.TotalSpace.proj ⁻¹' U))
    (hIso : ∀ p ∈ U, ∀ z : V p, ‖L p z‖ = ‖z‖)
    (s : RoundL2Raw V) :
    MemLp (fun p : S4 => extendedReadout U L (Bundle.TotalSpace.mk' TensorModel p (s.1 p))) 2 μ := by
  classical
  letI : MeasurableSpace (Bundle.TotalSpace TensorModel V) := borel _
  letI : BorelSpace (Bundle.TotalSpace TensorModel V) := ⟨rfl⟩
  let g := fun p : S4 => extendedReadout U L (Bundle.TotalSpace.mk' TensorModel p (s.1 p))
  have hOpen : IsOpen ((Bundle.TotalSpace.proj : Bundle.TotalSpace TensorModel V → S4) ⁻¹' U) :=
    hU.preimage (FiberBundle.continuous_proj TensorModel V)
  have hm : Measurable (extendedReadout U L) :=
    hContinuous.measurable_piecewise continuousOn_const hOpen.measurableSet
  have hLift : AEMeasurable (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) μ := s.2.1
  have hg : AEStronglyMeasurable g μ := (hm.comp_aemeasurable hLift).aestronglyMeasurable
  have hSq : AEStronglyMeasurable (fun p => ‖g p‖ ^ 2) μ :=
    (continuous_pow (M := ℝ) 2).comp_aestronglyMeasurable hg.norm
  apply (memLp_two_iff_integrable_sq_norm hg).2
  refine s.2.2.mono_nonneg hSq (Filter.Eventually.of_forall fun p => sq_nonneg _) ?_
  refine Filter.Eventually.of_forall fun p => ?_
  by_cases hp : p ∈ U
  · change ‖extendedReadout U L (Bundle.TotalSpace.mk' TensorModel p (s.1 p))‖ ^ 2 ≤ ‖s.1 p‖ ^ 2
    rw [extendedReadout_on_base U L p (s.1 p) hp, hIso p hp]
  · have hZero : g p = 0 := by
      unfold g extendedReadout
      apply Set.piecewise_eq_of_notMem
      exact hp
    change ‖g p‖ ^ 2 ≤ ‖s.1 p‖ ^ 2
    rw [hZero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact sq_nonneg _

run_cmd recordBoundary "LITERAL_BOREL_ZERO_EXTENDED_RAW_MEMLP_END"

private theorem chart_compact_memLp (U : Set S4) (L : (p : S4) → V p →ₗ[ℝ] Coordinates)
    (hU : IsOpen U)
    (hContinuous : ContinuousOn (fun q : Bundle.TotalSpace TensorModel V => L q.proj q.snd)
      (Bundle.TotalSpace.proj ⁻¹' U))
    (hIso : ∀ p ∈ U, ∀ z : V p, ‖L p z‖ = ‖z‖)
    (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel)
    (hr : ∀ a : Fin 5, ∃ r : RoundL2Raw V, ∀ᵐ p ∂μ, r.1 p = j.1 p (X p a))
    (chart : Bool) (K : Set E4) (hK : IsCompact K) (hKU : K ⊆ sphereMap chart ⁻¹' U) :
    let μK := (volume : Measure E4).restrict K;
    MemLp (fun x : E4 => L (sphereMap chart x) (s.1 (sphereMap chart x))) 2 μK ∧
      ∀ i : Fin 4, MemLp (fun x : E4 => L (sphereMap chart x)
        (j.1 (sphereMap chart x) (nativeTangent chart x (basis i)))) 2 μK := by
  classical
  let μK := (volume : Measure E4).restrict K
  obtain ⟨C, hC, hDom⟩ := compact_restrict_weighted_bound K hK
  have hMap := chart_preserves_round_measure chart
  have hKM : ∀ᵐ x ∂μK, x ∈ K := ae_restrict_mem hK.isClosed.measurableSet
  have hPull (g : S4 → Coordinates) (hg : MemLp g 2 μ) :
      MemLp (fun x : E4 => g (sphereMap chart x)) 2 μK :=
    (hg.comp_measurePreserving hMap).of_measure_le_smul hC hDom
  have hPullAe {q : S4 → Prop} (hq : ∀ᵐ p ∂μ, q p) :
      ∀ᵐ x ∂μK, q (sphereMap chart x) :=
    (hMap.quasiMeasurePreserving.ae hq).filter_mono
      ((MeasureTheory.ae_mono hDom).trans (Measure.ae_smul_measure_le C))
  let ext (s₀ : RoundL2Raw V) (p : S4) :=
    extendedReadout U L (Bundle.TotalSpace.mk' TensorModel p (s₀.1 p))
  constructor
  · have hg := hPull (ext s) (raw_readout_memLp U L hU hContinuous hIso s)
    refine MemLp.ae_eq ?_ hg
    filter_upwards [hKM] with x hx
    exact extendedReadout_on_base U L _ _ (hKU hx)
  · intro i
    have hOpen : IsOpen (sphereMap chart ⁻¹' U) :=
      hU.preimage (sphereMap_smooth chart ∞).continuous
    obtain ⟨Y, O, hY, _, hKO, _, _, hYValue⟩ :=
      S4ExtendingCoordinateVectorTests.exists_global_coordinate_direction_near_compact
        chart K (sphereMap chart ⁻¹' U) hK hOpen hKU i
    let f (a : Fin 5) (p : S4) := roundInner p (X p a) (Y p)
    have hLaws := S4RoundDivergenceOfProjectedCoefficients.round_divergence_projected_coefficient_laws Y hY
    have hRec (p : S4) : (∑ a : Fin 5, f a p • X p a) = Y p := (hLaws.2.1 p).1
    choose r hrValue using hr
    let g (p : S4) := ∑ a : Fin 5, f a p • ext (r a) p
    have hg : MemLp g 2 μ := by
      refine memLp_finsetSum Finset.univ (fun a _ => ?_)
      exact (smooth_scalar_memLp_top (f a) (hLaws.1 a)).smul
        (raw_readout_memLp U L hU hContinuous hIso (r a))
    have hAll : ∀ᵐ x ∂μK, ∀ a : Fin 5,
        (r a).1 (sphereMap chart x) = j.1 (sphereMap chart x) (X (sphereMap chart x) a) :=
      ae_all_iff.2 fun a => hPullAe (hrValue a)
    refine MemLp.ae_eq ?_ (hPull g hg)
    filter_upwards [hKM, hAll] with x hx hxAll
    let p := sphereMap chart x
    have hp : p ∈ U := hKU hx
    calc
      g p = ∑ a : Fin 5, f a p • L p (j.1 p (X p a)) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [show ext (r a) p = L p ((r a).1 p) from extendedReadout_on_base U L _ _ hp, hxAll a]
      _ = L p (j.1 p (∑ a : Fin 5, f a p • X p a)) := by
        simp only [map_sum, map_smul]
      _ = L p (j.1 p (nativeTangent chart x (basis i))) := by
        rw [hRec, (hYValue x (hKO hx)).1]

end RawCoordinates

run_cmd recordBoundary "TRUE_GLOBAL_JET_RECONSTRUCTION_AND_CHART_MEMLP_END"

set_option maxHeartbeats 250000 in
set_option synthInstance.maxHeartbeats 30000 in
theorem nativePlus_chart_section_and_jet_memLp_on_compact :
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
      let X := fun (p : S4) (i : Fin 5) =>
        S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
      ∀ (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
        (∀ i : Fin 5, ∃ r : RoundL2Raw V, ∀ᵐ p ∂μ, r.1 p = j.1 p (X p i)) →
      ∀ (a b : S4) (chart : Bool),
      let U := S4LocalTwistedCharts.plusBase E a b;
      let e := S4LocalTwistedCharts.plusChart a;
      let c := fun (ij : Fin 2 × Fin 2) (p : S4) =>
        (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ ij.1)) ⊗ₜ[ℂ]
          (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b ij.2 p);
      let model := EuclideanSpace ℂ (Fin 2 × Fin 2);
      let coord := fun (p : S4) (z : V p) =>
        (WithLp.toLp 2 (fun ij : Fin 2 × Fin 2 => inner ℂ (c ij p) z) : model);
      ∀ (K : Set E4), IsCompact K → K ⊆ sphereMap chart ⁻¹' U →
        let μK := (volume : Measure E4).restrict K;
        MemLp (fun x : E4 => coord (sphereMap chart x) (s.1 (sphereMap chart x))) 2 μK ∧
        ∀ i : Fin 4,
          MemLp (fun x : E4 => coord (sphereMap chart x)
            (j.1 (sphereMap chart x) (nativeTangent chart x (basis i)))) 2 μK := by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  let fiberProof := @chart_compact_memLp (TwistedPlus E)
  let normedProof := @fiberProof (fun p => inferInstanceAs (NormedAddCommGroup (TwistedPlus E p)))
  let realProof := @normedProof (fun p => inferInstanceAs (NormedSpace ℝ (TwistedPlus E p)))
  let topologicalProof := @realProof (plusRealPrebundle E).totalSpaceTopology
  let bundleProof := @topologicalProof (plusRealPrebundle E).toFiberBundle
  let vectorBundleProof := @bundleProof (plusRealPrebundle E).toVectorBundle
  intro V μ' X' s j hr a b chart U e c model coord K hK hKU μK
  let L (p : S4) : TwistedPlus E p →ₗ[ℝ] Coordinates := (columnReadout c p).restrictScalars ℝ
  have hU : IsOpen U :=
    (S4LocalTwistedCharts.plusChart a).open_baseSet.inter
      (S4LocalTwistedCharts.fundamentalChart E b).open_baseSet
  have hCont : ContinuousOn
      (fun q : Bundle.TotalSpace TensorModel (TwistedPlus E) => L q.proj q.snd)
      (Bundle.TotalSpace.proj ⁻¹' U) :=
    (S4TwistedUnitaryCoordinateSmooth.twistedPlus_unitary_coordinate_smooth E a b).1.continuousOn
  have hIso (p : S4) (hp : p ∈ U) (z : TwistedPlus E p) : ‖L p z‖ = ‖z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    calc
      ‖L p z‖ ^ 2 = ∑ ij : Index, ‖inner ℂ (c ij p) z‖ ^ 2 :=
        EuclideanSpace.norm_sq_eq (L p z)
      _ = _ := (((S4TwistedUnitaryColumns.twistedPlus_unitary_columns E a b).2 p hp).2 z).2
  let readoutProof := vectorBundleProof U L hU hCont hIso
  let sectionProof := readoutProof s
  let jetProof := sectionProof j
  let representativeProof := jetProof hr
  have hRaw := representativeProof chart K hK hKU
  exact hRaw

run_cmd recordBoundary "EXACT_NATIVE_CHIRAL_1_END"

set_option maxHeartbeats 250000 in
set_option synthInstance.maxHeartbeats 30000 in
theorem nativeMinus_chart_section_and_jet_memLp_on_compact :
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
      let X := fun (p : S4) (i : Fin 5) =>
        S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
      ∀ (s : RoundL2Raw V) (j : RoundJetRaw V TensorModel),
        (∀ i : Fin 5, ∃ r : RoundL2Raw V, ∀ᵐ p ∂μ, r.1 p = j.1 p (X p i)) →
      ∀ (a b : S4) (chart : Bool),
      let U := S4LocalTwistedCharts.minusBase E a b;
      let e := S4LocalTwistedCharts.minusChart a;
      let c := fun (ij : Fin 2 × Fin 2) (p : S4) =>
        (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ ij.1)) ⊗ₜ[ℂ]
          (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b ij.2 p);
      let model := EuclideanSpace ℂ (Fin 2 × Fin 2);
      let coord := fun (p : S4) (z : V p) =>
        (WithLp.toLp 2 (fun ij : Fin 2 × Fin 2 => inner ℂ (c ij p) z) : model);
      ∀ (K : Set E4), IsCompact K → K ⊆ sphereMap chart ⁻¹' U →
        let μK := (volume : Measure E4).restrict K;
        MemLp (fun x : E4 => coord (sphereMap chart x) (s.1 (sphereMap chart x))) 2 μK ∧
        ∀ i : Fin 4,
          MemLp (fun x : E4 => coord (sphereMap chart x)
            (j.1 (sphereMap chart x) (nativeTangent chart x (basis i)))) 2 μK := by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  let fiberProof := @chart_compact_memLp (TwistedMinus E)
  let normedProof := @fiberProof (fun p => inferInstanceAs (NormedAddCommGroup (TwistedMinus E p)))
  let realProof := @normedProof (fun p => inferInstanceAs (NormedSpace ℝ (TwistedMinus E p)))
  let topologicalProof := @realProof (minusRealPrebundle E).totalSpaceTopology
  let bundleProof := @topologicalProof (minusRealPrebundle E).toFiberBundle
  let vectorBundleProof := @bundleProof (minusRealPrebundle E).toVectorBundle
  intro V μ' X' s j hr a b chart U e c model coord K hK hKU μK
  let L (p : S4) : TwistedMinus E p →ₗ[ℝ] Coordinates := (columnReadout c p).restrictScalars ℝ
  have hU : IsOpen U :=
    (S4LocalTwistedCharts.minusChart a).open_baseSet.inter
      (S4LocalTwistedCharts.fundamentalChart E b).open_baseSet
  have hCont : ContinuousOn
      (fun q : Bundle.TotalSpace TensorModel (TwistedMinus E) => L q.proj q.snd)
      (Bundle.TotalSpace.proj ⁻¹' U) :=
    (S4TwistedUnitaryCoordinateSmooth.twistedMinus_unitary_coordinate_smooth E a b).1.continuousOn
  have hIso (p : S4) (hp : p ∈ U) (z : TwistedMinus E p) : ‖L p z‖ = ‖z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    calc
      ‖L p z‖ ^ 2 = ∑ ij : Index, ‖inner ℂ (c ij p) z‖ ^ 2 :=
        EuclideanSpace.norm_sq_eq (L p z)
      _ = _ := (((S4TwistedUnitaryColumns.twistedMinus_unitary_columns E a b).2 p hp).2 z).2
  let readoutProof := vectorBundleProof U L hU hCont hIso
  let sectionProof := readoutProof s
  let jetProof := sectionProof j
  let representativeProof := jetProof hr
  have hRaw := representativeProof chart K hK hKU
  exact hRaw

run_cmd recordBoundary "EXACT_NATIVE_CHIRAL_2_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeLocalSobolevCoordinatesL2
