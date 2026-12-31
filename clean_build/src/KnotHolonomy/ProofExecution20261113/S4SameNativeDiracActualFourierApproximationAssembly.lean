import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction
import KnotHolonomy.ProofExecution20261113.S4TwistedDirac
import KnotHolonomy.ProofExecution20261113.S4ActualCenteredPartitionReconstructionMasks
import KnotHolonomy.ProofExecution20261113.S4ActualCenteredFramePartitionQuotientReconstruction
import KnotHolonomy.ProofExecution20261113.ActualFourierChartsDenseGraphApproximationFamily
import KnotHolonomy.ProofExecution20261113.S4ActualCenteredNativeCoreToTorusReadout
import KnotHolonomy.ProofExecution20261113.S4ActualTorusToNativeChiralFrameReconstruction

noncomputable section

set_option linter.ambiguousOpen false
set_option linter.style.haveILetI false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedTactic false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4SameNativeDiracActualFourierApproximationAssembly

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
open scoped Topology
open scoped Bundle
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume
open scoped _root_.Topology

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B522:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_6f9fe747d654_B522_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B522" then
    IO.FS.withFile "B522_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private theorem tsupport_square_subset (ψ : S4 → ℝ) :
    tsupport (fun p => ψ p ^ 2) ⊆ tsupport ψ := by
  apply closure_mono
  intro p hp hzero
  exact hp (by simp [hzero])

theorem original_same_native_dirac_has_actual_finite_atlas_fourier_approximations :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
  (∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
      A (fun q => f q • t q) q v = f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q) →
  (∀ (s t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
      mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
        inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
  let VP := TwistedPlus E;
  let VM := TwistedMinus E;
  let SP := Quotient (roundL2SectionSetoid VP);
  let SM := Quotient (roundL2SectionSetoid VM);
  let DP := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
  let DM := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
  let μ := S4RoundVolume.roundVolume;
  let qsP := Quotient.mk (roundL2SectionSetoid VP);
  let qsM := Quotient.mk (roundL2SectionSetoid VM);
  let X := fun (p : S4) (i : Fin 5) =>
    S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
  let EnergyP := fun (s : RoundL2Raw VP) =>
    (∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) + (∫ p : S4, ∑ k : Fin 5, ‖DP s.1 p (X p k)‖ ^ 2 ∂μ);
  let EnergyM := fun (t : RoundL2Raw VM) =>
    (∫ p : S4, ‖t.1 p‖ ^ 2 ∂μ) + (∫ p : S4, ∑ k : Fin 5, ‖DM t.1 p (X p k)‖ ^ 2 ∂μ);
  ∀ (gP : NormedAddCommGroup SP) (gM : NormedAddCommGroup SM),
    letI : NormedAddCommGroup SP := gP;
    letI : NormedAddCommGroup SM := gM;
    letI : TopologicalSpace SP := gP.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace SM := gM.toMetricSpace.toUniformSpace.toTopologicalSpace;
    ∀ [NormedSpace ℂ SP] [NormedSpace ℂ SM],
    (∃ s : RoundL2Raw VP, qsP s = (0 : SP) ∧ ∀ᵐ p ∂μ, s.1 p = 0) →
    (∃ s : RoundL2Raw VM, qsM s = (0 : SM) ∧ ∀ᵐ p ∂μ, s.1 p = 0) →
    (∀ s t : RoundL2Raw VP, ∃ r : RoundL2Raw VP,
      qsP r = qsP s + qsP t ∧ ∀ᵐ p ∂μ, r.1 p = s.1 p + t.1 p) →
    (∀ s t : RoundL2Raw VM, ∃ r : RoundL2Raw VM,
      qsM r = qsM s + qsM t ∧ ∀ᵐ p ∂μ, r.1 p = s.1 p + t.1 p) →
    (∀ (a : ℂ) (s : RoundL2Raw VP), ∃ r : RoundL2Raw VP,
      qsP r = a • qsP s ∧ ∀ᵐ p ∂μ, r.1 p = a • s.1 p) →
    (∀ (a : ℂ) (s : RoundL2Raw VM), ∃ r : RoundL2Raw VM,
      qsM r = a • qsM s ∧ ∀ᵐ p ∂μ, r.1 p = a • s.1 p) →
    (∀ s : RoundL2Raw VP, ‖qsP s‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) →
    (∀ s : RoundL2Raw VM, ‖qsM s‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) →
    let H := WithLp 2 (SP × SM);
    ∀ (D : H →ₗ.[ℂ] H) (S : Submodule ℂ D.graph), Dense (S : Set D.graph) →
    ∀ (M : ℝ), 0 < M →
    (∀ z : S, ∃ (s : RoundL2Raw VP) (t : RoundL2Raw VM),
      WithLp.ofLp ((z : D.graph) : H × H).1 = (qsP s,qsM t) ∧
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) ∧
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (t.1 p)) ∧
      EnergyP s + EnergyM t ≤ M * ‖z‖ ^ 2) →
    let G := D.graph;
    let j : G →L[ℂ] H := (ContinuousLinearMap.fst ℂ H H).comp G.subtypeL;
    ∃ (n : ℕ) (C₀ : ℝ) (A : ℕ → G →L[ℂ] H), 0 ≤ C₀ ∧
      (∀ R : ℕ, FiniteDimensional ℂ (A R).range) ∧
      (∀ R : ℕ, 1 ≤ R → Module.finrank ℂ (A R).range ≤ (8 * n) * (2 * R + 1) ^ 4) ∧
      ∀ R : ℕ, 1 ≤ R → ∀ z : G, ‖j z - A R z‖ ≤ (C₀ / (R : ℝ)) * ‖z‖ := by
  classical
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hLeib hHermitian VP VM SP SM DP DM μ qsP qsM X EnergyP EnergyM gP gM
  letI : NormedAddCommGroup SP := gP
  letI : NormedAddCommGroup SM := gM
  letI : TopologicalSpace SP := gP.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace SM := gM.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro _ _ hZeroP hZeroM hAddP hAddM hSmulP hSmulM hNormP hNormM H D S hS M hM hCore G j
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  let X₄ := UnitAddTorus (Fin 4)
  let ν : Measure X₄ := volume
  let W := Lp ℂ 2 ν
  let μE : Measure E4 := volume
  let c : ℝ := ((2 * Real.pi) ^ 4)⁻¹
  let xMap : X₄ → E4 := fun t => WithLp.toLp 2 ((2 * Real.pi) •
    ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1 / 2 : ℝ)) t).1))
  let Cbox : Set E4 := {x | ∀ l, WithLp.ofLp x l ∈ Set.Ioc (-Real.pi) Real.pi}
  let B := Fin 2 × Fin 2
  let Dr := fun (f : E4 → ℂ) (l : Fin 4) (y : E4) => fderiv ℝ f y (basis l)
  choose s t hst using hCore
  let first : S →ₗ[ℂ] H := j.toLinearMap.comp S.subtype
  let LP : S →ₗ[ℂ] SP := (WithLp.fstₗ 2 ℂ SP SM).comp first
  let LM : S →ₗ[ℂ] SM := (WithLp.sndₗ 2 ℂ SP SM).comp first
  have hEnergyNonnegativeP (z : S) : 0 ≤ EnergyP (s z) :=
    add_nonneg (integral_nonneg (fun _ => sq_nonneg _))
      (integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have hEnergyNonnegativeM (z : S) : 0 ≤ EnergyM (t z) :=
    add_nonneg (integral_nonneg (fun _ => sq_nonneg _))
      (integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have hChosenP (z : S) :
      qsP (s z) = LP z ∧
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p ((s z).1 p)) ∧
      EnergyP (s z) ≤ M * ‖z‖ ^ 2 :=
    ⟨(congrArg Prod.fst (hst z).1).symm, (hst z).2.1,
      (le_add_of_nonneg_right (hEnergyNonnegativeM z)).trans (hst z).2.2.2⟩
  have hChosenM (z : S) :
      qsM (t z) = LM z ∧
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p ((t z).1 p)) ∧
      EnergyM (t z) ≤ M * ‖z‖ ^ 2 :=
    ⟨(congrArg Prod.snd (hst z).1).symm, (hst z).2.2.1,
      (le_add_of_nonneg_left (hEnergyNonnegativeP z)).trans (hst z).2.2.2⟩
  run_tac do
    liftM (recordBoundary "SAME_ORIGINAL_GRAPH_AND_SMOOTH_REPRESENTATIVES")
  obtain ⟨n, a, side, x₀, r, ψ, hLocal, _, hSquares, _, hBox, _, χ, hMask, _⟩ :=
    S4ActualCenteredPartitionReconstructionMasks.original_native_centered_partition_actual_reconstruction_masks E
  let K (i : Fin n) : Set E4 := Metric.closedBall 0 (r i)
  let chart (i : Fin n) (y : E4) : S4 := sphereMap (side i) (y + x₀ i)
  let η (i : Fin n) (p : S4) : ℝ := (ψ i p) ^ 2
  have hKCompact (i : Fin n) : IsCompact (K i) := isCompact_closedBall _ _
  have hKBox (i : Fin n) : K i ⊆ Cbox := hBox i
  have hShift (i : Fin n) (y : E4) (hy : y ∈ K i) :
      y + x₀ i ∈ Metric.closedBall (x₀ i) (r i) := by
    apply Metric.mem_closedBall.mpr
    simpa only [dist_eq_norm, add_sub_cancel_right, sub_zero] using
      (Metric.mem_closedBall.mp hy)
  have hOpenImage (i : Fin n) : sphereMap (side i) '' Metric.ball (x₀ i) (r i) ⊆ chart i '' K i := by
    rintro p ⟨x, hx, rfl⟩
    refine ⟨x - x₀ i, ?_, ?_⟩
    · apply Metric.mem_closedBall.mpr
      simpa only [dist_eq_norm, sub_zero] using (Metric.mem_ball.mp hx).le
    · simp only [chart, sub_add_cancel]
  have hOutside (i : Fin n) (p : S4) (hp : p ∉ chart i '' K i) : ψ i p = 0 := by
    by_contra hne
    exact hp (hOpenImage i ((hLocal i).2.2.2.2.1 (subset_closure
      (show p ∈ Function.support (ψ i) from hne))))
  have hPlateau (i : Fin n) (p : S4) (hp : ψ i p ≠ 0) : χ i p = 1 :=
    (hMask i).2.2.2.2 p (subset_closure (show p ∈ Function.support (ψ i) from hp))
  have hMaskBase (i : Fin n) : tsupport (χ i) ⊆
      S4LocalTwistedCharts.plusBase E (a i) (a i) ∩ S4LocalTwistedCharts.minusBase E (a i) (a i) := by
    intro p hp
    obtain ⟨y, hy, rfl⟩ := (hMask i).2.2.2.1 hp
    exact (hLocal i).2.1 hy
  have hEtaSmooth (i : Fin n) : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (η i) :=
    (hLocal i).2.2.2.1.pow 2
  have hEtaSupport (i : Fin n) :
      tsupport (η i) ⊆ sphereMap (side i) '' Metric.closedBall (x₀ i) (r i) :=
    (tsupport_square_subset (ψ i)).trans
      ((hLocal i).2.2.2.2.1.trans (Set.image_mono Metric.ball_subset_closedBall))
  run_tac do
    liftM (recordBoundary "SAME_ACTUAL_CENTERED_PARTITION_AND_MASKS")
  let columnP (i : Fin n) (k : B) (p : S4) : VP p :=
    ((S4LocalTwistedCharts.plusChart (a i)).symmL ℂ p
      (EuclideanSpace.basisFun (Fin 2) ℂ k.1)) ⊗ₜ[ℂ]
      (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E (a i) k.2 p)
  let fieldP (i : Fin n) (k : B) (z : S) (y : E4) : ℂ :=
    inner ℂ (columnP i k (chart i y)) (η i (chart i y) • (s z).1 (chart i y))
  have hBaseP (i : Fin n) (y : E4) (hy : y ∈ K i) :
      chart i y ∈ S4LocalTwistedCharts.plusBase E (a i) (a i) :=
    ((hLocal i).2.1 (hShift i y hy)).1
  have hReadP (i : Fin n) :=
    S4ActualCenteredNativeCoreToTorusReadout.plus_actual_native_centered_cutoff_graph_to_torus_readout
      E A hA hLeib hHermitian (a i) (a i) (side i) hAddP hSmulP
      (x₀ i) (r i) (hLocal i).1 (fun y hy => ((hLocal i).2.1 hy).1) (hKBox i)
      (η i) (hEtaSmooth i) (hEtaSupport i) S LP s M hM hChosenP
  choose MP flatP RP hMP hFlatSmoothP hFlatCompactP hFlatPlateauP _hReadBoundP hFieldsP
    using hReadP
  run_tac do
    liftM (recordBoundary "PLUS_READOUT_AND_ACTUAL_WEAK_DERIVATIVES")
  have hExtensionP (i : Fin n) :=
    S4ActualTorusToNativeChiralFrameReconstruction.plus_actual_torus_native_masked_frame_bounded_extension
      E (a i) (a i) gP hAddP hSmulP hNormP (χ i) (hMask i).1
      (fun p hp => (hMaskBase i hp).1) (hMask i).2.1
      (side i) (x₀ i) (K i) (hKCompact i) (hKBox i)
  choose EP _hExtBoundP _hExtLiteralP hExtAEP using hExtensionP
  have hReconP (z : S) : (∑ i : Fin n, ∑ k : B, EP i k (RP i k z)) = qsP (s z) := by
    have hRawP (i : Fin n) (k : B) :=
      hExtAEP i k (RP i k z) (fieldP i k z) (hFieldsP i k z).1
    choose recP hRecP hRecAEP using hRawP
    have h := S4ActualCenteredFramePartitionQuotientReconstruction.plus_actual_native_centered_chart_frame_reconstruction_identity
      E hZeroP hAddP n a side x₀ K ψ χ hBaseP hOutside hPlateau hSquares (s z) recP hRecAEP
    simpa only [hRecP] using h
  run_tac do
    liftM (recordBoundary "PLUS_QUOTIENT_RECONSTRUCTED")
  let columnM (i : Fin n) (k : B) (p : S4) : VM p :=
    ((S4LocalTwistedCharts.minusChart (a i)).symmL ℂ p
      (EuclideanSpace.basisFun (Fin 2) ℂ k.1)) ⊗ₜ[ℂ]
      (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E (a i) k.2 p)
  let fieldM (i : Fin n) (k : B) (z : S) (y : E4) : ℂ :=
    inner ℂ (columnM i k (chart i y)) (η i (chart i y) • (t z).1 (chart i y))
  have hBaseM (i : Fin n) (y : E4) (hy : y ∈ K i) :
      chart i y ∈ S4LocalTwistedCharts.minusBase E (a i) (a i) :=
    ((hLocal i).2.1 (hShift i y hy)).2
  have hReadM (i : Fin n) :=
    S4ActualCenteredNativeCoreToTorusReadout.minus_actual_native_centered_cutoff_graph_to_torus_readout
      E A hA hLeib hHermitian (a i) (a i) (side i) hAddM hSmulM
      (x₀ i) (r i) (hLocal i).1 (fun y hy => ((hLocal i).2.1 hy).2) (hKBox i)
      (η i) (hEtaSmooth i) (hEtaSupport i) S LM t M hM hChosenM
  choose MM flatM RM hMM hFlatSmoothM hFlatCompactM hFlatPlateauM _hReadBoundM hFieldsM
    using hReadM
  run_tac do
    liftM (recordBoundary "MINUS_READOUT_AND_ACTUAL_WEAK_DERIVATIVES")
  have hExtensionM (i : Fin n) :=
    S4ActualTorusToNativeChiralFrameReconstruction.minus_actual_torus_native_masked_frame_bounded_extension
      E (a i) (a i) gM hAddM hSmulM hNormM (χ i) (hMask i).1
      (fun p hp => (hMaskBase i hp).2) (hMask i).2.1
      (side i) (x₀ i) (K i) (hKCompact i) (hKBox i)
  choose EM _hExtBoundM _hExtLiteralM hExtAEM using hExtensionM
  have hReconM (z : S) : (∑ i : Fin n, ∑ k : B, EM i k (RM i k z)) = qsM (t z) := by
    have hRawM (i : Fin n) (k : B) :=
      hExtAEM i k (RM i k z) (fieldM i k z) (hFieldsM i k z).1
    choose recM hRecM hRecAEM using hRawM
    have h := S4ActualCenteredFramePartitionQuotientReconstruction.minus_actual_native_centered_chart_frame_reconstruction_identity
      E hZeroM hAddM n a side x₀ K ψ χ hBaseM hOutside hPlateau hSquares (t z) recM hRecAEM
    simpa only [hRecM] using h
  run_tac do
    liftM (recordBoundary "MINUS_QUOTIENT_RECONSTRUCTED")
  let cv := WithLp.prodContinuousLinearEquiv 2 ℂ SP SM
  let inclP : SP →L[ℂ] H := cv.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ SP SM)
  let inclM : SM →L[ℂ] H := cv.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℂ SP SM)
  have hFirst (z : S) : j (z : G) = inclP (qsP (s z)) + inclM (qsM (t z)) := by
    apply WithLp.ofLp_injective 2
    change WithLp.ofLp ((z : D.graph) : H × H).1 = (qsP (s z), 0) + (0, qsM (t z))
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using (hst z).1
  let J := Sum (Fin n × B) (Fin n × B)
  let read : J → S →L[ℂ] W := Sum.elim (fun k => RP k.1 k.2) (fun k => RM k.1 k.2)
  let extend : J → W →L[ℂ] H :=
    Sum.elim (fun k => inclP.comp (EP k.1 k.2)) (fun k => inclM.comp (EM k.1 k.2))
  let cells : J → Set E4 := Sum.elim (fun k => K k.1) (fun k => K k.1)
  let masks : J → E4 → ℝ := Sum.elim (fun k => flatP k.1) (fun k => flatM k.1)
  let field : J → S → E4 → ℂ := Sum.elim (fun k => fieldP k.1 k.2) (fun k => fieldM k.1 k.2)
  let bound : J → ℝ := Sum.elim (fun k => MP k.1) (fun k => MM k.1)
  have hCard : Fintype.card J = 8 * n := by
    simp only [J, B, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  let index : J ≃ Fin (8 * n) := (Fintype.equivFin J).trans (finCongr hCard)
  have hRecon (z : S) : j (z : G) =
      ∑ k : Fin (8 * n), extend (index.symm k) (read (index.symm k) z) := by
    calc
      _ = inclP (qsP (s z)) + inclM (qsM (t z)) := hFirst z
      _ = inclP (∑ i : Fin n, ∑ k : B, EP i k (RP i k z)) +
          inclM (∑ i : Fin n, ∑ k : B, EM i k (RM i k z)) := by
        rw [hReconP z, hReconM z]
      _ = ∑ k : J, extend k (read k z) := by
        simp only [J, Fintype.sum_sum_type, Fintype.sum_prod_type, extend, read,
          Sum.elim_inl, Sum.elim_inr, ContinuousLinearMap.comp_apply, map_sum]
        rfl
      _ = _ := (index.symm.sum_comp (fun k : J => extend k (read k z))).symm
  have hMasks (k : J) : IsCompact (cells k) ∧ cells k ⊆ Cbox ∧
      ContDiff ℝ ∞ (masks k) ∧ HasCompactSupport (masks k) ∧
      ∀ y ∈ cells k, masks k y = 1 ∧ ∀ l : Fin 4, fderiv ℝ (masks k) y (basis l) = 0 := by
    cases k with
    | inl k => exact ⟨hKCompact k.1, hKBox k.1, hFlatSmoothP k.1, hFlatCompactP k.1, hFlatPlateauP k.1⟩
    | inr k => exact ⟨hKCompact k.1, hKBox k.1, hFlatSmoothM k.1, hFlatCompactM k.1, hFlatPlateauM k.1⟩
  have hBound (k : J) : 0 ≤ bound k := by
    cases k with
    | inl k => exact (hMP k.1).le
    | inr k => exact (hMM k.1).le
  have hFields (k : J) (z : S) :
      MemLp (field k z) 2 μE ∧ Function.support (field k z) ⊆ cells k ∧
      (∀ l, MemLp (Dr (field k z) l) 2 μE ∧ Function.support (Dr (field k z) l) ⊆ cells k) ∧
      (∀ (l : Fin 4) (φ : E4 → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        Integrable (fun x : E4 => inner ℂ (φ x) (Dr (field k z) l x)) μE ∧
        Integrable (fun x : E4 => inner ℂ (Dr φ l x) (field k z x)) μE ∧
        (∫ x : E4, inner ℂ (φ x) (Dr (field k z) l x) ∂μE) =
          -(∫ x : E4, inner ℂ (Dr φ l x) (field k z x) ∂μE)) ∧
      ((fun t : X₄ => read k z t) =ᵐ[ν] (field k z) ∘ xMap) ∧
      (∑ l : Fin 4, ∫ x : E4, ‖Dr (field k z) l x‖ ^ 2 ∂μE) ≤ bound k * ‖z‖ ^ 2 := by
    cases k with
    | inl k =>
      obtain ⟨hAE, hMem, hSupport, hG, hWeak, hGrad⟩ := hFieldsP k.1 k.2 z
      exact ⟨hMem, hSupport, hG, hWeak, hAE, hGrad⟩
    | inr k =>
      obtain ⟨hAE, hMem, hSupport, hG, hWeak, hGrad⟩ := hFieldsM k.1 k.2 z
      exact ⟨hMem, hSupport, hG, hWeak, hAE, hGrad⟩
  run_tac do
    liftM (recordBoundary "EXACT_EIGHT_N_GRAPH_COORDINATES")
  let C₀ : ℝ := ∑ k : Fin (8 * n), ‖extend (index.symm k)‖ * Real.sqrt (c * bound (index.symm k))
  obtain ⟨hC₀, family, hFinite, hRank, hErr⟩ :=
    ActualFourierChartsDenseGraphApproximationFamily.original_same_physical_chart_readout_family_gives_quartic_rank_approximations
      G H S hS (8 * n) j (fun k => read (index.symm k)) (fun k => extend (index.symm k)) hRecon
      (fun k => cells (index.symm k)) (fun k => masks (index.symm k)) (fun k => hMasks (index.symm k))
      (fun k => field (index.symm k)) (fun k => Dr ∘ field (index.symm k))
      (fun k => bound (index.symm k)) (fun k => hBound (index.symm k)) (fun k z => hFields (index.symm k) z)
  exact ⟨n, C₀, family, hC₀, hFinite, hRank, hErr⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameNativeDiracActualFourierApproximationAssembly
