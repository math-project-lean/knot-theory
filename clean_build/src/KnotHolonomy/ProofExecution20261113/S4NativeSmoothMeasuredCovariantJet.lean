import KnotHolonomy.ProofExecution20261113.S4TwistedCovariantDerivativeRegularity
import KnotHolonomy.ProofExecution20261113.S4TwistedDiracSmooth
import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure
import KnotHolonomy.ProofExecution20261113.S4TwistedFiniteCoordinateProjector
import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
import KnotHolonomy.ProofExecution20261113.S4NativeMeasuredJetQuotient
import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4NativeSmoothMeasuredCovariantJet

universe u v

open Set
open Function
open Filter
open Bundle
open Manifold
open Module
open Topology
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
open KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
open KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle
open KnotHolonomy.ProofExecution20261113.S4TwistedClifford
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open scoped BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B246:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d358c0134c9f_B246_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B246" then
    IO.FS.withFile "B246_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"



private abbrev S4 := S4StereographicMetric.S4
private abbrev μ := S4RoundVolume.roundVolume
private abbrev T (p : S4) := TangentSpace (𝓡 4) p
private abbrev JetModel := E4 →L[ℝ] TensorModel
private abbrev X (p : S4) (i : Fin 5) : T p :=
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))

private theorem continuous_aemeasurable_borel {Z : Type v} [TopologicalSpace Z]
    {f : S4 → Z} (hf : Continuous f) :
    letI : MeasurableSpace Z := borel Z
    AEMeasurable f μ := by
  letI : MeasurableSpace Z := borel Z
  letI : BorelSpace Z := ⟨rfl⟩
  exact hf.aemeasurable

private theorem section_norm_sq_continuous {V : S4 → Type u}
    [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
    [TopologicalSpace (Bundle.TotalSpace TensorModel V)]
    {n : ℕ} (I : (p : S4) → V p →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (hI : Continuous (fun q : Bundle.TotalSpace TensorModel V => I q.proj q.snd))
    (s : (p : S4) → V p)
    (hs : Continuous (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s p))) :
    Continuous (fun p : S4 => ‖s p‖ ^ 2) := by
  have hCoordinates : Continuous (fun p : S4 => I p (s p)) := hI.comp hs
  simpa only [Function.comp_def, LinearIsometry.norm_map] using
    (continuous_pow (M := ℝ) 2).comp hCoordinates.norm

private theorem raw_of_continuous_coordinates {V : S4 → Type u}
    [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
    [∀ p, InnerProductSpace ℂ (V p)]
    [TopologicalSpace (Bundle.TotalSpace TensorModel V)] [FiberBundle TensorModel V]
    [VectorBundle ℝ TensorModel V]
    {n : ℕ} (I : (p : S4) → V p →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (hI : Continuous (fun q : Bundle.TotalSpace TensorModel V => I q.proj q.snd))
    (s : (p : S4) → V p) (D : (p : S4) → T p →L[ℝ] V p)
    (hs : Continuous (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s p)))
    (hD : Continuous (fun p : S4 =>
      Bundle.TotalSpace.mk' JetModel (E := fun q => T q →L[ℝ] V q) p (D p)))
    (hEval : ∀ i : Fin 5, Continuous
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (D p (X p i)))) :
    ∃ (sRaw : S4NativeRoundL2Quotient.RoundL2Raw V)
      (jRaw : S4NativeMeasuredJetQuotient.RoundJetRaw V TensorModel),
      (∀ p : S4, sRaw.1 p = s p) ∧ (∀ p : S4, jRaw.1 p = D p) := by
  letI : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  have hsNorm : Continuous (fun p : S4 => ‖s p‖ ^ 2) :=
    section_norm_sq_continuous I hI s hs
  have hjNorm : Continuous (fun p : S4 => ∑ i : Fin 5, ‖D p (X p i)‖ ^ 2) :=
    continuous_finsetSum Finset.univ (fun i _ =>
      section_norm_sq_continuous I hI (fun p => D p (X p i)) (hEval i))
  let sRaw : S4NativeRoundL2Quotient.RoundL2Raw V :=
    ⟨s, continuous_aemeasurable_borel hs,
      hsNorm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩
  let jRaw : S4NativeMeasuredJetQuotient.RoundJetRaw V TensorModel :=
    ⟨D, continuous_aemeasurable_borel hD,
      hjNorm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩
  exact ⟨sRaw, jRaw, fun _ => rfl, fun _ => rfl⟩

run_cmd recordBoundary "NATIVE_BOREL_AND_BOTH_RAW_END"

theorem smooth_native_sections_and_covariant_jets_are_round_L2 :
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
  (∀ (σ : (q : S4) → TwistedPlus E q),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) →
    ∃ (s : S4NativeRoundL2Quotient.RoundL2Raw (TwistedPlus E))
      (j : S4NativeMeasuredJetQuotient.RoundJetRaw (TwistedPlus E) TensorModel),
      (∀ p : S4, s.1 p = σ p) ∧
      (∀ p : S4, j.1 p = S4TwistedCovariantDerivative.tensorConnectionPlus E A σ p)) ∧
  (∀ (σ : (q : S4) → TwistedMinus E q),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) →
    ∃ (s : S4NativeRoundL2Quotient.RoundL2Raw (TwistedMinus E))
      (j : S4NativeMeasuredJetQuotient.RoundJetRaw (TwistedMinus E) TensorModel),
      (∀ p : S4, s.1 p = σ p) ∧
      (∀ p : S4, j.1 p = S4TwistedCovariantDerivative.tensorConnectionMinus E A σ p)) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  intro hA hC
  obtain ⟨n, Iplus, _, Iminus, _, _, _,
    _, _, hIplus, _, _, _, _, _,
    _, _, hIminus, _⟩ :=
    S4TwistedFiniteCoordinateProjector.exists_twisted_finite_coordinate_projectors E
  have hX (i : Fin 5) : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun p : S4 => Bundle.TotalSpace.mk' E4 p (X p i)) :=
    S4TwistedDiracSmooth.projected_constant_field_smooth (EuclideanSpace.single i (1 : ℝ))
  constructor
  · intro σ hσ
    let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A σ
    have hσOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) (∞ + 1)
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) Set.univ := by
      simpa using hσ.contMDiffOn
    have hD := contMDiffOn_univ.mp
      (S4TwistedCovariantDerivativeRegularity.tensor_connection_hom_smooth.1 E A hA hC σ hσOn)
    have hEval (i : Fin 5) : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (D p (X p i))) :=
      hD.clm_bundle_apply (hX i)
    exact raw_of_continuous_coordinates Iplus hIplus.continuous σ D hσ.continuous
      hD.continuous (fun i => (hEval i).continuous)
  · intro σ hσ
    let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A σ
    have hσOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) (∞ + 1)
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) Set.univ := by
      simpa using hσ.contMDiffOn
    have hD := contMDiffOn_univ.mp
      (S4TwistedCovariantDerivativeRegularity.tensor_connection_hom_smooth.2 E A hA hC σ hσOn)
    have hEval (i : Fin 5) : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (D p (X p i))) :=
      hD.clm_bundle_apply (hX i)
    exact raw_of_continuous_coordinates Iminus hIminus.continuous σ D hσ.continuous
      hD.continuous (fun i => (hEval i).continuous)

run_cmd recordBoundary "BOTH_ACTUAL_SMOOTH_COVARIANT_JETS_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeSmoothMeasuredCovariantJet
