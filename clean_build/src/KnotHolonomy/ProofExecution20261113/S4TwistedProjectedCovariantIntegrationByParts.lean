import KnotHolonomy.ProofExecution20261113.S4ProjectedScalarIntegrationByParts
import KnotHolonomy.ProofExecution20261113.S4TwistedCovariantDerivativeRegularity
import KnotHolonomy.ProofExecution20261113.S4TwistedDiracSmooth
import KnotHolonomy.ProofExecution20261113.S4TwistedFiniteCoordinateProjector
import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure
import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

noncomputable section

open scoped _root_.Topology _root_.KnotHolonomy.ProofExecution20261113.S4RoundVolume

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4TwistedProjectedCovariantIntegrationByParts

open Set Function Filter Bundle Manifold Module Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate


universe u

private abbrev S4 := S4StereographicMetric.S4
private abbrev E4 := S4StereographicMetric.E4
private abbrev E5 := S4StereographicMetric.E5
private abbrev Coordinates (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev roundMeasure := S4RoundVolume.roundVolume
private abbrev projected (i : Fin 5) (p : S4) :=
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))
private abbrev weight (i : Fin 5) (p : S4) : ℝ :=
  4 * inner ℝ (p : E5) (EuclideanSpace.single i (1 : ℝ))

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B244:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_73e6051c2300_B244_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B244" then
    IO.FS.withFile "B244_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem weight_smooth (i : Fin 5) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (weight i) := by
  have hInclude : ContMDiff (𝓡 4) 𝓘(ℝ, E5) ∞ ((↑) : S4 → E5) :=
    contMDiff_coe_sphere
  have hConstant : ContMDiff (𝓡 4) 𝓘(ℝ, E5) ∞
      (fun _ : S4 => EuclideanSpace.single i (1 : ℝ)) := contMDiff_const
  have hPair : ContDiff ℝ ∞ (fun y : E5 × E5 => inner ℝ y.1 y.2) :=
    contDiff_inner
  have hCoefficient : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞
      (fun p : S4 => inner ℝ (p : E5) (EuclideanSpace.single i (1 : ℝ))) :=
    hPair.contMDiff.comp (hInclude.prodMk_space hConstant)
  exact (contMDiff_const (c := (4 : ℝ))).mul hCoefficient

section Fiberwise

variable {V : S4 → Type u}
variable [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
variable [∀ p, NormedSpace ℝ (V p)] [∀ p, IsScalarTower ℝ ℂ (V p)]
variable [TopologicalSpace (Bundle.TotalSpace TensorModel V)]
variable [FiberBundle TensorModel V] [VectorBundle ℝ TensorModel V]

private abbrev SmoothSection (s : (p : S4) → V p) : Prop :=
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
    (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s p))

private theorem coordinate_inner_smooth (n : ℕ)
    (I : (p : S4) → V p →ₗᵢ[ℂ] Coordinates n)
    (hI : ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, Coordinates n) ∞
      (fun q : Bundle.TotalSpace TensorModel V => I q.proj q.snd))
    (s t : (p : S4) → V p) (hs : SmoothSection s) (ht : SmoothSection t) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p : S4 => inner ℂ (s p) (t p)) := by
  have hS : ContMDiff (𝓡 4) 𝓘(ℝ, Coordinates n) ∞ (fun p : S4 => I p (s p)) :=
    hI.comp hs
  have hT : ContMDiff (𝓡 4) 𝓘(ℝ, Coordinates n) ∞ (fun p : S4 => I p (t p)) :=
    hI.comp ht
  have hPair : ContDiff ℝ ∞
      (fun y : Coordinates n × Coordinates n => inner ℂ y.1 y.2) := contDiff_inner
  have h : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun p : S4 => inner ℂ (I p (s p)) (I p (t p))) :=
    hPair.contMDiff.comp (hS.prodMk_space hT)
  have hEq : (fun p : S4 => inner ℂ (I p (s p)) (I p (t p))) =
      (fun p : S4 => inner ℂ (s p) (t p)) :=
    funext fun p => (I p).inner_map_map (s p) (t p)
  rw [hEq] at h
  exact h

run_cmd recordBoundary "ORIGINAL_HERMITIAN_PAIRING_SMOOTH_END"

private theorem integrate_projected_pair
    (n : ℕ) (I : (p : S4) → V p →ₗᵢ[ℂ] Coordinates n)
    (hI : ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, Coordinates n) ∞
      (fun q : Bundle.TotalSpace TensorModel V => I q.proj q.snd))
    (i : Fin 5) (σ τ dσ dτ : (p : S4) → V p)
    (hσ : SmoothSection σ) (hτ : SmoothSection τ)
    (hdσ : SmoothSection dσ) (hdτ : SmoothSection dτ)
    (hMetric : ∀ p : S4,
      mvfderiv (𝓡 4) (fun q : S4 => inner ℂ (σ q) (τ q)) p (projected i p) =
        inner ℂ (dσ p) (τ p) + inner ℂ (σ p) (dτ p)) :
    let a := fun p : S4 => weight i p • τ p - dτ p;
    SmoothSection a ∧
    Integrable (fun p : S4 => inner ℂ (dσ p) (τ p)) roundMeasure ∧
    Integrable (fun p : S4 => inner ℂ (σ p) (a p)) roundMeasure ∧
    (∫ p, inner ℂ (dσ p) (τ p) ∂roundMeasure) =
      ∫ p, inner ℂ (σ p) (a p) ∂roundMeasure := by
  intro a
  letI : IsFiniteMeasure roundMeasure :=
    S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  let f (p : S4) := inner ℂ (σ p) (τ p)
  let g (p : S4) := inner ℂ (dσ p) (τ p)
  let k (p : S4) := inner ℂ (σ p) (dτ p)
  let w (p : S4) : ℂ := weight i p • f p
  have hA : SmoothSection a :=
    ((weight_smooth i).smul_section hτ).sub_section hdτ
  have hF : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f :=
    coordinate_inner_smooth n I hI σ τ hσ hτ
  have hG : Integrable g roundMeasure :=
    (coordinate_inner_smooth n I hI dσ τ hdσ hτ).continuous
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hK : Integrable k roundMeasure :=
    (coordinate_inner_smooth n I hI σ dτ hσ hdτ).continuous
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hAdjointPair : Integrable (fun p : S4 => inner ℂ (σ p) (a p)) roundMeasure :=
    (coordinate_inner_smooth n I hI σ a hσ hA).continuous
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hScalar :=
    S4ProjectedScalarIntegrationByParts.round_projected_complex_integration_by_parts i f hF
  have hW : Integrable w roundMeasure := hScalar.2.1
  have hDerivative : (fun p : S4 => mvfderiv (𝓡 4) f p (projected i p)) =
      (fun p : S4 => g p + k p) := funext hMetric
  have hSum : (∫ p, g p ∂roundMeasure) + (∫ p, k p ∂roundMeasure) =
      ∫ p, w p ∂roundMeasure := by
    have h : (∫ p, mvfderiv (𝓡 4) f p (projected i p) ∂roundMeasure) =
        ∫ p, w p ∂roundMeasure := hScalar.2.2
    rw [hDerivative, integral_add hG hK] at h
    exact h
  have hPairEq : (fun p : S4 => inner ℂ (σ p) (a p)) =
      (fun p : S4 => w p - k p) := by
    funext p
    change inner ℂ (σ p) (weight i p • τ p - dτ p) =
      weight i p • inner ℂ (σ p) (τ p) - inner ℂ (σ p) (dτ p)
    have hScale : (weight i p : ℂ) • τ p = weight i p • τ p :=
      algebraMap_smul ℂ (weight i p) (τ p)
    rw [inner_sub_right, ← hScale]
    exact congrArg (fun z : ℂ => z - inner ℂ (σ p) (dτ p))
      (inner_smul_real_right (𝕜 := ℂ) (σ p) (τ p) (weight i p))
  refine ⟨hA, hG, hAdjointPair, ?_⟩
  calc
    (∫ p, g p ∂roundMeasure) =
        (∫ p, w p ∂roundMeasure) - (∫ p, k p ∂roundMeasure) := eq_sub_of_add_eq hSum
    _ = ∫ p, w p - k p ∂roundMeasure := (integral_sub hW hK).symm
    _ = ∫ p, inner ℂ (σ p) (a p) ∂roundMeasure := by rw [← hPairEq]

end Fiberwise

run_cmd recordBoundary "SCALAR_TO_SECTIONS_INTEGRATION_END"

theorem round_twisted_projected_covariant_integration_by_parts :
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
    ∀ (i : Fin 5),
      let X := fun q : S4 =>
        S4NativeProjectedConnection.tangentProjection q (EuclideanSpace.single i (1 : ℝ));
      let c := fun q : S4 =>
        inner ℝ (q : E5) (EuclideanSpace.single i (1 : ℝ));
      let μ := S4RoundVolume.roundVolume;
      (∀ (σ τ : (q : S4) → TwistedPlus E q),
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) →
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (τ q)) →
        let nabla := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
        let a := fun q : S4 => (4 * c q) • τ q - nabla τ q (X q);
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (a q)) ∧
        Integrable (fun q : S4 => inner ℂ (nabla σ q (X q)) (τ q)) μ ∧
        Integrable (fun q : S4 => inner ℂ (σ q) (a q)) μ ∧
        (∫ q, inner ℂ (nabla σ q (X q)) (τ q) ∂μ) =
          ∫ q, inner ℂ (σ q) (a q) ∂μ) ∧
      (∀ (σ τ : (q : S4) → TwistedMinus E q),
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (σ q)) →
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (τ q)) →
        let nabla := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
        let a := fun q : S4 => (4 * c q) • τ q - nabla τ q (X q);
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (a q)) ∧
        Integrable (fun q : S4 => inner ℂ (nabla σ q (X q)) (τ q)) μ ∧
        Integrable (fun q : S4 => inner ℂ (σ q) (a q)) μ ∧
        (∫ q, inner ℂ (nabla σ q (X q)) (τ q) ∂μ) =
          ∫ q, inner ℂ (σ q) (a q) ∂μ) := by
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
  dsimp only
  intro hA hComplex hMetric i
  obtain ⟨n, Iplus, _, Iminus, _, _, _, _, _, hIplus, _, _, _, _, _, _, _, hIminus, _⟩ :=
    S4TwistedFiniteCoordinateProjector.exists_twisted_finite_coordinate_projectors E
  have hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun q : S4 => Bundle.TotalSpace.mk' E4 q (projected i q)) :=
    S4TwistedDiracSmooth.projected_constant_field_smooth (EuclideanSpace.single i (1 : ℝ))
  constructor
  · intro σ τ hσ hτ
    let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A
    have hD (s : (p : S4) → TwistedPlus E p) (hs : SmoothSection s) :
        SmoothSection (fun p => D s p (projected i p)) := by
      have hOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) (∞ + 1)
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s p)) Set.univ := by
        simpa using hs.contMDiffOn
      have hJet := contMDiffOn_univ.mp
        (S4TwistedCovariantDerivativeRegularity.tensor_connection_hom_smooth.1 E A hA hComplex s hOn)
      exact hJet.clm_bundle_apply hX
    exact integrate_projected_pair n Iplus hIplus i σ τ
      (fun p => D σ p (projected i p)) (fun p => D τ p (projected i p))
      hσ hτ (hD σ hσ) (hD τ hτ) (fun p =>
        S4TwistedCovariantDerivativeRegularity.tensor_connection_local_metric.1 E A hA hComplex hMetric
          Set.univ isOpen_univ σ τ hσ.contMDiffOn hτ.contMDiffOn p (Set.mem_univ p) (projected i p))
  · intro σ τ hσ hτ
    let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A
    have hD (s : (p : S4) → TwistedMinus E p) (hs : SmoothSection s) :
        SmoothSection (fun p => D s p (projected i p)) := by
      have hOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) (∞ + 1)
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s p)) Set.univ := by
        simpa using hs.contMDiffOn
      have hJet := contMDiffOn_univ.mp
        (S4TwistedCovariantDerivativeRegularity.tensor_connection_hom_smooth.2 E A hA hComplex s hOn)
      exact hJet.clm_bundle_apply hX
    exact integrate_projected_pair n Iminus hIminus i σ τ
      (fun p => D σ p (projected i p)) (fun p => D τ p (projected i p))
      hσ hτ (hD σ hσ) (hD τ hτ) (fun p =>
        S4TwistedCovariantDerivativeRegularity.tensor_connection_local_metric.2 E A hA hComplex hMetric
          Set.univ isOpen_univ σ τ hσ.contMDiffOn hτ.contMDiffOn p (Set.mem_univ p) (projected i p))

run_cmd recordBoundary "BOTH_ORIGINAL_PROJECTED_COVARIANT_INTEGRALS_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4TwistedProjectedCovariantIntegrationByParts
