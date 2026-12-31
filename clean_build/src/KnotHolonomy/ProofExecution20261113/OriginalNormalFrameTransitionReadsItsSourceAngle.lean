import KnotHolonomy.ProofExecution20261113.OriginalProperSourceLogarithmicFormsAreLocallyClosed
import KnotHolonomy.ProofExecution20261113.OriginalFiniteChartFluxReadsItsActualOrientedTransitions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold MeasureTheory
open scoped _root_.Topology ContDiff Manifold BigOperators
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open KnotHolonomy.ProofExecution20261113.OriginalFiniteChartFluxReadsItsActualOrientedTransitions

open KnotHolonomy.ProofExecution20261113.OriginalProperSourceLogarithmicFormsAreLocallyClosed (sourceAngularForm)

local notation "I" => 𝓡∂ 2
local notation "J" => 𝓡 2
local notation "G₀" => CompletionGeometryAssembly.geometryData
local notation "φ" => Completion.surfaceCore

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalFrameTransitionReadsItsSourceAngle

open private normal_potential_reads_tangent from KnotHolonomy.ProofExecution20261113.OriginalFiniteChartFluxReadsItsActualOrientedTransitions

private theorem unit_angle {K : Representative} (d : ImmersedDisk K)
    (c s : PuncturedSource d → ℝ) (p : PuncturedSource d)
    (hc : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ,ℝ) ∞ c p)
    (hs : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ,ℝ) ∞ s p)
    (hn : c p ^ 2 + s p ^ 2 = 1) :
    let g := fun q => (⟨c q, s q⟩ : ℂ)
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ g p ∧ ‖g p‖ = 1 ∧
    ∀ v, sourceAngularForm d g p v =
      c p * mvfderiv (𝓡∂ 2) s p v - s p * mvfderiv (𝓡∂ 2) c p v := by
  intro g
  have hg : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ,ℂ) ∞ g p :=
    Complex.equivRealProdCLM.symm.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp p
      (hc.prodMk_space hs)
  have n : Complex.normSq (g p) = 1 := by
    change c p * c p + s p * s p = 1
    simpa only [sq] using hn
  refine ⟨hg, ?_, ?_⟩
  · rw [Complex.norm_def, n, Real.sqrt_one]
  intro v
  have h (L : ℂ →L[ℝ] ℝ) :
      mvfderiv (𝓡∂ 2) (L ∘ g) p v = L (mvfderiv (𝓡∂ 2) g p v) := by
    have he := mvfderiv_comp_apply p ((L.contDiff : ContDiff ℝ ∞ L).contMDiff.contMDiffAt.mdifferentiableAt
      (by simp)) (hg.mdifferentiableAt (by simp)) v
    conv_rhs at he => rw [mvfderiv_eq_fderiv, L.fderiv]
    exact he
  have hre : mvfderiv (𝓡∂ 2) c p v = (mvfderiv (𝓡∂ 2) g p v).re := h Complex.reCLM
  have him : mvfderiv (𝓡∂ 2) s p v = (mvfderiv (𝓡∂ 2) g p v).im := h Complex.imCLM
  change ((g p)⁻¹ * mvfderiv (𝓡∂ 2) g p v).im = _
  rw [hre, him, Complex.mul_im, Complex.inv_re, Complex.inv_im, n, div_one, div_one]
  change c p * _ + -(s p) * _ = _
  ring



theorem the_normal_frame_transition_reads_its_source_angle :
  ∀ {K : Representative} (d : ImmersedDisk K) (a b : Completion.Surface d),
    let M := fun p : PuncturedSource d => CompletionOrientedNormalFrame.frameTransition d a b (φ d p)
    let g := fun p => (⟨M p 0 0, M p 1 0⟩ : ℂ)
    let U := goodCorePatch d a ∩ goodCorePatch d b
    IsOpen U ∧ ContMDiffOn I 𝓘(ℝ,ℂ) ∞ g U ∧
    (∀ p ∈ U, ‖g p‖ = 1) ∧
    ∀ p ∈ U, physicalChartCorePotential d b p - physicalChartCorePotential d a p =
      sourceAngularForm d g p := by
  intro K d a b M g U
  let := (G₀ d).ambientCharts
  let := (G₀ d).ambientManifold
  let := (G₀ d).surfaceCharts
  let := (G₀ d).surfaceManifold
  have hO := (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).inter
    (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d b)
  have hover (p : PuncturedSource d) (hp : p ∈ U) :
      φ d p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a ∩
        CompletionNormalQuotientLocalFactory.localBaseSet d b := by
    rw [← (CompletionOrientedNormalFrame.surfaceChart_spec d a).1,
        ← (CompletionOrientedNormalFrame.surfaceChart_spec d b).1]
    exact hp
  have h (q : Completion.Surface d) : IsOpen (goodCorePatch d q) :=
    (CompletionOrientedNormalFrame.surfaceChart d q).open_target.preimage
      (G₀ d).surfaceCore_smooth.continuous
  have spec := CompletionOrientedNormalFrame.frameTransition_spec d a b
  let f := fun (i : Fin 2) (q : Completion.Surface d) =>
    CompletionOrientedNormalFrame.frameTransition d a b q i 0
  have hs (p : PuncturedSource d) (hp : p ∈ U) (i : Fin 2) :
      ContMDiffAt J 𝓘(ℝ,ℝ) ∞ (f i) (φ d p) :=
    (spec.1 i 0).contMDiffAt (hO.mem_nhds (hover p hp))
  have hu (p : PuncturedSource d) (hp : p ∈ U) :=
    unit_angle d (f 0 ∘ φ d) (f 1 ∘ φ d) p
      ((hs p hp 0).comp p ((G₀ d).surfaceCore_smooth p))
      ((hs p hp 1).comp p ((G₀ d).surfaceCore_smooth p))
      (spec.2 _ (hover p hp)).2.2.2.2
  refine ⟨(h a).inter (h b), fun p hp => (hu p hp).1.contMDiffWithinAt,
    fun p hp => (hu p hp).2.1, ?_⟩
  intro p hp
  apply ContinuousLinearMap.ext
  intro v
  let V := mfderiv I J (φ d) p v
  have ha : p ∈ goodCorePatch d a := hp.1
  have hb : p ∈ goodCorePatch d b := hp.2
  have A := normal_potential_reads_tangent d a p ha v
  have B := normal_potential_reads_tangent d b p hb v
  have H := CompletionScalarNormalReadout.scalarConnection_overlap d a b (φ d p)
    (hover p hp) V
  change CompletionScalarNormalReadout.scalarConnection d b (φ d p) V =
    CompletionScalarNormalReadout.scalarConnection d a (φ d p) V +
      f 0 (φ d p) * mvfderiv J (f 1) (φ d p) V -
      f 1 (φ d p) * mvfderiv J (f 0) (φ d p) V at H
  have hd (i : Fin 2) : mvfderiv I (f i ∘ φ d) p v = mvfderiv J (f i) (φ d p) V :=
    mvfderiv_comp_apply p ((hs p hp i).mdifferentiableAt (by simp))
      (((G₀ d).surfaceCore_smooth p).mdifferentiableAt (by simp)) v
  change physicalChartCorePotential d b p v - physicalChartCorePotential d a p v =
    sourceAngularForm d g p v
  refine Eq.trans ?_ ((hu p hp).2.2 v).symm
  rw [A, B, hd 1, hd 0]
  change CompletionScalarNormalReadout.scalarConnection d b (φ d p) V -
    CompletionScalarNormalReadout.scalarConnection d a (φ d p) V =
    f 0 (φ d p) * mvfderiv J (f 1) (φ d p) V -
    f 1 (φ d p) * mvfderiv J (f 0) (φ d p) V
  rw [H]
  ring

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (a b : Completion.Surface d),
    let M := fun p : PuncturedSource d => CompletionOrientedNormalFrame.frameTransition d a b (φ d p)
    let g := fun p => (⟨M p 0 0, M p 1 0⟩ : ℂ)
    let U := goodCorePatch d a ∩ goodCorePatch d b
    IsOpen U ∧ ContMDiffOn I 𝓘(ℝ,ℂ) ∞ g U ∧
    (∀ p ∈ U, ‖g p‖ = 1) ∧
    ∀ p ∈ U, physicalChartCorePotential d b p - physicalChartCorePotential d a p =
      sourceAngularForm d g p := the_normal_frame_transition_reads_its_source_angle

end KnotHolonomy.ProofExecution20261113.OriginalNormalFrameTransitionReadsItsSourceAngle
