import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure
import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
import KnotHolonomy.ProofExecution20261113.S4TwistedChartCompactTests
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option linter.ambiguousOpen false
set_option linter.style.haveILetI false

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

open Set
open Function
open Filter
open Bundle
open Manifold
open Module
open _root_.Topology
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
open KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
open scoped BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

namespace KnotHolonomy.ProofExecution20261113.S4NativeTwistedSmoothRepresentativeGluing

universe u

private abbrev S4 := S4StereographicMetric.S4

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B431:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_3e102605e0b6_B431_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B431" then
    IO.FS.withFile "B431_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"



private abbrev roundMeasure : Measure S4 := S4RoundVolume.roundVolume

section Fiberwise

variable {V : S4 → Type u} [∀ p, TopologicalSpace (V p)]
  [TopologicalSpace (Bundle.TotalSpace TensorModel V)] [fiber : FiberBundle TensorModel V]
  [fiberNonempty : ∀ p, Nonempty (V p)]

private abbrev totalSection (σ : (p : S4) → V p) (p : S4) : Bundle.TotalSpace TensorModel V :=
  Bundle.TotalSpace.mk' TensorModel (E := V) p (σ p)

private abbrev SmoothSection (σ : (p : S4) → V p) : Prop :=
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞ (totalSection σ)

include fiber fiberNonempty in
private theorem sections_equal_of_ae {O : Set S4} (hO : IsOpen O)
    {s t : (p : S4) → V p}
    (hs : Continuous (totalSection s)) (ht : Continuous (totalSection t))
    (hAE : ∀ᵐ q ∂roundMeasure.restrict O, s q = t q)
    (p : S4) (hp : p ∈ O) :
    s p = t p := by
  letI : Measure.IsOpenPosMeasure roundMeasure :=
    S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.2
  let e := FiberBundle.trivializationAt TensorModel V p
  let W := O ∩ e.baseSet
  let coords (σ : (q : S4) → V q) (q : S4) : TensorModel := (e (totalSection σ q)).2
  have hpW : p ∈ W := ⟨hp, FiberBundle.mem_baseSet_trivializationAt TensorModel V p⟩
  have hW : IsOpen W := hO.inter e.open_baseSet
  have hCoordContinuous (σ : (q : S4) → V q) (hσ : Continuous (totalSection σ)) :
      ContinuousOn (coords σ) W := by
    have hInto : MapsTo (totalSection σ) W e.source := by
      intro q hq
      exact e.mem_source.mpr hq.2
    exact (e.continuousOn.comp hσ.continuousOn hInto).snd
  have hCoordAE : coords s =ᵐ[roundMeasure.restrict W] coords t := by
    have hSmall : ∀ᵐ q ∂roundMeasure.restrict W, s q = t q :=
      ae_restrict_of_ae_restrict_of_subset (show W ⊆ O from inter_subset_left) hAE
    filter_upwards [hSmall] with q hq
    change (e (Bundle.TotalSpace.mk' TensorModel (E := V) q (s q))).2 =
      (e (Bundle.TotalSpace.mk' TensorModel (E := V) q (t q))).2
    rw [hq]
  have hCoordPoint : coords s p = coords t p :=
    Measure.eqOn_open_of_ae_eq (μ := roundMeasure) hCoordAE hW
      (hCoordContinuous s hs) (hCoordContinuous t ht) hpW
  calc
    s p = e.symm p (coords s p) := (e.symm_apply_apply_mk hpW.2 (s p)).symm
    _ = e.symm p (coords t p) := congrArg (e.symm p) hCoordPoint
    _ = t p := e.symm_apply_apply_mk hpW.2 (t p)

run_cmd recordBoundary "ACTUAL_TRIVIALIZATION_OVERLAP_AGREEMENT_READY"

include fiberNonempty in
private theorem glue_sections (s : (p : S4) → V p)
    (hLocal : ∀ p : S4, ∃ (O : Set S4) (σ : (q : S4) → V q),
      IsOpen O ∧ p ∈ O ∧ SmoothSection σ ∧ (∀ᵐ q ∂roundMeasure.restrict O, σ q = s q)) :
    ∃ τ : (q : S4) → V q, SmoothSection τ ∧ (∀ᵐ q ∂roundMeasure, τ q = s q) ∧
      ∀ η : (q : S4) → V q, SmoothSection η → (∀ᵐ q ∂roundMeasure, η q = s q) → η = τ := by
  classical
  choose O σ hOpen hMem hSmooth hAE using hLocal
  let τ (q : S4) : V q := σ q q
  have hAgree (p q : S4) (hq : q ∈ O p) : τ q = σ p q := by
    have hOnLeft : ∀ᵐ x ∂roundMeasure.restrict (O q ∩ O p), σ q x = s x :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hAE q)
    have hOnRight : ∀ᵐ x ∂roundMeasure.restrict (O q ∩ O p), σ p x = s x :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hAE p)
    have hOverlap : ∀ᵐ x ∂roundMeasure.restrict (O q ∩ O p), σ q x = σ p x := by
      filter_upwards [hOnLeft, hOnRight] with x hL hR
      exact hL.trans hR.symm
    exact sections_equal_of_ae ((hOpen q).inter (hOpen p)) (hSmooth q).continuous
      (hSmooth p).continuous hOverlap q ⟨hMem q, hq⟩
  have hτ : SmoothSection τ := by
    unfold SmoothSection
    intro p
    have hNear : totalSection τ =ᶠ[𝓝 p] totalSection (σ p) := by
      filter_upwards [(hOpen p).mem_nhds (hMem p)] with q hq
      change Bundle.TotalSpace.mk' TensorModel (E := V) q (τ q) =
        Bundle.TotalSpace.mk' TensorModel (E := V) q (σ p q)
      rw [hAgree p q hq]
    exact (hSmooth p).contMDiffAt.congr_of_eventuallyEq hNear
  have hCover : (univ : Set S4) ⊆ ⋃ p, O p := by
    intro p _
    exact mem_iUnion.mpr ⟨p, hMem p⟩
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover O hOpen hCover
  have hAll : ∀ᵐ q ∂roundMeasure, ∀ p ∈ J, q ∈ O p → σ p q = s q :=
    (Filter.eventually_all_finset J).2 fun p _ =>
      (ae_restrict_iff' (hOpen p).measurableSet).1 (hAE p)
  have hτAE : ∀ᵐ q ∂roundMeasure, τ q = s q := by
    filter_upwards [hAll] with q hq
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hJ (mem_univ q))
    obtain ⟨hpJ, hpO⟩ := mem_iUnion.mp hp
    exact (hAgree p q hpO).trans (hq p hpJ hpO)
  refine ⟨τ, hτ, hτAE, ?_⟩
  intro η hη hηAE
  have hPair : ∀ᵐ q ∂roundMeasure, η q = τ q := by
    filter_upwards [hηAE, hτAE] with q hηq hτq
    exact hηq.trans hτq.symm
  funext p
  exact sections_equal_of_ae isOpen_univ hη.continuous hτ.continuous
    (ae_restrict_of_ae hPair) p (mem_univ p)

end Fiberwise

run_cmd recordBoundary "FINITE_COVER_GLOBAL_GLUE_AND_UNIQUENESS_READY"

theorem twistedPlus_original_local_representatives_glue :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
      letI := (plusRealPrebundle E).totalSpaceTopology;
      letI := (minusRealPrebundle E).totalSpaceTopology;
      letI := (plusRealPrebundle E).toFiberBundle;
      letI := (minusRealPrebundle E).toFiberBundle;
      letI := (plusRealPrebundle E).toVectorBundle;
      letI := (minusRealPrebundle E).toVectorBundle;
      letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
      letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
      let ν := S4RoundVolume.roundVolume;
      ∀ s : RoundL2Raw (TwistedPlus E),
        (∀ p : S4, ∃ (O : Set S4) (τ : (q : S4) → TwistedPlus E q),
          IsOpen O ∧ p ∈ O ∧ ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := TwistedPlus E) p (τ p)) ∧ (∀ᵐ q ∂(ν.restrict O), τ q = s.1 q)) →
        ∃ τ : (q : S4) → TwistedPlus E q,
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := TwistedPlus E) p (τ p)) ∧ (∀ᵐ q ∂ν, τ q = s.1 q) ∧
          (∀ σ : (q : S4) → TwistedPlus E q,
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
              (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := TwistedPlus E) p (σ p)) →
            (∀ᵐ q ∂ν, σ q = s.1 q) → σ = τ) := by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  dsimp only
  intro s hLocal
  exact glue_sections (V := TwistedPlus E) s.1 hLocal

theorem twistedMinus_original_local_representatives_glue :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
      letI := (plusRealPrebundle E).totalSpaceTopology;
      letI := (minusRealPrebundle E).totalSpaceTopology;
      letI := (plusRealPrebundle E).toFiberBundle;
      letI := (minusRealPrebundle E).toFiberBundle;
      letI := (plusRealPrebundle E).toVectorBundle;
      letI := (minusRealPrebundle E).toVectorBundle;
      letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
      letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
      let ν := S4RoundVolume.roundVolume;
      ∀ s : RoundL2Raw (TwistedMinus E),
        (∀ p : S4, ∃ (O : Set S4) (τ : (q : S4) → TwistedMinus E q),
          IsOpen O ∧ p ∈ O ∧ ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := TwistedMinus E) p (τ p)) ∧ (∀ᵐ q ∂(ν.restrict O), τ q = s.1 q)) →
        ∃ τ : (q : S4) → TwistedMinus E q,
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := TwistedMinus E) p (τ p)) ∧ (∀ᵐ q ∂ν, τ q = s.1 q) ∧
          (∀ σ : (q : S4) → TwistedMinus E q,
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
              (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := TwistedMinus E) p (σ p)) →
            (∀ᵐ q ∂ν, σ q = s.1 q) → σ = τ) := by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  dsimp only
  intro s hLocal
  exact glue_sections (V := TwistedMinus E) s.1 hLocal

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeTwistedSmoothRepresentativeGluing
