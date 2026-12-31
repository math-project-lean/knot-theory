import KnotHolonomy.ProofExecution20261113.OriginalFilledInfinityCurvatureHasItsActualWeakTests
import KnotHolonomy.ProofExecution20261113.OriginalPuncturedFilledTestsIdentifyTheirActualEnergy
import KnotHolonomy.ProofExecution20261113.OriginalCutInfinityGaugeHasItsActualUniformH1

noncomputable section

open Filter MeasureTheory Set
open scoped _root_.Topology ContDiff ENNReal Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactInfinityPatchIdentifiesItsActualFilledEnergy

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball μ)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open OriginalFilledInfinityCurvatureHasItsActualWeakTests (pointwiseJetCurvature)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd matrixRead)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

def ExpectedWholeB2589 : Prop :=
  ∀ (K : Set E4) (χ : E4 → ℝ)
    (X₂ : Submodule ℝ (Jet 2)) (X₃ : Submodule ℝ (Jet 3)) (P₃₂ : X₃ →L[ℝ] X₂)
    (a : ℕ → Fin 4 → X₃) (sC : ℕ → ℕ) (N : ℕ) (w : Fin 4 → X₂)
    (w₄ : Fin 4 → Lp V 4 μ) (g : ℕ → E4 → SU2) (raw : Fin 4 → E4 → V)
    (Fraw Freg : E4 → Fin 4 → Fin 4 → V) (M : ℝ),
    let Wreg := Metric.ball (0 : E4) (1 / 8)
    let ν := (volume : Measure E4).restrict K
    let μreg := (volume : Measure E4).restrict Wreg
    let idx := fun n => sC (n + N)
    let body := fun n i => (P₃₂ (a (idx n) i)).val.1
    let Fstage := fun n x i j => pointwiseJetCurvature (fun k => (a (idx n) k).val) i j x
    let cut := fun n x => χ x • (g n x : Matrix2)
    let D := fun n i x => direction χ i x • (g n x : Matrix2) +
      χ x • ((g n x : Matrix2) * matrixRead (raw i x) -
        matrixRead (body n i x) * (g n x : Matrix2))
    IsCompact K → K ⊆ Wreg → (∀ x ∈ K, χ x = 1) →
    ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ball →
    (∀ n, AEMeasurable (g n) μ) →
    (∀ i, MemLp (fun x => χ x • raw i x) 2 μ) →
    (∀ n i, ‖body n i‖ ≤ M) →
    (∀ n i (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ball →
      (∫ x, φ x • D n i x ∂μ) = -(∫ x, direction φ i x • cut n x ∂μ)) →
    (∀ (z : X₃) i, (fun x : E4 => (P₃₂ z).val.2 i x) =ᵐ[μ] fun x => z.val.2 i x) →
    (∀ i, (fun x : E4 => w₄ i x) =ᵐ[μ] fun x => (w i).val.1 x) →
    (∀ i, Tendsto (fun n => eLpNorm
      (fun x => (a (sC n) i).val.1 x - (w i).val.1 x) 3 μ) atTop (𝓝 0)) →
    (∀ l k (L : Lp V 2 μ →L[ℝ] ℝ),
      Tendsto (fun n => L ((P₃₂ (a (sC n) k)).val.2 l)) atTop (𝓝 (L ((w k).val.2 l)))) →
    (∀ᵐ x ∂μreg, ∀ i j, Freg x i j = pointwiseJetCurvature (fun k => (w k).val) i j x) →
    (∀ i j, MemLp (fun x => Fraw x i j) 2 ν ∧ MemLp (fun x => Freg x i j) 2 ν) →
    (∀ n, ∀ᵐ x ∂ν, ∀ i j, Fstage n x i j = actualAd (g n x) (Fraw x i j)) →
    ∃ (s : ℕ → ℕ) (gLim : E4 → SU2),
      StrictMono s ∧ AEMeasurable gLim μ ∧
      (∀ᵐ x ∂ν, ∀ i j, Freg x i j = actualAd (gLim x) (Fraw x i j)) ∧
      ((fun x => coordinateTwoSquare (Freg x)) =ᵐ[ν] fun x => coordinateTwoSquare (Fraw x)) ∧
      Integrable (fun x => coordinateTwoSquare (Freg x)) ν ∧
      ∀ S : Set E4, (∫ x in S, coordinateTwoSquare (Freg x) ∂ν) =
        ∫ x in S, coordinateTwoSquare (Fraw x) ∂ν

end KnotHolonomy.ProofExecution20261113.OriginalCompactInfinityPatchIdentifiesItsActualFilledEnergy

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactInfinityPatchIdentifiesItsActualFilledEnergy

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball μ)
open OriginalFilledInfinityCurvatureHasItsActualWeakTests (pointwiseJetCurvature)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 2200000 in
private theorem actual_adjoint_memLp_two (ν : Measure E4) {q : E4 → SU2} {f : E4 → V}
    (hq : AEMeasurable q ν) (hf : MemLp f 2 ν) :
    MemLp (fun x => actualAd (q x) (f x)) 2 ν := by
  let act : SU2 × V → V := fun z => actualAd z.1 z.2
  have hJoint : Continuous act :=
    OriginalGaugeCarriesItsActualSelfDualForcing.the_actual_gauge_adjoint_action_is_jointly_continuous
  have hInducing : Topology.IsInducing (fun z : SU2 => (z : Matrix2)) :=
    Topology.IsInducing.subtypeVal
  let _ : TopologicalSpace.PseudoMetrizableSpace Matrix2 := by
    change TopologicalSpace.PseudoMetrizableSpace (Fin 2 → Fin 2 → ℂ)
    infer_instance
  let _ : TopologicalSpace.PseudoMetrizableSpace SU2 := hInducing.pseudoMetrizableSpace
  let _ : SecondCountableTopology Matrix2 := by
    change SecondCountableTopology (Fin 2 → Fin 2 → ℂ)
    infer_instance
  let _ : SecondCountableTopology SU2 := hInducing.secondCountableTopology
  have hGauge : AEStronglyMeasurable q ν := hq.aestronglyMeasurable
  have hPair : AEStronglyMeasurable (fun x => (q x, f x)) ν :=
    hGauge.prodMk hf.aestronglyMeasurable
  have hAdMeas : AEStronglyMeasurable (fun x => act (q x, f x)) ν :=
    hJoint.comp_aestronglyMeasurable hPair
  exact hf.congr_norm hAdMeas
    (Eventually.of_forall fun x => ((actualAd (q x)).norm_map (f x)).symm)

set_option maxHeartbeats 2200000 in
theorem the_same_compact_infinity_patch_identifies_its_actual_filled_energy :
    ExpectedWholeB2589 := by
  intro K χ X₂ X₃ P₃₂ a sC N w w₄ g raw Fraw Freg M Wreg ν μreg idx body Fstage cut D
    hK hKW hPlateau hSmooth hSupport hBall hMeas hCutRaw hBound hWeakD
    hDeriv hW₄ hStrong hWeak hReg hCurvLp hCov
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  have hWBall : Wreg ⊆ Ball :=
    Metric.ball_subset_ball (by norm_num : (1 / 8 : ℝ) ≤ 1)
  have hμK : μ.restrict K = ν := Measure.restrict_restrict_of_subset (hKW.trans hWBall)
  let _ : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr (hK.measure_lt_top (μ := (volume : Measure E4))).ne
  obtain ⟨u, G, C, _, _, _, _, hGauge⟩ :=
    OriginalCutInfinityGaugeHasItsActualUniformH1.the_same_cut_infinity_gauge_has_its_actual_uniform_h1
      χ g raw body M hSmooth hSupport hBall hMeas hCutRaw hBound
  obtain ⟨_, s, v, gLim, hs, _, hMeasLim, _, hAd⟩ := hGauge hWeakD
  have hPlateauAE : ∀ᵐ x ∂ν, χ x = 1 :=
    (ae_restrict_iff' hKmeas).mpr (Eventually.of_forall hPlateau)
  have hAdK : ∀ᵐ x ∂ν, ∀ F : V,
      Tendsto (fun n => actualAd (g (s n) x) F) atTop (𝓝 (actualAd (gLim x) F)) := by
    have hOnK : ∀ᵐ x ∂ν, χ x = 1 → ∀ F : V,
        Tendsto (fun n => actualAd (g (s n) x) F) atTop (𝓝 (actualAd (gLim x) F)) := by
      rw [← hμK]
      exact ae_restrict_of_ae (s := K) hAd
    exact (hOnK.and hPlateauAE).mono fun _ hx => hx.1 hx.2
  have hMeasK {q : E4 → SU2} (hq : AEMeasurable q μ) : AEMeasurable q ν := by
    rw [← hμK]
    exact hq.restrict
  have hStageAd (n : ℕ) (i j : Fin 4) :
      MemLp (fun x => actualAd (g n x) (Fraw x i j)) 2 ν :=
    actual_adjoint_memLp_two ν (hMeasK (hMeas n)) (hCurvLp i j).1
  have hLimAd (i j : Fin 4) : MemLp (fun x => actualAd (gLim x) (Fraw x i j)) 2 ν :=
    actual_adjoint_memLp_two ν (hMeasK hMeasLim) (hCurvLp i j).1
  have hCovRow (n : ℕ) (i j : Fin 4) :
      (fun x => Fstage n x i j) =ᵐ[ν] fun x => actualAd (g n x) (Fraw x i j) :=
    (hCov n).mono fun _ hx => hx i j
  have hStage (n : ℕ) (i j : Fin 4) : MemLp (fun x => Fstage n x i j) 2 ν :=
    (memLp_congr_ae (hCovRow n i j)).mpr (hStageAd n i j)
  let stage (n : ℕ) (i j : Fin 4) : Lp V 2 ν := (hStage n i j).toLp (fun x => Fstage n x i j)
  have hMove (n : ℕ) (i j : Fin 4) :
      stage n i j = (hStageAd n i j).toLp (fun x => actualAd (g n x) (Fraw x i j)) :=
    (hStage n i j).toLp_congr (hStageAd n i j) (hCovRow n i j)
  have hNear (i j : Fin 4) :
      Tendsto (fun n => ‖stage n i j -
        (hStageAd n i j).toLp (fun x => actualAd (g n x) (Fraw x i j))‖) atTop (𝓝 0) := by
    have hZero : (fun n => ‖stage n i j -
        (hStageAd n i j).toLp (fun x => actualAd (g n x) (Fraw x i j))‖) = fun _ => (0 : ℝ) :=
      funext fun n => by
        rw [← hMove n i j, sub_self]
        exact Lp.norm_zero
    rw [hZero]
    exact tendsto_const_nhds
  have hTests (i j : Fin 4) (S : Set E4) (L : V →L[ℝ] ℝ) (hS : MeasurableSet S) :
      Tendsto (fun n => ∫ x in S, L (stage n i j x) ∂ν)
        atTop (𝓝 (∫ x in S, L (Freg x i j) ∂ν)) := by
    have hKS : MeasurableSet (K ∩ S) := hKmeas.inter hS
    have hKSW : K ∩ S ⊆ Wreg := inter_subset_left.trans hKW
    have hTestsOriginal :=
      OriginalFilledInfinityCurvatureHasItsActualWeakTests.the_same_filled_infinity_curvature_has_its_actual_weak_tests
        X₂ X₃ P₃₂ a sC w w₄ (fun i j x => Freg x i j) hDeriv hW₄ hStrong hWeak hReg
        (K ∩ S) hKS hKSW i j (fun _ => (1 : ℝ)) L (memLp_top_const 1)
    have hTestsOne : Tendsto (fun m => ∫ x in K ∩ S,
        L (pointwiseJetCurvature (fun k => (a (sC m) k).val) i j x) ∂(volume : Measure E4))
        atTop (𝓝 (∫ x in K ∩ S, L (Freg x i j) ∂(volume : Measure E4))) := by
      simpa only [one_mul] using hTestsOriginal
    have hShift : Tendsto (fun n : ℕ => n + N) atTop atTop :=
      tendsto_add_atTop_nat N
    have hTail : Tendsto (fun n => ∫ x in K ∩ S, L (Fstage n x i j) ∂(volume : Measure E4))
        atTop (𝓝 (∫ x in K ∩ S, L (Freg x i j) ∂(volume : Measure E4))) :=
      hTestsOne.comp hShift
    have hνS : ν.restrict S = (volume : Measure E4).restrict (K ∩ S) := by
      change ((volume : Measure E4).restrict K).restrict S = _
      rw [Measure.restrict_restrict hS, inter_comm S K]
    rw [← hνS] at hTail
    have hEq (n : ℕ) :
        (∫ x in S, L (Fstage n x i j) ∂ν) = ∫ x in S, L (stage n i j x) ∂ν :=
      integral_congr_ae ((ae_restrict_of_ae (s := S) (hStage n i j).coeFn_toLp).mono
        fun _ hx => congrArg L hx.symm)
    exact Tendsto.congr hEq hTail
  have hEnergy :=
    OriginalPuncturedFilledTestsIdentifyTheirActualEnergy.the_same_punctured_filled_tests_identify_their_actual_energy
      ν Fraw Freg stage g gLim s hs (fun i j => (hCurvLp i j).1) (fun i j => (hCurvLp i j).2)
      hStageAd hLimAd hAdK hNear hTests
  exact ⟨s, gLim, hs, hMeasLim, hEnergy.2⟩

end KnotHolonomy.ProofExecution20261113.OriginalCompactInfinityPatchIdentifiesItsActualFilledEnergy

