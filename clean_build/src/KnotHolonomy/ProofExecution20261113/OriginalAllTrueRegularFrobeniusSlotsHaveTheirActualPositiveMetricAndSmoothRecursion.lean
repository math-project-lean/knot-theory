import KnotHolonomy.ProofExecution20261113.ChartMetricCoefficients
import KnotHolonomy.ProofExecution20261113.EndTensorChartWeakGreen
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakGaugesHaveTheirActualRegularNormalizedCores
import KnotHolonomy.ProofExecution20261113.OriginalASDActualNormalizedPatchHasItsLocalSmoothEndJetRead
import KnotHolonomy.ProofExecution20261113.OriginalASDEndCoverHasItsActualNativeFrobeniusConnection
import KnotHolonomy.ProofExecution20261113.EndHigherCovariantJets
import KnotHolonomy.ProofExecution20261113.EndPositiveJetLimitRecovery
import KnotHolonomy.ProofExecution20261113.EndTensorBorelInverse
import KnotHolonomy.ProofExecution20261113.EndTensorBorelReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
set_option maxHeartbeats 890000000
set_option maxRecDepth 85000
set_option synthInstance.maxHeartbeats 3500000
set_option synthInstance.maxSize 6800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open EndPositiveJetLimitRecovery EndTensorBorelReadout EndTensorBorelInverse
open EndHigherCovariantJets

set_option maxHeartbeats 1450000000
set_option maxRecDepth 160000
open ChartMetricCoefficients OriginalASDActualNormalizedPatchHasItsLocalSmoothEndJetRead
open OriginalASDNativeWeakGaugesHaveTheirActualRegularNormalizedCores
set_option maxHeartbeats 1700000000
set_option maxRecDepth 167000

namespace KnotHolonomy.ProofExecution20261113.OriginalAllTrueRegularFrobeniusSlotsHaveTheirActualPositiveMetricAndSmoothRecursion

universe u

theorem one_centered_end_chart_realizes_the_gram_frame_and_all_actual_native_covariant_words_of_any_smooth_section :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let E := S.bundle
    let H := S.endGeometry
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let P := ASDGeometry.Complement G
    let X := Model 4
    let F := ASDWeightedGauge.EndModel
    let V := ASDWeightedGauge.EndFiber E
    let T := fun p : ℕ => CovariantSobolev.Tensor (n := 4) (V := V) p
    let g₀ := S.metricData.metric
    let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    let Word := fun p : ℕ => Fin p → Fin 4
    let rank := fun j : ℕ => CovariantSobolev.tensorRank 0 j
    let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm
    S.GeometryConditions → 0 < ν →
    ∀ (p : P),
      let χ := extChartAt (𝓡 4) p
      let e := trivializationAt F V p
      let ctr := fun y : X => χ p + y
      let q := fun y => χ.symm (ctr y)
      let U := ctr ⁻¹' CovariantWeakSobolev.chartDomain (n := 4) F (V := V) p
      let get := fun (a : T 0) (y : X) =>
        e.continuousLinearMapAt ℝ (q y) (a (q y) Fin.elim0)
      let read := fun (k : ℕ) (a : T k) (w : Word k) (y : X) =>
        e.continuousLinearMapAt ℝ (q y) (a (q y) (fun j =>
          KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p (ctr y) (w j)))
      IsOpen U ∧
      ∃ (g : X → X →L[ℝ] X →L[ℝ] ℝ)
        (C : Fin 4 → X → F →L[ℝ] F) (Γ : X → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∀ i j, ContinuousOn (fun y => g y (d i) (d j)) U) ∧
        (∀ y ∈ U, ∀ v, v ≠ 0 → 0 < g y v v) ∧
        (∀ y ∈ U, ∃ (L : X →L[ℝ] TangentSpace (𝓡 4) (q y))
          (A : E.Fiber (q y) ≃ₗᵢ[ℂ] SU2Model),
          (∀ v, g y v v = g₀.tensor (q y) (L v) (L v)) ∧
          ∀ (k : ℕ) (t : T k) (w : Word k),
            let x := t (q y) (fun i => L (d (w i)))
            read k t w y = ofOp (A.toContinuousLinearEquiv.toContinuousLinearMap.comp
              ((ASDAdjoint.FrobeniusEnd.toEnd _ x).comp
                A.symm.toContinuousLinearEquiv.toContinuousLinearMap))) ∧
        (∀ i, ContDiffOn ℝ ∞ (C i) U) ∧
        (∀ i j l, ContDiffOn ℝ ∞ (fun y => Γ y i j l) U) ∧
        ∀ D : ∀ k : ℕ, (X → F) → Word k → X → F,
          (∀ f w, D 0 f w = f) →
          (∀ k f i (w : Word k) y, D (k+1) f (Fin.cons i w) y =
            fderiv ℝ (D k f w) y (d i) + C i y (D k f w y) -
              ∑ l : Fin k, ∑ j : Fin 4, Γ y i (w l) j • D k f (Function.update w l j) y) →
          ∀ (a : T 0) (ha : CovariantSobolev.SmoothTensor F a), ContDiffOn ℝ ∞ (get a) U →
            ∀ (k : ℕ) (h : rank k = k) (w : Word (rank k)) (y : X), y ∈ U →
              let B := smoothEndJetTensor E H g₀ S.reference.val.val S.nativeEnd a ha k
              read (rank k) B w y = D k (get a) (fun j => w (Fin.cast h.symm j)) y := by
  classical
  intro K disk ν omega S G E H
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro P X F V T g₀ d Word rank ofOp hS hν p χ e ctr q U get read
  have hc : ContDiff ℝ ∞ ctr := contDiff_const.add contDiff_id
  have hU : IsOpen U :=
    (EndTensorChartWeakGreen.chartDomain_isOpen E H p).preimage hc.continuous
  have ht : MapsTo ctr U χ.target := fun _ hy => hy.1
  let L₀ (y : X) (hy : y ∈ U) : X ≃L[ℝ] TangentSpace (𝓡 4) (q y) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (ctr y)).symm.trans
      (inverseChartEquiv p (ctr y) (ht hy))
  let L (y : X) : X →L[ℝ] TangentSpace (𝓡 4) (q y) :=
    if hy : y ∈ U then (L₀ y hy).toContinuousLinearMap else 0
  have hL (y : X) (hy : y ∈ U) : L y = (L₀ y hy).toContinuousLinearMap :=
    dite_eq_left hy
  have hd (y : X) (hy : y ∈ U) (i : Fin 4) :
      L y (d i) = KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame
        p (ctr y) i := by
    rw [hL y hy]
    rw [← actualChartBasis_apply p (ctr y) (ht hy) i]
    change L₀ y hy (d i) = L₀ y hy (EuclideanSpace.basisFun (Fin 4) ℝ i)
    exact congrArg (L₀ y hy) (EuclideanSpace.basisFun_apply (Fin 4) ℝ i).symm
  let g (y : X) : X →L[ℝ] X →L[ℝ] ℝ :=
    let pre : (TangentSpace (𝓡 4) (q y) →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] ℝ) :=
      ContinuousLinearMap.precomp ℝ (L y)
    pre.comp ((g₀.tensor (q y)).comp (L y))
  obtain ⟨_, C, hC, hformula, _⟩ :=
    (the_same_original_maximal_weak_gauge_has_normalized_cores_on_its_actual_regular_charts
      S hS p).2
  let Γ := fun (y : X) (i j l : Fin 4) =>
    CovariantSobolev.christoffel g₀ p (ctr y) l i j
  refine ⟨hU, g, C, Γ, ?_, ?_, ?_, hC, ?_, ?_⟩
  · intro i j
    apply ((chartMetric_smooth g₀ p i j).continuousOn.comp hc.continuous.continuousOn ht).congr
    intro y hy
    change g₀.tensor (q y) (L y (d i)) (L y (d j)) =
      CovariantSobolev.chartMetric g₀ p (ctr y) i j
    rw [hd y hy i, hd y hy j]
    rfl
  · intro y hy v hv
    change 0 < g₀.tensor (q y) (L y v) (L y v)
    apply g₀.positive
    rw [hL y hy]
    exact fun hz => hv ((L₀ y hy).injective (hz.trans (map_zero (L₀ y hy)).symm))
  · intro y hy
    have hb : q y ∈ e.baseSet := hy.2
    refine ⟨L y, H.unitaryFrame p (q y) hb, fun _ => rfl, ?_⟩
    intro k t w x
    have hw : (fun j => KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame
        p (ctr y) (w j)) = (fun j => L y (d (w j))) :=
      funext fun j => (hd y hy (w j)).symm
    unfold read
    rw [hw]
    change e.continuousLinearMapAt ℝ (q y) x = _
    rw [← congrFun (e.coe_continuousLinearEquivAt_eq (R := ℝ) hb) x]
    apply (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).injective
    unfold ofOp
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact H.frame_conjugation p (q y) hb x
  · intro i j l
    exact (EndTensorChartWeakGreen.christoffel_contDiffOn_chartDomain E H g₀ p l i j).comp
      hc.contDiffOn (show MapsTo ctr U
        (CovariantWeakSobolev.chartDomain (n := 4) F (V := V) p) from fun _ hy => hy)
  · intro D hzero hstep a ha hs k h w y hy B
    let empty : Word 0 := fun i => Fin.elim0 i
    have he (z : X) (_hz : z ∈ U) : get a z = read 0 a empty z := by
      apply congrArg (e.continuousLinearMapAt ℝ (q z))
      apply congrArg (fun v => a (q z) v)
      exact funext fun i => Fin.elim0 i
    let w' : Word k := fun j => w (Fin.cast h.symm j)
    have hagree :=
      (the_same_normalized_patch_reads_the_actual_smooth_end_jets_on_its_test_region
        S hν).1 p C hformula a ha (get a) hs he (get a) U hU (Set.Subset.refl U)
          (fun _ _ => rfl) D (fun f => hzero f empty) hstep k w' y hy
    change D k (get a) w' y = read (rank k) B (fun j => w' (Fin.cast h j)) y at hagree
    have hw : (fun j => w' (Fin.cast h j)) = w := by
      funext j
      exact congrArg w (Fin.ext rfl)
    rw [hw] at hagree
    exact hagree.symm

end KnotHolonomy.ProofExecution20261113.OriginalAllTrueRegularFrobeniusSlotsHaveTheirActualPositiveMetricAndSmoothRecursion
