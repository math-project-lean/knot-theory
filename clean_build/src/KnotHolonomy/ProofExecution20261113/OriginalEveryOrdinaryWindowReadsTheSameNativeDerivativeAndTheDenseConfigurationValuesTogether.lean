import KnotHolonomy.ProofExecution20261113.OriginalTheSameContinuousReadingsActOnActualVelocitiesAndRecoverEverySmoothCorePointwise
import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryNativeConnectionHasItsActualCoordinateCoefficient
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V E4)
set_option maxRecDepth 48000
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalOrdinaryNativeConnectionHasItsActualCoordinateCoefficient
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalTheSameContinuousReadingsActOnActualVelocitiesAndRecoverEverySmoothCorePointwise
set_option maxHeartbeats 53000000
set_option synthInstance.maxHeartbeats 1600000

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryWindowReadsTheSameNativeDerivativeAndTheDenseConfigurationValuesTogether

universe u

/-- The coefficient basis determines both the argument and the value of
the adjoint action. The order of the two indices is output then input. -/
private theorem recover_action
    (L : V →L[ℝ] V) (q : V)
    (h : ∀ k l : Fin ASDDomains.coefficientDimension,
      ASDDomains.coefficientBasis.repr
        (L (ASDDomains.coefficientBasis l)) k =
      ASDDomains.coefficientBasis.repr
        (bracket q (ASDDomains.coefficientBasis l)) k) :
    L = bracket q := by
  let b := ASDDomains.coefficientBasis
  apply ContinuousLinearMap.coe_injective
  apply b.ext
  intro l
  apply b.repr.injective
  apply Finsupp.ext
  intro k
  exact h k l

/-- First recover each of the four operators. Linearity in the tangent
argument and in the first slot of the bracket then gives the actual
operator, still before evaluation on any particular section. -/
private theorem recover_direction
    (L : E4 →L[ℝ] V →L[ℝ] V) (q : Fin 4 → V)
    (h : ∀ j (k l : Fin ASDDomains.coefficientDimension),
      ASDDomains.coefficientBasis.repr
        (L (S4StereographicMetric.basis j) (ASDDomains.coefficientBasis l)) k =
      ASDDomains.coefficientBasis.repr
        (bracket (q j) (ASDDomains.coefficientBasis l)) k)
    (v : E4) :
    L v = bracket (∑ j : Fin 4, v j • q j) := by
  have hrow (j : Fin 4) :
      L (S4StereographicMetric.basis j) = bracket (q j) :=
    recover_action _ _ (h j)
  have hsum :
      ∑ j : Fin 4, v j • S4StereographicMetric.basis j = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
      S4StereographicMetric.basis] using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  calc
    L v = L (∑ j : Fin 4, v j • S4StereographicMetric.basis j) :=
      congrArg L hsum.symm
    _ = ∑ j : Fin 4, L (v j • S4StereographicMetric.basis j) :=
      map_sum L _ _
    _ = ∑ j : Fin 4, v j • bracket (q j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, hrow]
    _ = ∑ j : Fin 4, bracket (v j • q j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact (map_smul bracket (v j) (q j)).symm
    _ = bracket (∑ j : Fin 4, v j • q j) :=
      (map_sum bracket _ _).symm

/-- Both linear maps in a chart frame are applied at the fixed point z.
In particular the sum lives in the tangent space over the inverse chart. -/
private theorem inverse_chart_velocity
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    (a : M) (z v : E4) :
    (∑ j : Fin 4, v j • chartFrame a z j) =
      mfderiv 𝓘(ℝ, E4) (𝓡 4) (extChartAt (𝓡 4) a).symm z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let I := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm
  let L := mfderiv 𝓘(ℝ, E4) (𝓡 4) (extChartAt (𝓡 4) a).symm z
  have hsum : (∑ j : Fin 4, v j • e j) = v := by
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  change (∑ j : Fin 4, v j • L (I (e j))) = L (I v)
  calc
    _ = ∑ j : Fin 4, L (I (v j • e j)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, map_smul]
    _ = L (∑ j : Fin 4, I (v j • e j)) := (map_sum L _ _).symm
    _ = L (I (∑ j : Fin 4, v j • e j)) :=
      congrArg L (map_sum I _ _).symm
    _ = L (I v) := congrArg (fun w => L (I w)) hsum

/-- Use the native coordinate formula on the ordinary target itself.
The smooth section is read with exactly the trivialization used to
specify the connection entries. -/
private theorem reference_on_target :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ a : ASDGeometry.Complement G,
    let χ := extChartAt (𝓡 4) a
    let T := trivializationAt V (ASDAdjoint.Fiber E) a
    let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
    let b₀ := ASDDomains.coefficientBasis
    ∀ r : Fin 4 → E4 → V,
      (∀ z ∈ U, ∀ j (k l : Fin ASDDomains.coefficientDimension),
        b₀.repr (bracket (r j z) (b₀ l)) k =
          CovariantWeakSobolev.connectionCoefficient V S.nativeAdjoint.val b₀ a j k l z) →
      ∀ z ∈ U, ∀ v : E4,
        let u := mfderiv 𝓘(ℝ, E4) (𝓡 4) χ.symm z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
        ∀ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y →
          let s := fun w => T.continuousLinearMapAt ℝ (χ.symm w) (Y (χ.symm w))
          DifferentiableAt ℝ s z ∧
            fderiv ℝ s z v + bracket (∑ j : Fin 4, v j • r j z) (s z) =
              T.continuousLinearMapAt ℝ (χ.symm z)
                (S.nativeAdjoint.val Y (χ.symm z) u) := by
  intro Knot disk ν omega S G E J a χ T U b₀ r hr z hz v u Y hY s
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  obtain ⟨L, _, hentry, hsection⟩ :=
    the_actual_native_ordinary_connection_has_its_same_smooth_coordinate_coefficient S a
  have hopen : IsOpen U :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) a).isOpen_inter_preimage
      (isOpen_extChartAt_target a) T.open_baseSet
  have hdir : L z v = bracket (∑ j : Fin 4, v j • r j z) := by
    refine recover_direction (L z) (fun j => r j z) ?_ v
    intro j k l
    exact (hentry z hz j k l).trans (hr z hz j k l).symm
  obtain ⟨hs, hcov⟩ := hsection Y hY
  constructor
  · exact (hs.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)
  · rw [← hdir]
    exact hcov z hz v

/-- The exceptional sets for different samples may differ. Intersect
their full-measure sets once, retaining all coordinates of each row. -/
private theorem simultaneous_samples
    (D U : Set E4) (hDU : D ⊆ U)
    (r : Fin 4 → E4 → V)
    (hr : ∀ j, ContDiffOn ℝ ∞ (r j) U)
    (g t : ℕ → E4 → Fin 4 → V)
    (hg : ∀ n, ContinuousOn (g n) D)
    (ht : ∀ n, g n =ᵐ[(volume : Measure E4).restrict D] t n) :
    (∀ n j, ContinuousOn (fun z => r j z + g n z j) D) ∧
    (∀ᵐ z ∂(volume : Measure E4).restrict D,
      ∀ n j, r j z + t n z j = r j z + g n z j) := by
  constructor
  · intro n j
    have hc : ContinuousOn (r j) D :=
      (hr j).continuousOn.mono hDU
    have hf : ContinuousOn (fun z => g n z j) D :=
      (continuous_apply j).comp_continuousOn (hg n)
    exact hc.add hf
  · have hall : ∀ᵐ z ∂(volume : Measure E4).restrict D, ∀ n, g n z = t n z :=
      ae_all_iff.mpr ht
    filter_upwards [hall] with z hz
    intro n j
    exact congrArg (fun w : Fin 4 → V => r j z + w j) (hz n).symm

theorem a_single_ordinary_patch_recovers_the_native_reference_derivative_and_the_actual_directional_configuration_values :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let b₀ := ASDDomains.coefficientBasis
    let phys := fun (x : S.Configuration) H => ASDDomains.PhysicalRealization E J S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 (S.order - 1)
      (fun _ => 1) x H
    S.GeometryConditions → ∀ (a : P) (R : ℝ),
    let χ := extChartAt (𝓡 4) a
    let T := trivializationAt V (ASDAdjoint.Fiber E) a
    let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
    let c := χ a
    let read := fun (H : ASDAdjoint.CovariantTensor E 1) z (j : Fin 4) =>
      ∑ l, CovariantWeakSobolev.tensorCoefficient V b₀ H a ![j] l z • b₀ l
    0 < R → Metric.closedBall c R ⊆ U →
    ∀ (x : ℕ → S.Configuration) (A : ℕ → Fin 4 → E4 → V)
      (r : Fin 4 → E4 → V) (h : ℕ → ASDAdjoint.CovariantTensor E 1),
      (∀ n, phys (x n) (h n)) →
      (∀ j, ContDiffOn ℝ ∞ (r j) U) →
      (∀ z ∈ U, ∀ j (k l : Fin ASDDomains.coefficientDimension),
        b₀.repr (bracket (r j z) (b₀ l)) k =
          CovariantWeakSobolev.connectionCoefficient V S.nativeAdjoint.val b₀ a j k l z) →
      A = (fun n j z => r j z + read (h n) z j) →
      ∃ (D : Set E4) (f : S.Configuration → E4 → Fin 4 → V),
        let B := fun n j z => r j z + f (x n) z j
        IsOpen D ∧ c ∈ D ∧ D ⊆ Metric.ball c R ∧
        (∀ n j, ContinuousOn (B n j) D) ∧
        (∀ᵐ z ∂(volume : Measure E4).restrict D, ∀ n j, A n j z = B n j z) ∧
        ∀ z ∈ D, ∀ v : E4,
          let u := mfderiv 𝓘(ℝ, E4) (𝓡 4) χ.symm z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
          let d := fun X => ∑ j : Fin 4, v j • f X z j
          (∀ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y →
            let s := fun w => T.continuousLinearMapAt ℝ (χ.symm w) (Y (χ.symm w))
            DifferentiableAt ℝ s z ∧ fderiv ℝ s z v + bracket (∑ j : Fin 4, v j • r j z) (s z) =
              T.continuousLinearMapAt ℝ (χ.symm z) (S.nativeAdjoint.val Y (χ.symm z) u)) ∧
          Continuous d ∧
          ∀ p : ActualCore S, d (actualCoreOf S p) =
            T.continuousLinearMapAt ℝ (χ.symm z) (p.val.val (χ.symm z) ![u]) := by
  intro Knot disk ν omega S G E J P b₀ phys hg a R χ T U c read hR hU x A r h hphys hr hentry hA
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  let ms : MeasurableSpace P := borel _
  obtain ⟨D, C, f, ho, hc, hsub, hC, hcont, hagree, _, hvelocity⟩ :=
    every_actual_smooth_core_reading_on_the_open_window_is_the_continuous_representative_in_each_tangent_direction
      S hg a R hR hU
  have hDU : D ⊆ U :=
    hsub.trans (Metric.ball_subset_closedBall.trans hU)
  have hsample (n : ℕ) :
      f (x n) =ᵐ[(volume : Measure E4).restrict D] read (h n) :=
    (hagree (x n) (h n) (hphys n)).1
  obtain ⟨hB, heq⟩ :=
    simultaneous_samples D U hDU r hr
      (fun n => f (x n)) (fun n => read (h n))
      (fun n => hcont (x n)) hsample
  refine ⟨D, f, ho, hc, hsub, hB, ?_, ?_⟩
  · rw [hA]
    exact heq
  intro z hz v u d
  have hzU : z ∈ U := hDU hz
  refine ⟨reference_on_target S a r hentry z hzU v, ?_, ?_⟩
  · have hnonneg : 0 ≤ C * ∑ j : Fin 4, ‖v j‖ :=
      mul_nonneg hC (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    let K : ℝ≥0 := ⟨C * ∑ j : Fin 4, ‖v j‖, hnonneg⟩
    have hLip : LipschitzWith K d := by
      apply LipschitzWith.of_dist_le_mul
      intro X Y
      rw [dist_eq_norm]
      exact (hvelocity z hz v).2 X Y
    exact hLip.continuous
  · intro p
    have hu : (∑ j : Fin 4, v j • chartFrame a z j) = u :=
      inverse_chart_velocity a z v
    have hp := (hvelocity z hz v).1 p
    rw [hu] at hp
    exact hp

end KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryWindowReadsTheSameNativeDerivativeAndTheDenseConfigurationValuesTogether
