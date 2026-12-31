import KnotHolonomy.ProofExecution20261113.OriginalTheActualSmoothOrbifoldCoreBoundsEachSlotOfTheSameClosedPhysicalConnection
import KnotHolonomy.ProofExecution20261113.OriginalActedMatrixReadingsInTheTrueLiftGiveTheStrongUnscaledNativeOrderedGerms
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
open OriginalTheSameFiniteLiftedPatchTransfersEveryStrongOrderedWordToThePhysicalCovariantSlots
set_option maxHeartbeats 1070000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalTheActualSmoothOrbifoldCoreBoundsEachSlotOfTheSameClosedPhysicalConnection OriginalActedMatrixReadingsInTheTrueLiftGiveTheStrongUnscaledNativeOrderedGerms OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates (FullRead)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherFullAxisAffineTensorSlots (fullTensorCoefficients)
open scoped Matrix Matrix.Norms.Elementwise
set_option maxHeartbeats 1310000000

namespace KnotHolonomy.ProofExecution20261113.OriginalAllTheActualClosedGaugeRepresentativesHaveTheSamePhysicalCompactJetBounds

universe u

theorem the_unweighted_native_slots_of_the_actual_acted_sequence_are_cauchy_on_each_true_lifted_compact_patch :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let g := S.metricData.metric
    let b := ASDDomains.coefficientBasis
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    let k := S.order - 1
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ A₀ D₀ 1 k
    let embed := ASDDomains.jetMap E J S.atlas g μ A₀ D₀ 1 k
    let X := originalNativeSobolevSubmodule S 1 k
    let x := fun a : S.Configuration => (⟨a.val, by
      change a.val ∈ (X : Set (ASDDomains.JetSpace μ 1 k))
      rw [show (X : Set (ASDDomains.JetSpace μ 1 k)) = _ from
        originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k]
      exact a.property⟩ : X)
    let V := Model 4
    ∀ (U : Set P) (W K : Set V) (q : V → P) (c : ℝ≥0∞) (D : ℝ)
      (j : Fin (k+1)),
      let m := (volume : Measure V).restrict W
      let h := m.restrict K
      MeasurableSet U → IsCompact K →
      AEMeasurable q h → Measure.map q h ≪ μ → c ≠ ⊤ → 0 ≤ D →
      μ.restrict U ≤ c • Measure.map q h →
      ∀ R : List (Fin 4) → X →L[ℝ] Lp (FullRead 1) 2 m,
      (∀ (T : Core) (y : X), y.val = embed T → ∀ᵐ z ∂h,
        ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D₀.val b (fun _ => 1)
          T.val.val j.val (q z)‖ ≤ D * ∑ l : Fin (j.val+1), ∑ a : Fin l.val → Fin 4,
            ‖R (List.ofFn a) y z‖) →
      ∀ u : ℕ → S.Configuration,
        ∀ (center : V) (L : V ≃L[ℝ] V) (O : Set V)
          (T : ℕ → V → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V) ASDAdjoint.AdjointModel)
          (c₀ : Fin 4 → ℕ → V → Matrix2) (r : Fin 4 → V → ASDAdjoint.AdjointModel),
          let α := fun z => center + L z
          let e := fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ)
          IsOpen W → K ⊆ W → IsOpen O → O ⊆ Metric.ball (0 : V) 1 → K ⊆ α '' O →
          (∀ n, OrderedWeakJets W k (fun l => R l (x (u n)))) →
          (∀ n, (fun z => R [] (x (u n)) z) =ᵐ[m] fun z => fullTensorCoefficients 1 (T n z)) →
          (∀ z ∈ O, ∀ i, StrongReadAt k z (c₀ i)) → (∀ i, ContDiffOn ℝ ∞ (r i) O) →
          (∀ n, ∀ᵐ z ∂(volume : Measure V).restrict O, ∀ i,
            matrixRead (T n (α z) (fun _ => L (e i)) + r i z) = c₀ i n z) →
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m' ≥ N, ∀ n ≥ N,
          eLpNorm (fun p => (u m').val j p - (u n).val j p) 2 (μ.restrict U) < ENNReal.ofReal ε := by
  intro Knot disk ν omega S G P E J μ g b A₀ D₀
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel _
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro k Core embed X x V U W K q c D j m h hU hK hq hac hc hD hdom R hcore u
    center L O T c₀ r α e hW hKW hO hball himage hweak hzero hstrong hr hmatrix
  refine the_same_smooth_native_orbifold_estimate_controls_the_unweighted_jet_of_each_actual_completed_connection
    S U W K q c D j hU hK hq hac hc hD hdom R hcore u ?_
  intro l hl y hy
  obtain ⟨z, hz, hzy⟩ := himage hy
  have hzW : α z ∈ W := hzy.symm ▸ hKW hy
  obtain ⟨A, hA, hzA, _, hwords⟩ :=
    the_same_strong_matrices_in_the_actual_affine_lift_control_every_unscaled_native_word_locally
      k z center L W O hW hzW hO hz (hball hz)
      T (fun n a => R a (x (u n))) c₀ r hweak hzero (hstrong z hz) hr hmatrix
  have hyA : y ∈ A := hzy ▸ (show α z ∈ A from hzA)
  exact ⟨A, hA, hyA, hwords l (hl.trans (Nat.le_of_lt_succ j.isLt))⟩

end KnotHolonomy.ProofExecution20261113.OriginalAllTheActualClosedGaugeRepresentativesHaveTheSamePhysicalCompactJetBounds
