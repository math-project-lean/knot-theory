import KnotHolonomy.ProofExecution20261113.OriginalMultiplyingTheSamePhysicalCoreByOneRegularScalarTest

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Classical _root_.Topology Manifold ContDiff BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
open scoped InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 500000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneRegularScalarProbeSuppliesAnActualPhysicalDivergenceTest

universe u

-- Compactness is needed at the boundary of the source, where the
-- arbitrary total extension of the chart need not be continuous.
private theorem compact_probe
    {P : Type u} [TopologicalSpace P] [T2Space P]
    (c : PartialEquiv P (Model 4)) {K : Set (Model 4)}
    (hC : IsCompact (c.symm '' K))
    (ψ : Model 4 → ℝ) (hs : tsupport ψ ⊆ K) :
    HasCompactSupport (fun q : P => if q ∈ c.source then ψ (c q) else 0) := by
  let χ := fun q : P => if q ∈ c.source then ψ (c q) else 0
  have hsub : Function.support χ ⊆ c.symm '' K := by
    intro q hq
    change χ q ≠ 0 at hq
    unfold χ at hq
    by_cases h : q ∈ c.source
    · rw [ite_eq_left h] at hq
      exact ⟨c q, hs (subset_tsupport ψ hq), c.left_inv h⟩
    · rw [ite_eq_right h] at hq
      exact (hq rfl).elim
  exact hC.of_isClosed_subset (isClosed_tsupport χ) (closure_minimal hsub hC.isClosed)

theorem one_regular_scalar_probe_supplies_an_actual_physical_divergence_test :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    let F := fun (z : Model 4) (i : Fin 4) => j (c.symm z) (e (c.symm z) i);
    ∀ K : Set (Model 4), IsCompact K → K ⊆ c.target →
      ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
        let χ := fun q : P => if q ∈ c.source then ψ (c q) else 0;
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧
        (∀ q, q ∉ c.symm '' K → ∀ i, mvfderiv (𝓡 4) χ q (e q i) = 0) ∧
        (∀ w ∈ K, ∀ i, mvfderiv (𝓡 4) χ (c.symm w) (e (c.symm w) i) =
          fderiv ℝ ψ w (F w i)) := by
  intro K₀ disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g e hS hFrames p c j F K hK hsub ψ hd hc hs χ
  have hC : IsCompact (c.symm '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt_symm (I := 𝓡 4) p).mono hsub)
  obtain ⟨hsmooth, hread, _⟩ :=
    OriginalMultiplyingTheSamePhysicalCoreByOneRegularScalarTest.multiplying_the_same_physical_core_by_one_regular_scalar_test
      S hS hFrames p ψ hd hc (hs.trans hsub)
  have hD (q : P) (i : Fin 4) :
      mvfderiv (𝓡 4) χ q (e q i) =
        if q ∈ c.source then fderiv ℝ ψ (c q) (j q (e q i)) else 0 :=
    hread q i
  refine ⟨hsmooth, compact_probe c hC ψ hs, ?_, ?_⟩
  · intro q hq i
    rw [hD]
    by_cases h : q ∈ c.source
    · have hout : c q ∉ tsupport ψ :=
        fun ht => hq ⟨c q, hs ht, c.left_inv h⟩
      rw [ite_eq_left h, fderiv_of_notMem_tsupport ℝ hout, _root_.zero_apply]
    · exact ite_eq_right h
  · intro w hw i
    unfold F
    rw [hD, ite_eq_left (c.map_target (hsub hw)), c.right_inv (hsub hw)]

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    let F := fun (z : Model 4) (i : Fin 4) => j (c.symm z) (e (c.symm z) i);
    ∀ K : Set (Model 4), IsCompact K → K ⊆ c.target →
      ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
        let χ := fun q : P => if q ∈ c.source then ψ (c q) else 0;
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧
        (∀ q, q ∉ c.symm '' K → ∀ i, mvfderiv (𝓡 4) χ q (e q i) = 0) ∧
        (∀ w ∈ K, ∀ i, mvfderiv (𝓡 4) χ (c.symm w) (e (c.symm w) i) =
          fderiv ℝ ψ w (F w i)) := one_regular_scalar_probe_supplies_an_actual_physical_divergence_test.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneRegularScalarProbeSuppliesAnActualPhysicalDivergenceTest
