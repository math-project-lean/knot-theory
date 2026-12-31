import KnotHolonomy.ProofExecution20261113.OriginalEscapingZeroTraceHasNoConvergentGaugeSubsequence

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle TopologicalSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalFullZeroTraceIsSaturatedInItsOrdinaryGaugeCharts
open OriginalOrdinaryCoulombSlicesSupplyTheirFullGaugeRealCharts
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 650000
open KnotHolonomy.ProofExecution20261113.OriginalFullZeroTraceGivesItsActualEscapingSequenceAndEnergyRows
open KnotHolonomy.ProofExecution20261113.OriginalEscapingZeroTraceHasNoConvergentGaugeSubsequence

namespace KnotHolonomy.ProofExecution20261113.OriginalEscapeAvoidsEveryCompactSetInEveryGauge

universe u

private theorem orbit_separation {A : Type*} [PseudoMetricSpace A] (U : ℕ → A → Prop)
    (h : ∀ g : ℕ → ℕ, StrictMono g → ∀ z : ℕ → A, (∀ n, U (g n) (z n)) →
      ∀ x : A, ¬ Tendsto z atTop (𝓝 x))
    (K : Set A) (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ z : A, U n z → ∀ x ∈ K, δ ≤ dist z x := by
  classical
  by_contra hbad
  obtain ⟨d, _, hd, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hfail : ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧ ∃ z : A, U n z ∧ ∃ x ∈ K, dist z x < d k := by
    intro k
    by_contra hnone
    apply hbad
    refine ⟨d k, hd k, ?_⟩
    filter_upwards [eventually_ge_atTop k] with n hn
    intro z hz x hx
    exact le_of_not_gt fun hlt => hnone ⟨n, hn, z, hz, x, hx, hlt⟩
  choose i hi z hz x hx hdist using hfail
  obtain ⟨φ, hφ, hiφ⟩ := strictMono_subseq_of_id_le hi
  obtain ⟨a, _, ψ, hψ, ha⟩ := hK.tendsto_subseq (x := x ∘ φ) (fun n => hx (φ n))
  have hd0 : Tendsto (fun n => dist (x n) (z n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => dist_nonneg) ?_
    intro n
    exact (dist_comm (x n) (z n)).le.trans (hdist n).le
  apply h ((i ∘ φ) ∘ ψ) (hiφ.comp hψ) ((z ∘ φ) ∘ ψ) (fun n => hz (φ (ψ n))) a
  exact ha.congr_dist ((hd0.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop)

theorem the_same_escaping_curvatures_avoid_every_compact_set_uniformly_in_gauge :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → Measured S → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ (Z : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0),
      (∀ i q, q ∈ tsupport (Z i).ζ → ¬ ActiveEnd S q) →
      ∃ (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
        sharpBodyTable S Z value further D Ω ∧
        ∀ (P : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P.family e))
          (γ : ℝ) (ε C M L B : Bool → ℝ) (b : Coefficients),
        let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
        let X : Set S.Configuration := {x | ∃ (a : ℕ → ActualCore S) (z : ℕ → EquationSpace S)
          (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
          actualFullZeroTrace S P.family V path γ ε C M L B Ω b x a z F W}
        let R := fun a c : ↥X => S.Equivalent a.val c.val
        let q : ↥X → Quot R := Quot.mk R
        0 ≤ γ → γ < 1 → smallSelection γ path ε C M L B →
        ∀ (base : ↥X),
        (∀ m : {m : Quot R // m ≠ q base},
          ∃ w : ↥X, q w = m.val ∧ OriginalRegularInput S X w) →
        ∀ r : OpenPartialHomeomorph (Quot R) NNReal,
        q base ∈ r.source → r (q base) = 0 →
        ∀ κ₀ : ℝ, (∀ x ∈ X, nativeKappa S x κ₀) →
        ∃ (y : ℕ → ↥X) (f : ℕ → PhysicalBodyRead S),
          (∀ n, ∃ H : ASDClosedGraph.TwoForm S.bundle,
            sameNativeWeakCurvature S (y n).val H ∧
            ((fun q => f n q) =ᵐ[S.measure] readOriginalFullCurvature S H) ∧
            (1 - γ^2) * (‖f n‖^2 / 2) ≤ 4 * Real.pi^2 * κ₀ + 2 * (1/2 : ℝ)^2 * ‖b‖^2) ∧
          (∀ g : ℕ → ℕ, StrictMono g →
            ∀ z : ℕ → S.Configuration, (∀ n, S.Equivalent (y (g n)).val (z n)) →
            ¬ CauchySeq z) ∧
          ∀ K₀ : Set S.Configuration, IsCompact K₀ →
            ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ z : S.Configuration,
              S.Equivalent (y n).val z → ∀ x ∈ K₀, δ ≤ dist z x := by
  classical
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hν hGeom hM hN hFlat hFrames Z value further hInt
  obtain ⟨D, Ω, hTable, hEsc⟩ :=
    the_original_escaping_zero_trace_admits_no_convergent_regauged_subsequence
      S hν hGeom hM hN hFlat hFrames Z value further hInt
  refine ⟨D, Ω, hTable, ?_⟩
  intro P V γ ε C M L B b path X R q h0 h1 hsmall base hData r hz hr κ₀ hκ₀
  obtain ⟨_, y, f, hBad, hRows⟩ := hEsc P V γ ε C M L B b h0 h1 hsmall base hData r hz hr
  refine ⟨y, f, ?_, ?_, ?_⟩
  · intro n
    obtain ⟨H, κ, _, _, _, hH, _, huniq, hf, _, _, _, _, _, _, hbound⟩ := hRows n
    refine ⟨H, hH, hf, ?_⟩
    rw [huniq κ₀ (hκ₀ _ (y n).property)]
    exact hbound
  · intro g hg z he hc
    let T := ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 (S.order - 1)
    have hT : IsClosed T := by
      unfold T ASDDomains.SobolevJetSet
      exact isClosed_closure
    letI : CompleteSpace S.Configuration := completeSpace_coe_iff_isComplete.mpr hT.isComplete
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
    exact hBad g hg z he x hx
  · exact orbit_separation (fun n z => S.Equivalent (y n).val z) hBad

end KnotHolonomy.ProofExecution20261113.OriginalEscapeAvoidsEveryCompactSetInEveryGauge
