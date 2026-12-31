import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryAllRankJetBounds
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002JetMeasurabilityAndDensity
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002CompactSmoothNativeReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativeNormIntegration
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeLimitTools
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryRankOneTensorReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineHomRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomMetricRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeakEquationBridge
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisTranslation
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AffineSmoothOrderedReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDBodyWeakJetsAreTheSamePeriodicFourierGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeBoundsAssembly

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDMeasuredPRO002JetMeasurabilityAndDensity
open OriginalASDMeasuredPRO002CompactSmoothNativeReturn
open OriginalASDMeasuredPRO002OrdinaryAllRankJetBounds
open OriginalASDRegularSourcePRO002HigherVanishingJets
open OriginalASDRegularSourcePRO002HigherNativeVanishingJets
open scoped Topology ContDiff Manifold ENNReal BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000


noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDMeasuredPRO002OrdinaryAllRankJetBounds
open OriginalASDMeasuredPRO002OrdinaryUniformCoreBounds
open OriginalASDRegularSourcePRO002HigherNativeLimitTools
open scoped Topology ContDiff Manifold ENNReal BigOperators

open private core_add core_smul jetMap_add jetMap_smul from
  KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
open private eLpNorm_eq_of_lp_read ofReal_ordered_norm_sum from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllOrderCompactCoverApproximationsReturnTheSameClosedScalarJet

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeClosure

universe u v

private theorem same_ordered_read_sub_on_open
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set (Model 4)) (hU : IsOpen U) (f g : Model 4 → F)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (word : List (Fin 4)) :
    ∀ z ∈ U, sameOrdinaryWord word (f-g) z =
      sameOrdinaryWord word f z - sameOrdinaryWord word g z := by
  induction word with
  | nil => intro z _; rfl
  | cons i word ih =>
    intro z hz
    have he : sameOrdinaryWord word (f-g) =ᶠ[𝓝 z]
        sameOrdinaryWord word f - sameOrdinaryWord word g :=
      Filter.mem_of_superset (hU.mem_nhds hz) (fun y hy => ih y hy)
    have hdf := (same_ordinary_ordered_reads_are_smooth_on_the_actual_open_chart
      U hU f hf word).differentiableOn (by simp)
    have hdg := (same_ordinary_ordered_reads_are_smooth_on_the_actual_open_chart
      U hU g hg word).differentiableOn (by simp)
    change fderiv ℝ (sameOrdinaryWord word (f-g)) z _ = _
    rw [he.fderiv_eq]
    rw [fderiv_sub ((hdf z hz).differentiableAt (hU.mem_nhds hz))
      ((hdg z hz).differentiableAt (hU.mem_nhds hz))]
    rfl

private theorem same_original_ordinary_read_preserves_tensor_subtraction
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (p : ℕ) (anchor : ASDGeometry.Complement S.completion)
      (T R : ASDAdjoint.CovariantTensor S.bundle p) (z : Model 4),
      AdjointTensorChartReadout.localReadout S.bundle S.adjoint S.metricData.metric anchor
        (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) (T-R) z =
      AdjointTensorChartReadout.localReadout S.bundle S.adjoint S.metricData.metric anchor
        (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) T z -
      AdjointTensorChartReadout.localReadout S.bundle S.adjoint S.metricData.metric anchor
        (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) R z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro p anchor T R z
  exact congrFun (map_sub
    (AdjointTensorChartReadout.localReadout S.bundle S.adjoint S.metricData.metric anchor
      (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel)) T R) z

/-- Given-coordinate convergence returns the actual compact native tensors
to their unchanged Sobolev closure. The actual smooth initial coordinate
factor is retained through every native covariant derivative. -/
theorem actual_source_frames_close_the_same_given_coordinate_approximations
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hν : ν ≠ 0) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (p k : ℕ) (anchor : ASDGeometry.Complement S.completion)
      (L : Set (Model 4)), IsCompact L →
      L ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
    let e := extChartAt (𝓡 4) anchor
    let V := e.source ∩ e ⁻¹' L
    let flat := (volume : Measure (Model 4)).restrict L
    let A := EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension p)
    let read := fun T : ASDAdjoint.CovariantTensor S.bundle p =>
      AdjointTensorChartReadout.localReadout S.bundle S.adjoint S.metricData.metric anchor
        (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) T
    let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k
    ∀ (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F]
      (C0 : Model 4 → F →L[ℝ] A),
      ContDiffOn ℝ ∞ C0 (AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor) →
    ∃ D : ℝ, ∀ (T : ℕ → ASDAdjoint.CovariantTensor S.bundle p),
      (∀ n, CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (T n)) →
      (∀ n q, q ∉ V → T n q = 0) →
      ∀ (fCoord : ℕ → Model 4 → F),
        (∀ n, ContDiffOn ℝ ∞ (fCoord n)
          (AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor)) →
        (∀ n z, z ∈ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
          read (T n) z = C0 z (fCoord n z)) →
      ∀ (approx : List (Fin 4) → ℕ → Lp F 2 flat) (jets : List (Fin 4) → Lp F 2 flat),
        (∀ word, word.length ≤ k → ∀ n,
          (fun z => approx word n z) =ᵐ[flat] sameOrdinaryWord word (fCoord n)) →
        (∀ word, word.length ≤ k → Tendsto (approx word) atTop (𝓝 (jets word))) →
        ∃ a : ℕ → Core, (∀ n, (a n).val.val = T n) ∧
          ∃ x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint p k,
            Tendsto (fun n => ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference.val.val S.nativeAdjoint p k (a n)) atTop (𝓝 x) ∧
            ‖(x : ASDDomains.JetSpace S.measure p k)‖ ≤
              D * ∑ j : Fin (k+1), ∑ word : Fin j.val → Fin 4, ‖jets (List.ofFn word)‖ := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro p k anchor L hL hLU e V flat A read Core F _ _ C0 hC0
  let U := AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor
  have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen S.bundle S.adjoint anchor
  obtain ⟨N,hN,hCore⟩ := actual_source_frames_supply_uniform_native_core_bounds_from_given_smooth_coordinates
    S hFrame hGeom hν p k anchor L hL hLU F C0 hC0
  let D : ℝ := ((k+1 : ℕ) : ℝ) * N.toReal
  refine ⟨D,?_⟩
  intro T hT hZero fCoord hF hFactor approx jets hRead hLim
  choose a hSame hBound using fun n => hCore (T n) (hT n) (hZero n) (fCoord n) (hF n) (hFactor n)
  let embed := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint p k
  have hEstimate (b : Core) (g : Model 4 → F) (f : List (Fin 4) → Lp F 2 flat)
      (hf : ∀ w, w.length ≤ k →
        (fun z => f w z) =ᵐ[flat] sameOrdinaryWord w g)
      (hb : ∀ l : Fin (k+1),
        eLpNorm (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val l.val)
          2 S.measure ≤ N * ∑ j : Fin (k+1), ∑ word : Fin j.val → Fin 4,
            eLpNorm (sameOrdinaryWord (List.ofFn word) g) 2 flat) :
      ‖embed b‖ ≤ D * ∑ j : Fin (k+1), ∑ word : Fin j.val → Fin 4, ‖f (List.ofFn word)‖ := by
    have hSum : (∑ j : Fin (k+1), ∑ word : Fin j.val → Fin 4,
        eLpNorm (sameOrdinaryWord (List.ofFn word) g) 2 flat) =
        ENNReal.ofReal (∑ j : Fin (k+1), ∑ word : Fin j.val → Fin 4, ‖f (List.ofFn word)‖) := by
      rw [ofReal_ordered_norm_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro word _
      exact eLpNorm_eq_of_lp_read (hf (List.ofFn word)
        (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ j.isLt))
    have hSlots (l : Fin (k+1)) := hb l
    rw [hSum] at hSlots
    have hNorm := same_original_core_jet_norm_of_literal_slot_bounds S p k b N
      (∑ j : Fin (k+1), ∑ word : Fin j.val → Fin 4, ‖f (List.ofFn word)‖) hN
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hSlots
    simpa only [embed,D,mul_assoc] using hNorm
  have hNorm (n : ℕ) : ‖embed (a n)‖ ≤ D *
      ∑ j : Fin (k+1), ∑ word : Fin j.val → Fin 4, ‖approx (List.ofFn word) n‖ := by
    exact hEstimate (a n) (fCoord n) (fun w => approx w n)
      (fun w hw => hRead w hw n) (by simpa only [hSame n] using hBound n)
  let addCore := core_add S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint p k
  let smulCore := core_smul S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint p k
  have hDiff (n m : ℕ) : ‖embed (a n) - embed (a m)‖ ≤
      D * ∑ j : Fin (k+1), ∑ word : Fin j.val → Fin 4,
        ‖approx (List.ofFn word) n - approx (List.ofFn word) m‖ := by
    let b : Core := addCore (a n) (smulCore (-1) (a m))
    have hbSame : b.val.val = T n - T m := by
      change (fun q => (a n).val.val q + (-1 : ℝ) • (a m).val.val q) = _
      rw [hSame n,hSame m]
      funext q
      simp only [Pi.sub_apply,sub_eq_add_neg]
      exact congrArg (fun t => T n q + t) (neg_one_smul ℝ (T m q))
    have hbZero : ∀ q ∉ V, b.val.val q = 0 := by
      intro q hq
      rw [hbSame,Pi.sub_apply,hZero n q hq,hZero m q hq,sub_self]
    have hbFactor : ∀ z ∈ U, read b.val.val z = C0 z ((fCoord n - fCoord m) z) := by
      intro z hz
      rw [hbSame]
      have hSub : read (T n - T m) z = read (T n) z - read (T m) z :=
        same_original_ordinary_read_preserves_tensor_subtraction S p anchor (T n) (T m) z
      rw [hSub,hFactor n z hz,hFactor m z hz,Pi.sub_apply,map_sub]
    obtain ⟨c,hc,hcBound⟩ := hCore b.val.val b.val.property.1 hbZero
      (fCoord n - fCoord m) ((hF n).sub (hF m)) hbFactor
    have hcEq : c = b := Subtype.ext (Subtype.ext hc)
    rw [hcEq] at hcBound
    have hbRead (w : List (Fin 4)) (hw : w.length ≤ k) :
        (fun z => (approx w n - approx w m) z) =ᵐ[flat]
          sameOrdinaryWord w (fCoord n - fCoord m) := by
      filter_upwards [Lp.coeFn_sub (approx w n) (approx w m),hRead w hw n,hRead w hw m,
        ae_restrict_mem hL.measurableSet] with z hz hn hm hzL
      rw [hz]
      change approx w n z - approx w m z = _
      rw [hn,hm]
      exact (same_ordered_read_sub_on_open U hU (fCoord n) (fCoord m)
        (hF n) (hF m) w z (hLU hzL)).symm
    have hbEmbed : embed b = embed (a n) - embed (a m) := by
      change ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k (addCore (a n) (smulCore (-1) (a m))) = _
      rw [jetMap_add S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k,
        jetMap_smul S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint p k]
      simp only [embed,neg_one_smul,sub_eq_add_neg]
    rw [← hbEmbed]
    exact hEstimate b (fCoord n - fCoord m) (fun w => approx w n - approx w m) hbRead hcBound
  obtain ⟨x,hx,hxNorm⟩ :=
    same_original_core_cauchy_limit_belongs_to_its_native_sobolev_closure S p k a
      (Lp F 2 flat) D approx jets hLim hNorm hDiff
  exact ⟨a,hSame,x,hx,hxNorm⟩


/-- Every convergent family of actual compact ordinary coordinate jets
returns to the same original Sobolev closure. Both the selected frames and
the physical tensor represented by each approximant are retained. -/
theorem actual_source_frames_close_the_same_ordinary_coordinate_approximations
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hν : ν ≠ 0) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (p k : ℕ) (anchor : ASDGeometry.Complement S.completion)
      (L : Set (Model 4)), IsCompact L →
      L ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
    let e := extChartAt (𝓡 4) anchor
    let V := e.source ∩ e ⁻¹' L
    let flat := (volume : Measure (Model 4)).restrict L
    let A := EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension p)
    let read := fun T : ASDAdjoint.CovariantTensor S.bundle p =>
      AdjointTensorChartReadout.localReadout S.bundle S.adjoint S.metricData.metric anchor
        (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) T
    let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k
    ∃ D : ℝ, ∀ (T : ℕ → ASDAdjoint.CovariantTensor S.bundle p),
      (∀ n, CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (T n)) →
      (∀ n q, q ∉ V → T n q = 0) →
      ∀ (approx : List (Fin 4) → ℕ → Lp A 2 flat) (jets : List (Fin 4) → Lp A 2 flat),
        (∀ word, word.length ≤ k → ∀ n,
          (fun z => approx word n z) =ᵐ[flat] sameOrdinaryWord word (read (T n))) →
        (∀ word, word.length ≤ k → Tendsto (approx word) atTop (𝓝 (jets word))) →
        ∃ a : ℕ → Core, (∀ n, (a n).val.val = T n) ∧
          ∃ x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint p k,
            Tendsto (fun n => ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference.val.val S.nativeAdjoint p k (a n)) atTop (𝓝 x) ∧
            ‖(x : ASDDomains.JetSpace S.measure p k)‖ ≤
              D * ∑ j : Fin (k+1), ∑ word : Fin j.val → Fin 4, ‖jets (List.ofFn word)‖ := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro p k anchor L hL hLU e V flat A read Core
  obtain ⟨D,hD⟩ := actual_source_frames_close_the_same_given_coordinate_approximations
    S hFrame hGeom hν p k anchor L hL hLU A
      (fun _ => ContinuousLinearMap.id ℝ A) contDiffOn_const
  refine ⟨D,?_⟩
  intro T hT hZero approx jets hRead hLim
  exact hD T hT hZero (fun n => read (T n))
    (fun n => AdjointTensorChartReadout.localReadout_smooth S.bundle S.adjoint
      S.metricData.metric anchor (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel) (T n) (hT n))
    (fun _ _ _ => rfl) approx jets hRead hLim

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeClosure
