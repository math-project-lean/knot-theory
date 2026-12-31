import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisNativeClosure
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002HigherSeries
import KnotHolonomy.ProofExecution20261113.OriginalASDZeroOrderConnectionProductsHaveTheirActualOrderedSobolevJets

-- Preserved fragment namespace: OriginalASDRegularSourcePRO002HigherFullAxisNativeLimitSupport
noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002HigherQuantitativeFullAxisCores
open scoped Topology ContDiff Manifold ENNReal BigOperators
open private supported_lp_of_norm_limit from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllOrderCompactCoverApproximationsReturnTheSameClosedScalarJet
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 100000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisNativeLimitSupport
universe u

/-- Convergence inside the same native Sobolev closure preserves every
original Lp slot's measurable support, not just the zeroth value. -/
theorem same_original_native_core_limit_retains_every_supported_slot
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
    ∀ (p k : ℕ) (Kf : Set (ASDGeometry.Complement S.completion)), MeasurableSet Kf →
      ∀ (a : ℕ → ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k)
        (x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k),
        Tendsto (fun n => ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k (a n)) atTop (𝓝 x) →
        (∀ (n : ℕ) (j : Fin (k+1)) (q : ASDGeometry.Complement S.completion), q ∉ Kf →
          CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) (a n).val.val j.val q = 0) →
        ∀ j : Fin (k+1), ∀ᵐ q ∂S.measure, q ∉ Kf → (x : ASDDomains.JetSpace S.measure p k) j q = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro p k Kf hKf a x hLim hZero j
  let values := fun n => (ASDDomains.jetMap S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k (a n)) j
  have hProjection : Continuous (fun v : ASDDomains.JetSpace S.measure p k => v j) :=
    PiLp.continuous_apply 2 _ j
  have hSlotLim : Tendsto values atTop (𝓝 (x.val j)) :=
    hProjection.continuousAt.tendsto.comp (continuous_subtype_val.continuousAt.tendsto.comp hLim)
  apply supported_lp_of_norm_limit hKf.compl values (x.val j) hSlotLim
  intro n
  have hRead : (fun q => values n q) =ᵐ[S.measure]
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) (a n).val.val j.val :=
    ((a n).val.property.2 j).coeFn_toLp
  filter_upwards [hRead] with q hq
  intro hOutside
  rw [hq]
  exact hZero n j q hOutside

/-- The actual compact full-axis image support is preserved in every native
slot of the limit of its same descended cores, including when the ambient
support meets the original surface axis. -/
theorem same_full_axis_native_core_limit_keeps_its_actual_ambient_support
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
    ∀ (s : Completion.Surface disk) (p k : ℕ),
      let C := S.atlas.charts s
      let V := Model 4
      let U := ASDGeometry.uniformizingSource S.completion ν C.chart
      let phi := ASDGeometry.uniformizingMap S.completion ν C.chart
      ∀ (Q : Set V), IsCompact Q → Q ⊆ U →
        ∀ (theta : ℕ → V → ContinuousMultilinearMap ℝ
          (fun _ : Fin p => V) ASDAdjoint.AdjointModel),
          (∀ n, ContDiff ℝ ∞ (theta n)) → (∀ n, tsupport (theta n) ⊆ Q) →
          (∀ (n : ℕ) (j : ℤ) (z : V) (v : Fin p → V),
            theta n (ASDAdjoint.deckCoordinates ν j z)
              (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v o)) =
                C.isotropy j (theta n z v)) →
          ∀ (a : ℕ → ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference.val.val S.nativeAdjoint p k)
            (x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference.val.val S.nativeAdjoint p k),
            (∀ n, (a n).val.val = actualOriginalCoverTensorDescend S hGeom s p (theta n)) →
            Tendsto (fun n => ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric
              S.measure S.reference.val.val S.nativeAdjoint p k (a n)) atTop (𝓝 x) →
            ∀ j : Fin (k+1), ∀ᵐ q ∂S.measure, q.val ∉ phi '' Q →
              (x : ASDDomains.JetSpace S.measure p k) j q = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro s p k C V U phi Q hQ hQU theta hTheta hSupport hDeck a x hSame hLim
  have hImage : IsCompact (phi '' Q) := hQ.image_of_continuousOn
    (fun z hz => (actual_original_uniformizing_map_continuousAt S.completion ν C.chart
      z (hQU hz)).continuousWithinAt)
  let Kf : Set (ASDGeometry.Complement S.completion) := Subtype.val ⁻¹' (phi '' Q)
  have hClosed : IsClosed Kf := hImage.isClosed.preimage continuous_subtype_val
  apply same_original_native_core_limit_retains_every_supported_slot S p k Kf
    hClosed.measurableSet a x hLim
  intro n j q hOutside
  obtain ⟨_,hZero,_,_,_⟩ := same_compact_full_axis_tensor_has_actual_smooth_descent_and_support
    S hGeom s p (theta n) (hTheta n)
      (hQ.of_isClosed_subset (isClosed_tsupport (theta n)) (hSupport n))
      ((hSupport n).trans hQU) (hDeck n)
  have hTensorZero : ∀ q : ASDGeometry.Complement S.completion, q ∉ Kf → (a n).val.val q = 0 := by
    intro q hq
    rw [hSame n]
    exact hZero q (fun h => hq (Set.image_mono (hSupport n) h))
  exact actual_native_weighted_jet_zero_off_closed_support ASDAdjoint.AdjointModel
    S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
    (a n).val.val Kf hClosed hTensorZero j.val q hOutside

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisNativeLimitSupport

end -- noncomputable section for this fragment

-- Preserved fragment namespace: OriginalASDRegularSourcePRO002HigherActualEquationForcing
noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 100000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualEquationForcing
universe u v

/-- The same literal original target restrictions compose without changing
either scalar or two-form slots. -/
theorem same_original_target_restrictions_compose
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (l j k : ℕ) (hlj : l ≤ j) (hjk : j ≤ k)
    (f : ASDLinearization.TargetSpace S.measure k) :
    actualOriginalTargetJetRestriction S l j hlj
      (actualOriginalTargetJetRestriction S j k hjk f) =
        actualOriginalTargetJetRestriction S l k (hlj.trans hjk) f := by
  rfl

/-- The exact SOURCE smoothing maps remove the same stationary and moving
Hessian terms from an actual equation. The remaining local linearized
forcing has original rank-zero and rank-two native order-k jets, and its
literal low restriction is exactly the given Pa x. This theorem supplies
forcing regularity; it does not assert elliptic gain for x. -/
theorem same_actual_Q_solution_has_original_higher_jets_for_its_local_linearized_forcing
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let N := EuclideanSpace ℝ (Fin 12)
    let Y := Lp N 2 S.measure
    let XT := fun r => ASDLinearization.SourceSpace S.measure r
    let YT := fun r => ASDLinearization.TargetSpace S.measure r
    ∀ (m k : ℕ) (hk : 1 ≤ k) (hkm : k < m)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (SX₁ : Submodule ℝ (XT 1)) (TY₁ : Submodule ℝ (YT 1))
      (SXk : Submodule ℝ (XT k))
      (IX : X ≃L[ℝ] SX₁) (IY : Y ≃L[ℝ] TY₁)
      (value : X →L[ℝ] Y) (Pa : X →L[ℝ] Y) (Zlin : Y →L[ℝ] Y)
      (Omega : ℕ → X →L[ℝ] Y) (body : ℕ → X → P → N),
      (∀ j x, (fun p => Omega j x p) =ᵐ[S.measure] body j x) →
      Summable (fun j => ‖Omega j‖) →
      ∀ (Zk Ωk : SXk →L[ℝ] YT (k+1)),
        (∀ z : SXk,
          Zk z ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint (k+1) ∧
          Ωk z ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint (k+1)) →
        (∀ (z : SXk) (x : X), actualOriginalJetRestriction S 1 1 k hk z.val = (IX x : XT 1) →
          actualOriginalTargetJetRestriction S 1 (k+1) (by omega) (Zk z) =
            (IY (Zlin (value x)) : YT 1) ∧
          ∃ fΩ : Y,
            actualOriginalTargetJetRestriction S 1 (k+1) (by omega) (Ωk z) = (IY fΩ : YT 1) ∧
            (fun p => fΩ p) =ᵐ[S.measure] fun p => ∑' j, body j x p) →
        ∀ (z : SXk) (x : X) (fm : YT m) (f : Y),
          actualOriginalJetRestriction S 1 1 k hk z.val = (IX x : XT 1) →
          fm ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint m →
          actualOriginalTargetJetRestriction S 1 m (by omega) fm = (IY f : YT 1) →
          (Pa + Zlin.comp value + ∑' j, Omega j) x = f →
          let F : YT (k+1) :=
            actualOriginalTargetJetRestriction S (k+1) m (by omega) fm - Zk z - Ωk z
          (WithLp.ofLp F).1 ∈ ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas
            S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 0 k ∧
          (WithLp.ofLp F).2 ∈ ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas
            S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 2 k ∧
          actualOriginalTargetJetRestriction S 1 (k+1) (by omega) F =
            (IY (Pa x) : YT 1) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  intro N Y XT YT m k hk hkm X _ _ SX₁ TY₁ SXk IX IY value Pa Zlin Omega body
    hOmega hSum Zk Ωk hMem hLow z x fm f hzx hfm hLowF hQ F
  let fm' := actualOriginalTargetJetRestriction S (k+1) m (by omega) fm
  have hfm' : fm' ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint (k+1) :=
    actual_original_target_jet_restriction_maps_target_set S (k+1) m (by omega) fm hfm
  have h0 (w : YT (k+1))
      (hw : w ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint (k+1)) :
      (WithLp.ofLp w).1 ∈ (originalNativeSobolevSubmodule S 0 k :
        Set (ASDDomains.JetSpace S.measure 0 k)) := by
    rw [originalNativeSobolevSubmodule_has_exactly_the_original_carrier]
    change (WithLp.ofLp w).1 ∈ ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 0 (k+1-1)
    exact actual_original_target_scalar_jet_mem_sobolev_set S (k+1) w hw
  have h2 (w : YT (k+1))
      (hw : w ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint (k+1)) :
      (WithLp.ofLp w).2 ∈ (originalNativeSobolevSubmodule S 2 k :
        Set (ASDDomains.JetSpace S.measure 2 k)) := by
    rw [originalNativeSobolevSubmodule_has_exactly_the_original_carrier]
    change (WithLp.ofLp w).2 ∈ ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 2 (k+1-1)
    exact actual_original_target_two_form_jet_mem_sobolev_set S (k+1) w hw
  refine ⟨?_,?_,?_⟩
  · rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier]
    change (WithLp.ofLp fm').1 - (WithLp.ofLp (Zk z)).1 - (WithLp.ofLp (Ωk z)).1 ∈
      (originalNativeSobolevSubmodule S 0 k : Set (ASDDomains.JetSpace S.measure 0 k))
    exact (originalNativeSobolevSubmodule S 0 k).sub_mem
      ((originalNativeSobolevSubmodule S 0 k).sub_mem (h0 fm' hfm') (h0 (Zk z) (hMem z).1))
      (h0 (Ωk z) (hMem z).2)
  · rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier]
    change (WithLp.ofLp fm').2 - (WithLp.ofLp (Zk z)).2 - (WithLp.ofLp (Ωk z)).2 ∈
      (originalNativeSobolevSubmodule S 2 k : Set (ASDDomains.JetSpace S.measure 2 k))
    exact (originalNativeSobolevSubmodule S 2 k).sub_mem
      ((originalNativeSobolevSubmodule S 2 k).sub_mem (h2 fm' hfm') (h2 (Zk z) (hMem z).1))
      (h2 (Ωk z) (hMem z).2)
  · obtain ⟨hZ,fΩ,hΩ,hΩae⟩ := hLow z x hzx
    have hSeries := pro002_same_operator_sum_has_the_same_ae_body Omega body hOmega hSum x
    have hfΩ : fΩ = (∑' j, Omega j) x := Lp.ext (hΩae.trans hSeries.symm)
    change actualOriginalTargetJetRestriction S 1 (k+1) (by omega)
      (actualOriginalTargetJetRestriction S (k+1) m (by omega) fm - Zk z - Ωk z) = _
    rw [map_sub,map_sub,same_original_target_restrictions_compose,hLowF,hZ,hΩ,hfΩ]
    have hEquation := congrArg (fun y : Y => (IY y : YT 1)) hQ
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
      map_add,Submodule.coe_add] at hEquation
    rw [← hEquation]
    abel

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualEquationForcing

end -- noncomputable section for this fragment

-- Preserved fragment namespace: OriginalASDRegularSourcePRO002HigherAsymmetricPhysicalProducts
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 100000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherAsymmetricPhysicalProducts

abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev F (r : ℕ) := EuclideanSpace ℝ (Fin r)
abbrev Words := List (Fin 4)
abbrev FlatJets (r : ℕ) (O : Set E4) := Words → Lp (F r) 2 ((volume : Measure E4).restrict O)

/-- The same ordered distributional derivative equations used by the
actual finite full-cover read parent. -/
def WeakOrdered (r : ℕ) (O : Set E4) (k : ℕ) (jets : FlatJets r O) : Prop :=
  ∀ (word : Words) (i : Fin 4), word.length < k →
    ∀ v : E4 → F r, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
      ∫ x, inner ℝ (jets (i :: word) x) (v x) ∂((volume : Measure E4).restrict O) =
        -∫ x, inner ℝ (jets word x)
          (fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ)))
            ∂((volume : Measure E4).restrict O)

def orderedJetSize (r k : ℕ) (O : Set E4) (jets : FlatJets r O) : ℝ :=
  ∑ n : Fin (k+1), ∑ i : Fin n.val → Fin 4, ‖jets (List.ofFn i)‖

/-- A connection with s>=4 physical weak orders multiplies the current
order-k physical solution without losing an order when k<s. Both matrix
factors and the actual bilinear product keep their literal values. This
is the asymmetric product needed before applying the smooth-reference
primal elliptic gain. -/
theorem same_higher_connection_preserves_the_current_physical_weak_order
    (rA rB rC : ℕ) (x₀ : E4) (R r : ℝ) (hr : 0 < r) (hrR : r < R)
    (hBox : Metric.closedBall x₀ R ⊆
      {x : E4 | ∀ i : Fin 4, WithLp.ofLp x i ∈ Ioo (-Real.pi) Real.pi})
    (U : Set E4) (hU : IsOpen U) (hRU : Metric.closedBall x₀ R ⊆ U)
    (Min : E4 → F rB →L[ℝ] F rB) (Mout : E4 → F rC →L[ℝ] F rC)
    (hMin : ContDiffOn ℝ ∞ Min U) (hMout : ContDiffOn ℝ ∞ Mout U)
    (s k : ℕ) (hs : 4 ≤ s) (hks : k < s) :
    ∃ D > 0, ∀ (T : F rA →L[ℝ] F rB →L[ℝ] F rC)
      (a : FlatJets rA (Metric.ball x₀ R))
      (u : FlatJets rB (Metric.ball x₀ R)),
      WeakOrdered rA (Metric.ball x₀ R) s a →
      WeakOrdered rB (Metric.ball x₀ R) k u →
      ∃ out : FlatJets rC (Metric.ball x₀ r),
        WeakOrdered rC (Metric.ball x₀ r) k out ∧
        ((fun x => out [] x) =ᵐ[(volume : Measure E4).restrict (Metric.ball x₀ r)]
          fun x => Mout x (T (a [] x) (Min x (u [] x)))) ∧
        ∀ (j : ℕ) (i : Fin j → Fin 4), j ≤ k →
          ‖out (List.ofFn i)‖ ≤ D * ‖T‖ *
            orderedJetSize rA s (Metric.ball x₀ R) a *
              orderedJetSize rB k (Metric.ball x₀ R) u := by
  obtain ⟨D,hD,hProduct⟩ :=
    OriginalASDZeroOrderConnectionProductsHaveTheirActualOrderedSobolevJets.the_same_smoothly_weighted_zero_order_bilinear_products_have_all_their_ordered_weak_jets
      rA rB rC x₀ R r hr hrR hBox U hU hRU Min Mout hMin hMout s k hs hks
  refine ⟨D,hD,?_⟩
  intro T a u ha hu
  obtain ⟨out,hWeak,hRead,hNorm⟩ := hProduct T a u
    (fun word i hi v hv => ha word i hi v hv.1 hv.2.1 hv.2.2)
    (fun word i hi v hv => hu word i hi v hv.1 hv.2.1 hv.2.2)
  refine ⟨out,?_,?_,?_⟩
  · intro word i hi v hv hc hSupport
    exact hWeak word i hi v ⟨hv,hc,hSupport⟩
  · have hZero := hRead [] (by simp)
    simpa only [List.foldr_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Prod.fst,Prod.snd,add_zero] using hZero
  · intro j i hj
    exact hNorm j i hj

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherAsymmetricPhysicalProducts

end -- noncomputable section for this fragment
