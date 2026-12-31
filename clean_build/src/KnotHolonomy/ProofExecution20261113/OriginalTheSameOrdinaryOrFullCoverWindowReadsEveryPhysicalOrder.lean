import KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryConnectionChartReturnsItsOwnClosedNativeEstimateOnTheActualUnscaledLifts
import KnotHolonomy.ProofExecution20261113.OriginalEveryFullAxisWindowReturnsItsOwnClosedNativeEstimateOnTheActualUnscaledLifts

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead (anchoredHomRead)
local notation "V" => EuclideanSpace ℝ (Fin 4)
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates (FullRead oneReadTwelve)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
  (OrderedWeakJets same_fixed_linear_read_preserves_every_actual_ordered_weak_jet
    same_fixed_linear_read_keeps_the_literal_zero_word)
open OriginalASDRegularSourcePRO002HigherFullAxisAffineTensorSlots
  (fullTensorCoefficients affineTensorSlotRead)
open OriginalASDRegularSourcePRO002HigherFullAxisAffineOrderedRead
open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalEveryOrdinaryConnectionChartReturnsItsOwnClosedNativeEstimateOnTheActualUnscaledLifts
open OriginalEveryFullAxisWindowReturnsItsOwnClosedNativeEstimateOnTheActualUnscaledLifts

local notation "Word₄" => List (Fin 4)
local notation "Form₄" => ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V) ASDAdjoint.AdjointModel
local notation "flat₄" => Measure.restrict (volume : Measure V)

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameOrdinaryOrFullCoverWindowReadsEveryPhysicalOrder

universe u

/- First work at the order actually stored by the setup. The element fed
   to the bounded family is obtained from this configuration's jet value.
   This lets the physical clause pick the very same tensor in either case. -/
private theorem physical_words_in_chart :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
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
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    let k := S.order - 1
    let X := originalNativeSobolevSubmodule S 1 k
    let _x := fun a : S.Configuration => (⟨a.val, by
      change a.val ∈ (X : Set (ASDDomains.JetSpace μ 1 k))
      rw [show (X : Set (ASDDomains.JetSpace μ 1 k)) = _ from
        originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k]
      exact a.property⟩ : X)
    S.GeometryConditions → 0 < ν →
    ∀ (u : S.Configuration) (H : ASDAdjoint.CovariantTensor E 1),
      ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) u H →
    ∀ (W : Set V) (c : V) (T : ASDAdjoint.CovariantTensor E 1 → V → Form₄),
    IsOpen W → IsCompact (closure W) →
    ((∃ a : P,
        let χ := extChartAt (𝓡 4) a
        let θ := fun z : V => χ a + z
        let U := AdjointTensorChartReadout.chartDomain E J a
        c = 0 ∧ closure W ⊆ θ ⁻¹' U ∧
        T = fun (H : ASDAdjoint.CovariantTensor E 1) (z : V) =>
          (continuousMultilinearCurryFin1 ℝ V ASDAdjoint.AdjointModel).symm
            (anchoredHomRead ASDAdjoint.AdjointModel a H (θ z))) ∨
      (∃ (s : Completion.Surface disk) (q : V → P),
        let C := S.atlas.charts s
        let U := ASDGeometry.uniformizingSource G ν C.chart
        let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart
        closure W ⊆ U ∧
        (∀ᵐ z ∂flat₄ W, ∃ h : z ∈ Off, q z = ASDAdjoint.coverPoint ν C.chart ⟨z,h⟩) ∧
        T = fun (H : ASDAdjoint.CovariantTensor E 1) =>
          originalActualOffAxisCoverTensor E J C 1 H)) →
    ∃ jets : Word₄ → Lp (FullRead 1) 2 (flat₄ W),
      OrderedWeakJets W k jets ∧
      ((fun z => jets [] z) =ᵐ[flat₄ W] fun z => fullTensorCoefficients 1 (T H z)) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro P
  let _ : MeasurableSpace P := borel _
  let _ : BorelSpace P := ⟨rfl⟩
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ g A₀ D₀ k X x hG hν u H hphys W c T hW hc hwindow
  have hread :
      ∃ R : Word₄ → X →L[ℝ] Lp (FullRead 1) 2 (flat₄ W),
        (∀ y : X, OrderedWeakJets W k (fun l => R l y)) ∧
        ∀ (u : S.Configuration) (H : ASDAdjoint.CovariantTensor E 1),
          ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) u H →
          (fun z => R [] (x u) z) =ᵐ[flat₄ W] fun z => fullTensorCoefficients 1 (T H z) := by
    rcases hwindow with ⟨a, _, hs, hT⟩ | ⟨s, q, hs, hq, hT⟩
    · obtain ⟨R, _, _, hw, hz, _⟩ :=
        the_original_ordinary_tensor_and_all_smooth_core_jets_use_one_bounded_family_of_unscaled_ordered_reads
          S hG a W ∅ 0 hW hc hs isCompact_empty (empty_subset W)
      rw [hT]
      exact ⟨R, hw, hz⟩
    · obtain ⟨R, _, _, hw, hz, _⟩ :=
        the_original_full_cover_tensor_and_all_smooth_core_jets_use_one_bounded_family_of_unscaled_ordered_reads
          S hG hν s W ∅ 0 q hW hc hs isCompact_empty (empty_subset W) hq
      rw [hT]
      exact ⟨R, hw, hz⟩
  obtain ⟨R, hw, hz⟩ := hread
  exact ⟨fun l => R l (x u), hw (x u), hz u H hphys⟩

/- For the identity linear part, both the chart preimage and the
   multilinear read simplify literally. Keep the domain equality separate
   from the dependent L² types so the measure changes only once. -/
private theorem translated_domain (c : V) (r : ℝ) :
    (fun z => c + (ContinuousLinearEquiv.refl ℝ V) z) ⁻¹' Metric.ball c r =
      Metric.ball (0 : V) r := by
  apply Set.ext
  intro z
  change dist (c + z) c < r ↔ dist z (0 : V) < r
  have hd : dist (c + z) c = dist z (0 : V) := by
    have hd₀ : dist (c + z) (c + (0 : V)) = dist z (0 : V) := dist_add_left _ _ _
    simpa only [add_zero] using hd₀
  rw [hd]

private theorem literal_identity_slots (T : Form₄) :
    T.compContinuousLinearMap
        (fun _ => (ContinuousLinearEquiv.refl ℝ V).toContinuousLinearMap) = T := by
  apply ContinuousMultilinearMap.ext
  intro v
  rfl

/- The affine read moves ordered weak tests and their zero word together.
   Its pull on L² is used only at the given family, so no choice of a
   pointwise representative is made for the transformed nonempty words. -/
private theorem translated_physical_words (c : V) (r : ℝ) (k : ℕ) (T : V → Form₄)
    (u : Word₄ → Lp (FullRead 1) 2 (flat₄ (Metric.ball c r)))
    (hw : OrderedWeakJets (Metric.ball c r) k u)
    (hz : (fun z => u [] z) =ᵐ[flat₄ (Metric.ball c r)]
      fun z => fullTensorCoefficients 1 (T z)) :
    let O := Metric.ball (0 : V) r
    ∃ v : Word₄ → Lp (FullRead 1) 2 (flat₄ O),
      OrderedWeakJets O k v ∧
      ((fun z => v [] z) =ᵐ[flat₄ O] fun z => fullTensorCoefficients 1 (T (c + z))) := by
  intro O
  let W := Metric.ball c r
  let L := ContinuousLinearEquiv.refl ℝ V
  let D := (fun z => c + L z) ⁻¹' W
  have hD : D = O := translated_domain c r
  obtain ⟨P, hp, hall⟩ :=
    same_actual_affine_normalization_reads_all_ordered_tensor_jets 1 c L W Metric.isOpen_ball
  let A := (affineTensorSlotRead 1 L.toContinuousLinearMap).compLpL 2 (flat₄ D)
  let coeff (l : Word₄) (a : Fin l.length → Fin 4) :=
    ∏ j : Fin l.length, (L (EuclideanSpace.single (l.get j) (1 : ℝ))).ofLp (a j)
  let v : Word₄ → Lp (FullRead 1) 2 (flat₄ D) := fun l =>
    A (∑ a : Fin l.length → Fin 4, coeff l a • P (u (List.ofFn a)))
  have hv : OrderedWeakJets D k v := (hall k u hw).1
  have he : v [] = A (P (u [])) := (hall k u hw).2
  have hval : (fun z => v [] z) =ᵐ[flat₄ D]
      fun z => fullTensorCoefficients 1 (T (c + z)) := by
    rw [he]
    have ha := same_affine_completed_read_has_all_literal_tensor_slots 1 c L W
      (u []) _ (hp _) T hz
    refine ha.trans (Filter.Eventually.of_forall ?_)
    intro z
    exact congrArg (fullTensorCoefficients 1) (literal_identity_slots (T (c + z)))
  rw [← hD]
  exact ⟨v, hv, hval⟩

/- Restrict the weak identities to the required word lengths after the
   constant isometry. No truncation of the underlying L² representatives
   is needed, and in particular the empty word keeps its physical value. -/
private theorem permute_and_restrict_orders
    (O : Set V) (k j : ℕ) (hj : j ≤ k)
    (u : Word₄ → Lp (FullRead 1) 2 (flat₄ O)) (hw : OrderedWeakJets O k u)
    (F : V → FullRead 1) (hz : (fun z => u [] z) =ᵐ[flat₄ O] F) :
    let σ := oneReadTwelve color_dimension
    ∃ v : Word₄ → Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 (flat₄ O),
      OrderedWeakJets O j v ∧
      ((fun z => v [] z) =ᵐ[flat₄ O] fun z => σ (F z)) := by
  intro σ
  let A := σ.toContinuousLinearEquiv.toContinuousLinearMap
  let v := fun l => A.compLpL 2 (flat₄ O) (u l)
  have hv : OrderedWeakJets O k v :=
    same_fixed_linear_read_preserves_every_actual_ordered_weak_jet A O k u hw
  have he : (fun z => v [] z) =ᵐ[flat₄ O] fun z => A (u [] z) :=
    same_fixed_linear_read_keeps_the_literal_zero_word A O u
  refine ⟨v, ?_, he.trans ?_⟩
  · intro word i hlen
    exact hv word i (lt_of_lt_of_le hlen hj)
  · filter_upwards [hz] with z h
    exact congrArg (fun b => A b) h

/-- The chart, radius and physical tensor are fixed before the requested
order. Only the Sobolev element and its order change with the request. -/
theorem the_same_ordinary_or_full_cover_window_reads_every_physical_order :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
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
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    S.GeometryConditions → 0 < ν →
    ∀ m : ℕ, 4 ≤ m → ∀ H : ASDAdjoint.CovariantTensor E 1,
    (∀ k : ℕ, m ≤ k →
      ∃ x : ASDDomains.Sobolev E J S.atlas g μ A₀ D₀ 1 k,
        ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) x H) →
    ∀ t : ℝ, 0 < t → ∀ (c : V)
      (T : ASDAdjoint.CovariantTensor E 1 → V → Form₄),
    let W := Metric.ball c (3 * t)
    ((∃ a : P,
        let χ := extChartAt (𝓡 4) a
        let θ := fun z : V => χ a + z
        let U := AdjointTensorChartReadout.chartDomain E J a
        c = 0 ∧ closure W ⊆ θ ⁻¹' U ∧
        T = fun (H : ASDAdjoint.CovariantTensor E 1) (z : V) =>
          (continuousMultilinearCurryFin1 ℝ V ASDAdjoint.AdjointModel).symm
            (anchoredHomRead ASDAdjoint.AdjointModel a H (θ z))) ∨
      (∃ (s : Completion.Surface disk) (q : V → P),
        let C := S.atlas.charts s
        let U := ASDGeometry.uniformizingSource G ν C.chart
        let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart
        closure W ⊆ U ∧
        (∀ᵐ z ∂flat₄ W, ∃ h : z ∈ Off, q z = ASDAdjoint.coverPoint ν C.chart ⟨z,h⟩) ∧
        T = fun (H : ASDAdjoint.CovariantTensor E 1) =>
          originalActualOffAxisCoverTensor E J C 1 H)) →
    let O := Metric.ball (0 : V) (3 * t)
    let σ := oneReadTwelve color_dimension
    let Y := fun z => σ (fullTensorCoefficients 1 (T H (c + z)))
    ∀ n : ℕ, ∃ jets : List (Fin 4) → Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 (flat₄ O),
      OrderedWeakJets O (n + 1) jets ∧ ((fun z => jets [] z) =ᵐ[flat₄ O] Y) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro P
  let _ : MeasurableSpace P := borel _
  let _ : BorelSpace P := ⟨rfl⟩
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ g A₀ D₀ hG hν m hm H horders t _ht c T W hwindow O σ Y n
  let k := m + n + 1
  have hmk : m ≤ k := Nat.le_trans (Nat.le_add_right m n) (Nat.le_succ _)
  have hnk : n + 1 ≤ k := Nat.succ_le_succ (Nat.le_add_left n m)
  obtain ⟨x, hx⟩ := horders k hmk
  let U : ASDSetup.Raw.{u} disk ν omega := { S with order := k + 1 }
  have horder : 4 ≤ U.order := (hm.trans hmk).trans (Nat.le_succ k)
  have hu : U.GeometryConditions :=
    ⟨horder, hG.metric, hG.volume, hG.ambient_smooth,
      hG.ambient_su2, hG.parallelReduction, hG.angular,
      hG.normalReference, hG.ends, hG.atlasReduction, hG.coverConnection⟩
  let y : U.Configuration := x
  have hy : ASDDomains.PhysicalRealization E J U.atlas g μ A₀ D₀
      1 (U.order - 1) (fun _ => 1) y H := hx
  have hW : IsOpen W := Metric.isOpen_ball
  have hc : IsCompact (closure W) :=
    (isCompact_closedBall c (3 * t)).of_isClosed_subset
      isClosed_closure Metric.closure_ball_subset_closedBall
  obtain ⟨u, hw, hz⟩ :=
    physical_words_in_chart U hu hν y H hy W c T hW hc hwindow
  obtain ⟨v, hv, he⟩ :=
    translated_physical_words c (3 * t) k (T H) u hw hz
  exact permute_and_restrict_orders O k (n + 1) hnk v hv
    (fun z => fullTensorCoefficients 1 (T H (c + z))) he

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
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
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    S.GeometryConditions → 0 < ν →
    ∀ m : ℕ, 4 ≤ m → ∀ H : ASDAdjoint.CovariantTensor E 1,
    (∀ k : ℕ, m ≤ k →
      ∃ x : ASDDomains.Sobolev E J S.atlas g μ A₀ D₀ 1 k,
        ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) x H) →
    ∀ t : ℝ, 0 < t → ∀ (c : V)
      (T : ASDAdjoint.CovariantTensor E 1 → V → Form₄),
    let W := Metric.ball c (3 * t)
    ((∃ a : P,
        let χ := extChartAt (𝓡 4) a
        let θ := fun z : V => χ a + z
        let U := AdjointTensorChartReadout.chartDomain E J a
        c = 0 ∧ closure W ⊆ θ ⁻¹' U ∧
        T = fun (H : ASDAdjoint.CovariantTensor E 1) (z : V) =>
          (continuousMultilinearCurryFin1 ℝ V ASDAdjoint.AdjointModel).symm
            (anchoredHomRead ASDAdjoint.AdjointModel a H (θ z))) ∨
      (∃ (s : Completion.Surface disk) (q : V → P),
        let C := S.atlas.charts s
        let U := ASDGeometry.uniformizingSource G ν C.chart
        let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart
        closure W ⊆ U ∧
        (∀ᵐ z ∂flat₄ W, ∃ h : z ∈ Off, q z = ASDAdjoint.coverPoint ν C.chart ⟨z,h⟩) ∧
        T = fun (H : ASDAdjoint.CovariantTensor E 1) =>
          originalActualOffAxisCoverTensor E J C 1 H)) →
    let O := Metric.ball (0 : V) (3 * t)
    let σ := oneReadTwelve color_dimension
    let Y := fun z => σ (fullTensorCoefficients 1 (T H (c + z)))
    ∀ n : ℕ, ∃ jets : List (Fin 4) → Lp (EuclideanSpace ℝ (Fin 3 × Fin 4)) 2 (flat₄ O),
      OrderedWeakJets O (n + 1) jets ∧ ((fun z => jets [] z) =ᵐ[flat₄ O] Y) := the_same_ordinary_or_full_cover_window_reads_every_physical_order.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameOrdinaryOrFullCoverWindowReadsEveryPhysicalOrder
