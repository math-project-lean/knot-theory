import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothReadOnTheSameOrdinaryOrFullCoverWindow
import KnotHolonomy.ProofExecution20261113.OriginalEverySmoothAxisGermRestoresTheSameNativeTensorAndItsDeckAction
import KnotHolonomy.ProofExecution20261113.OriginalTheLiteralZeroSlotHasItsTwelveSquareIntegrableAxisCoordinates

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
local notation "V" => EuclideanSpace ℝ (Fin 4)
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates (oneReadTwelve)
open OriginalASDRegularSourcePRO002HigherFullAxisAffineTensorSlots (fullTensorCoefficients)
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDMeasuredPRO002CompactSmoothNativeReturn
open OriginalASDMeasuredPRO002JetMeasurabilityAndDensity
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalOneSmoothReadOnTheSameOrdinaryOrFullCoverWindow
open OriginalEverySmoothAxisGermRestoresTheSameNativeTensorAndItsDeckAction
open private actual_off_axis_source_iff actual_normal_projection_coordinates from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
open private body_smooth read_body from
  KnotHolonomy.ProofExecution20261113.OriginalTheLiteralZeroSlotHasItsTwelveSquareIntegrableAxisCoordinates

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSmoothPhysicalTensorReturnsAtEveryPointOfTheAxis

universe u

/-- The exceptional set in the cover is the kernel of the actual normal
projection. In particular no measure comparison on the base is needed. -/
private theorem almost_every_normal_is_nonzero :
    ∀ᵐ z ∂(volume : Measure V), ASDGeometry.normalProjection z ≠ 0 := by
  let N := ASDGeometry.normalProjection.toLinearMap.ker
  have hproper : N ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single (2 : Fin 4) (1 : ℝ) ∈ N := by
      rw [htop]
      exact Submodule.mem_top
    have hz := LinearMap.mem_ker.mp hmem
    change ASDGeometry.normalProjection (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) = 0 at hz
    rw [OriginalASDLinearizationToNativeFredholm.actual_normal_projection_coordinates] at hz
    have h₀ := congrFun (congrArg WithLp.ofLp hz) (0 : Fin 2)
    simp at h₀
  have hnull : volume (N : Set V) = 0 :=
    Measure.addHaar_submodule volume N hproper
  filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz
  exact fun he => hz (show z ∈ N from he)

/-- Make the cover point total using the supplied point only on the
complement of the genuine domain. On the chosen ball the exceptional
branch has zero flat measure. -/
private theorem total_read_on_ball
    {P : Type u} (q₀ : P) (U Off : Set V)
    (hoff : ∀ z, z ∈ Off ↔ z ∈ U ∧ ASDGeometry.normalProjection z ≠ 0)
    (p : Off → P) (c : V) (hc : c ∈ U) (hU : IsOpen U) :
    ∃ t : ℝ, 0 < t ∧
      let W := Metric.ball c (3 * t)
      closure W ⊆ U ∧
      ∃ q : V → P, ∀ᵐ z ∂(volume : Measure V).restrict W,
        ∃ h : z ∈ Off, q z = p ⟨z, h⟩ := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU c hc
  let t := r / 4
  have ht : 0 < t := div_pos hr (by norm_num)
  have htr : 3 * t < r := by
    dsimp [t]
    linarith
  refine ⟨t, ht, ?_⟩
  intro W
  have hcl : closure W ⊆ U :=
    Metric.closure_ball_subset_closedBall.trans
      ((Metric.closedBall_subset_ball htr).trans hsub)
  let q := fun z : V => if h : z ∈ Off then p ⟨z, h⟩ else q₀
  refine ⟨hcl, q, ?_⟩
  have hW : MeasurableSet W := Metric.isOpen_ball.measurableSet
  have hn : ∀ᵐ z ∂(volume : Measure V).restrict W,
      ASDGeometry.normalProjection z ≠ 0 :=
    ae_restrict_of_ae almost_every_normal_is_nonzero
  filter_upwards [ae_restrict_mem hW, hn] with z hz hnormal
  have hoffz := (hoff z).mpr ⟨hcl (subset_closure hz), hnormal⟩
  exact ⟨hoffz, by simp [q, hoffz]⟩

/-- The chart theorem restores the tangent slot after a change of
variables. For translations the linear part acts identically. -/
private theorem identity_slot (b : CoverOneTensor) :
    b.compContinuousLinearMap
      (fun _ : Fin 1 => (ContinuousLinearEquiv.refl ℝ V).toContinuousLinearMap) = b := by
  apply ContinuousMultilinearMap.ext
  intro v
  rfl

/-- A smooth read on a ball agrees everywhere on its open regular
part with any continuous version there. Both measures are restrictions
of the same four-dimensional volume in centered coordinates. -/
private theorem restrict_smooth_read
    (D A : Set V) (hD : IsOpen D) (hA : IsOpen A)
    (f Y u : V → BodyValue)
    (hf : ContDiffOn ℝ ∞ f D)
    (hu : ContinuousOn u A)
    (hae : f =ᵐ[(volume : Measure V).restrict D] Y)
    (hYu : Set.EqOn Y u A) :
    Set.EqOn f u (D ∩ A) := by
  have hsub : D ∩ A ⊆ D := inter_subset_left
  have hreg : D ∩ A ⊆ A := inter_subset_right
  have hopen : IsOpen (D ∩ A) := hD.inter hA
  have hsmall : f =ᵐ[(volume : Measure V).restrict (D ∩ A)] Y :=
    ae_restrict_of_ae_restrict_of_subset hsub hae
  have heq : f =ᵐ[(volume : Measure V).restrict (D ∩ A)] u := by
    filter_upwards [ae_restrict_mem hopen.measurableSet, hsmall] with x hx he
    exact he.trans (hYu (hreg hx))
  exact Measure.eqOn_open_of_ae_eq heq hopen
    (hf.continuousOn.mono hsub) (hu.mono hreg)

/-- Identification of the full one-form read on a translated patch.
The field β is the one from the physical window theorem and θ is the
raw field used for native descent. The two need only agree off the axis. -/
private theorem translated_regular_read
    (Off : Set V) (θ β : V → CoverOneTensor)
    (hθ : ContDiffOn ℝ ∞ θ Off)
    (hread : Set.EqOn θ β Off) (c : V) :
    let L := ContinuousLinearEquiv.refl ℝ V
    let coord := fun x : V => c + L x
    let A := coord ⁻¹' Off
    let u := fun x : V => tensorBodyRead
      ((θ (coord x)).compContinuousLinearMap (fun _ : Fin 1 => L.toContinuousLinearMap))
    let Y := fun x : V => oneReadTwelve color_dimension
      (fullTensorCoefficients 1 (β (c + x)))
    ContinuousOn u A ∧ Set.EqOn Y u A := by
  intro L coord A u Y
  refine ⟨(body_smooth Off θ hθ c L).continuousOn, ?_⟩
  intro x hx
  have hpoint : θ (c + x) = β (c + x) := hread (show c + x ∈ Off from hx)
  change oneReadTwelve color_dimension (fullTensorCoefficients 1 (β (c + x))) =
    tensorBodyRead ((θ (c + x)).compContinuousLinearMap
      (fun _ : Fin 1 => (ContinuousLinearEquiv.refl ℝ V).toContinuousLinearMap))
  rw [identity_slot, hpoint, read_body]

/-- The centered representative supplies the entire germ expected by
the descent theorem, with no regularity assumed on the removed set. -/
private theorem germ_from_centered_read
    (Off : Set V) (hOff : IsOpen Off)
    (θ β : V → CoverOneTensor)
    (hθ : ContDiffOn ℝ ∞ θ Off)
    (hread : Set.EqOn θ β Off)
    (c : V) (s : ℝ) (hs : 0 < s) (f : V → BodyValue)
    (hae : f =ᵐ[(volume : Measure V).restrict (Metric.ball (0 : V) s)]
      fun z => oneReadTwelve color_dimension (fullTensorCoefficients 1 (β (c + z))))
    (hf : ContDiffOn ℝ ∞ f (Metric.ball (0 : V) s)) :
    ∃ (L : V ≃L[ℝ] V) (t : ℝ), 0 < t ∧
      let coord := fun x : V => c + L x
      let O := Metric.ball (0 : V) t
      let u := fun x : V => tensorBodyRead
        ((θ (coord x)).compContinuousLinearMap (fun _ : Fin 1 => L.toContinuousLinearMap))
      ∃ g : V → BodyValue, ContDiffOn ℝ ∞ g O ∧ Set.EqOn g u (O ∩ coord ⁻¹' Off) := by
  let L := ContinuousLinearEquiv.refl ℝ V
  refine ⟨L, s, hs, ?_⟩
  intro coord O u
  refine ⟨f, hf, ?_⟩
  let A := coord ⁻¹' Off
  have hc : Continuous coord := continuous_const.add L.continuous
  have hA : IsOpen A := hOff.preimage hc
  let Y := fun z : V => oneReadTwelve color_dimension
    (fullTensorCoefficients 1 (β (c + z)))
  have hregular : ContinuousOn u A ∧ Set.EqOn Y u A :=
    translated_regular_read Off θ β hθ hread c
  exact restrict_smooth_read O A Metric.isOpen_ball hA f Y u hf hregular.1 hae hregular.2

/-- At each point of each original chart the same tensor H is read at
all orders, although its Sobolev representatives may depend on the order.
The local smooth representative is identified on the regular part before
the chart theorem glues it and recovers the original deck action. -/
theorem one_smooth_physical_tensor_returns_at_every_point_of_the_axis :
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
    ∀ _q₀ : P,
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel H →
    ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 H := by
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
  intro μ g A₀ D₀ hGeom hν m hm H horders q₀ hH s
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  let θ := actualOriginalNativeTensorRawCoverRead E C 1 H
  let T := fun B : ASDAdjoint.CovariantTensor E 1 =>
    originalActualOffAxisCoverTensor E J C 1 B
  have hθ : ContDiffOn ℝ ∞ θ Off :=
    same_smooth_native_tensor_has_its_smooth_original_raw_cover_read
      S hν.ne' s 1 H hH
  have hbody : ContDiffOn ℝ ∞ (fun z => tensorBodyRead (θ z)) Off := by
    have hzero := body_smooth Off θ hθ 0 (ContinuousLinearEquiv.refl ℝ V)
    have hsub : Off ⊆ (fun z : V => (0 : V) + ContinuousLinearEquiv.refl ℝ V z) ⁻¹' Off := by
      intro z hz
      change (0 : V) + z ∈ Off
      rw [zero_add]
      exact hz
    refine (hzero.mono hsub).congr ?_
    intro z _hz
    change tensorBodyRead (θ z) =
      tensorBodyRead ((θ ((0 : V) + z)).compContinuousLinearMap
        (fun _ : Fin 1 => (ContinuousLinearEquiv.refl ℝ V).toContinuousLinearMap))
    rw [identity_slot, zero_add]
  have hread : Set.EqOn θ (T H) Off := by
    intro z hz
    apply ContinuousMultilinearMap.ext
    intro v
    change actualOriginalNativeTensorRawCoverRead E C 1 H z v =
      originalActualOffAxisCoverTensor E J C 1 H z v
    rw [actual_original_native_tensor_raw_cover_read_apply E C 1 H ⟨z, hz⟩ v,
      original_actual_off_axis_cover_tensor_full_value E J C 1 H ⟨z, hz⟩ v]
  have hU : IsOpen U := C.uniformizing_open
  have hOff : IsOpen Off := C.offAxis_open
  have hoff : ∀ z, z ∈ Off ↔ z ∈ U ∧ ASDGeometry.normalProjection z ≠ 0 :=
    actual_off_axis_source_iff (ν := ν) C.chart
  refine every_smooth_axis_germ_restores_the_same_native_tensor_and_its_deck_action
    S s H hbody ?_
  intro c hc _haxis
  let p : Off → P := ASDAdjoint.coverPoint ν C.chart
  obtain ⟨t, ht, hball⟩ := total_read_on_ball q₀ U Off hoff p c hc hU
  let W := Metric.ball c (3 * t)
  have hdata : closure W ⊆ U ∧
      ∃ q : V → P, ∀ᵐ z ∂(volume : Measure V).restrict W,
        ∃ h : z ∈ Off, q z = ASDAdjoint.coverPoint ν C.chart ⟨z, h⟩ :=
    hball
  obtain ⟨hcl, q, hq⟩ := hdata
  have hwindow := one_smooth_read_on_the_same_ordinary_or_full_cover_window
    S hGeom hν m hm H horders t ht c T
    (Or.inr ⟨s, q, hcl, hq, rfl⟩)
  obtain ⟨ρ, hρ, _hρt, hlocal⟩ := hwindow
  let D := Metric.ball (0 : V) ρ
  let Y := fun z : V => oneReadTwelve color_dimension
    (fullTensorCoefficients 1 (T H (c + z)))
  have hex : ∃ f : V → BodyValue,
      (f =ᵐ[(volume : Measure V).restrict D] Y) ∧ ContDiffOn ℝ ∞ f D := by
    obtain ⟨f, hae, hf, _hunique⟩ := hlocal
    exact ⟨f, hae, hf⟩
  obtain ⟨f, hae, hf⟩ := hex
  exact germ_from_centered_read Off hOff θ (T H) hθ hread c ρ hρ f hae hf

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
    ∀ _q₀ : P,
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel H →
    ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 H := one_smooth_physical_tensor_returns_at_every_point_of_the_axis.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneSmoothPhysicalTensorReturnsAtEveryPointOfTheAxis
