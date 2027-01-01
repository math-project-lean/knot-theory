import K036IncomingHom
import K036OutgoingHom
import KnotHolonomy.ProofExecution20261113.OriginalSixColourReadingsAreControlledByTargetEnergy
import SilentPhysicalNatural036
import KnotHolonomy.ProofExecution20261113.OriginalNativeWedgeTestDecaysWithItsSquaredDefect
import KnotHolonomy.ProofExecution20261113.OriginalCompactSelectionTransportsThreePhysicalReadings
import ChartOrtho036
import KnotHolonomy.ProofExecution20261113.OriginalNativeSmoothIntersectionAndDefectAreIntegrable
import KnotHolonomy.ProofExecution20261113.OriginalNativePureTargetReadsThePositiveProjectionOfEverySmoothForm
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactChannelStokesForActualMeasure
import SurfaceRegion036
import CokerTesting036
import OriginalCycles036
import SurfacePoint036
import SilentSourceParallel036
import FlatActualModelRow036
import KnotHolonomy.ProofExecution20261113.OriginalFilledSequencesHaveCommonFrameReadings
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalFrameWithSupportFromTimeTwo

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 300000

open Set Filter Topology MeasureTheory Function
open scoped Topology ContDiff RealInnerProductSpace
open Knot036.Chart Knot036.Trivial Knot036.Clear Knot036.Coh
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness P043NativeChannelCores
open NativeFiniteJets NativeTargetJets NativeInvariantSmoothing NativeExteriorJets
open I13OriginalNormalizedConjugation KnotHolonomy.P007I13.GaugeTrace GG29Construction
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapShrunkCover
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open SourceActualTwoCapSmooth001 SourceActualCapAttachment SourceOpenCollarGluing SourceActualTwoCapDivisor001
open Geometry.GG06 Geometry.GG06.Rescue809 OriginalFrame809 NormalizedFamily809

open Manifold KnotHolonomy.Unknotting.KnotType
open scoped Manifold
open KnotHolonomy.Dots.Development.SingularAnalysis

open OX07 SC24 SC22R1 SC25 Knot036.Forms Knot036.Pairing
open Geometry.GG41Original
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore

attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace

open GG08Reentry1029 GG08Reentry1032

open scoped InnerProductSpace
open P053N12OriginalChannelDifferential P039OriginalChannelDensity P043ChannelMeasureTransport

namespace KnotHolonomy.ProofExecution20261113.OriginalIntersectionWithIntegrableMajorant

universe u

/- At and beyond time two the strict cutoff holds on a neighbourhood
   in the inverse chart. This uses only continuity of the attached time. -/
private theorem lateChartWindow
    (x : TargetSpectralPoint)
    (d : SourceWorkingDisk x)
    (G : Completion.Geometry d.disk)
    (q : ASDGeometry.Complement G)
    (ht : 2 ≤ actualAttachedTime d.disk q.val) :
    letI := G.ambientCharts
    let P := ASDGeometry.Complement G
    let c := chartAt (Model 4) q
    let t : P → ℝ := fun y => actualAttachedTime d.disk y.val
    7 / 4 < t q ∧ ∀ᶠ z in 𝓝 (c q), 7 / 4 < t (c.symm z) := by
  intro P c t
  let := G.ambientCharts
  have hq : 7 / 4 < t q :=
    lt_of_lt_of_le (by norm_num : (7 : ℝ) / 4 < 2) ht
  have hcont : Continuous t :=
    (actualAttachedTime_continuous d.disk).comp
      (continuous_subtype_val : Continuous (fun y : P => y.val))
  have hsrc : q ∈ c.source :=
    ChartedSpace.mem_chart_source q
  have htar : c q ∈ c.target :=
    c.map_source hsrc
  have hinv : Tendsto c.symm (𝓝 (c q)) (𝓝 q) := by
    have h : Tendsto c.symm (𝓝 (c q)) (𝓝 (c.symm (c q))) :=
      c.symm.continuousAt htar
    rw [c.left_inv hsrc] at h
    exact h
  have hlimit : Tendsto (t ∘ c.symm) (𝓝 (c q)) (𝓝 (t q)) :=
    (hcont.tendsto q).comp hinv
  exact ⟨hq, hlimit.eventually (Ioi_mem_nhds hq)⟩

/- The inverse chart used in nativeCoordinate is the inverse extended
   chart. For the model with corners 𝓡 4 it has the same values as
   the inverse chart above. The value of its derivative need not be
   controlled, since the form to be composed with it is zero. -/
private theorem nativeZeroGerm
    {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    (A : ∀ y : P, TangentSpace (𝓡 4) y [⋀^Fin 2]→L[ℝ] ℝ)
    (q : P)
    (hA : let c := chartAt (Model 4) q
          ∀ᶠ z in 𝓝 (c q), A (c.symm z) = 0) :
    let α : SC01.PointForms (M := P) (𝓡 4) 2 :=
      fun y => Complex.ofRealCLM.compContinuousAlternatingMap (A y)
    let c := chartAt (Model 4) q
    let a₀ := SC01.nativeCoordinate (𝓡 4) 2 α q
    a₀ =ᶠ[𝓝 (c q)] fun _ => 0 := by
  intro α c b
  filter_upwards [hA] with z hz
  let e := extChartAt (𝓡 4) q
  have hval : A (e.symm z) = 0 := hz
  have hα : α (e.symm z) = 0 := by
    change Complex.ofRealCLM.compContinuousAlternatingMap (A (e.symm z)) = 0
    rw [hval]
    apply ContinuousAlternatingMap.ext
    intro v
    exact map_zero Complex.ofRealCLM
  change SC01.nativeCoordinate (𝓡 4) 2 α q z = 0
  unfold SC01.nativeCoordinate
  dsimp only
  rw [show α ((extChartAt (𝓡 4) q).symm z) = 0 from hα]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

/- Equality with a zero germ gives equality of exterior derivatives.
   In particular no smoothness at the cutoff level is used. -/
private theorem exteriorReadingOfZeroGerm
    (b : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ)
    (z : Model 4)
    (hb : b =ᶠ[𝓝 z] fun _ => 0)
    (U : Fin 4 → Model 4) :
    (∑ a : Fin 4, ‖extDeriv b z (a.removeNth U)‖ ^ 2) = 0 := by
  have hd : extDeriv b z = 0 := by
    rw [hb.extDeriv_eq]
    let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM
      (n := 2) ℝ (Model 4) ℂ
    change L (fderiv ℝ
      (fun _ : Model 4 => (0 : Model 4 [⋀^Fin 2]→L[ℝ] ℂ)) z) = 0
    rw [fderiv_fun_const]
    exact map_zero L
  refine Finset.sum_eq_zero ?_
  intro a _
  rw [hd]
  change ‖(0 : ℂ)‖ ^ 2 = 0
  rw [norm_zero, zero_pow (by decide : 2 ≠ 0)]

/- The real six-component reading of a zero two-form vanishes in
   every frame, including a frame specified only at the centre. -/
private theorem realReadingOfZero
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (A : V [⋀^Fin 2]→L[ℝ] ℝ)
    (hA : A = 0)
    (E : Fin 4 → V) :
    (WithLp.toLp 2
      (fun j => A ![E (pairFirst j), E (pairSecond j)]) :
        EuclideanSpace ℝ (Fin 6)) = 0 := by
  subst A
  rfl

/- On the closed tail both the readings and the native exterior error vanish. -/
private theorem readingsOnClosedTail :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega),
    letI := S.completion.ambientCharts
    let P := ASDGeometry.Complement S.completion
    ∀ β : ℕ → (∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
    (∀ m (q : P), 7 / 4 < actualAttachedTime d.disk q.val → β m q = 0) →
    ∀ E : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q,
    let u := fun (m : ℕ) (q : P) =>
      (WithLp.toLp 2 (fun j => β m q ![E q (pairFirst j), E q (pairSecond j)]) :
        EuclideanSpace ℝ (Fin 6))
    let err := fun (m : ℕ) (q : P) =>
      let α : SC01.PointForms (M := P) (𝓡 4) 2 :=
        fun p => Complex.ofRealCLM.compContinuousAlternatingMap (β m p)
      let c := chartAt (Model 4) q
      let a₀ := SC01.nativeCoordinate (𝓡 4) 2 α q
      let U := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E q j) : Model 4)
      ∑ a : Fin 4, ‖extDeriv a₀ (c q) (a.removeNth U)‖ ^ 2
    ∀ q : P, 2 ≤ actualAttachedTime d.disk q.val →
      (∀ m, u m q = 0) ∧ ∀ m, err m q = 0 := by
  intro x d n _ S P β hβ E u err q ht
  let := S.completion.ambientCharts
  let c := chartAt (Model 4) q
  let t : P → ℝ := fun y => actualAttachedTime d.disk y.val
  have hwindow : 7 / 4 < t q ∧ ∀ᶠ z in 𝓝 (c q), 7 / 4 < t (c.symm z) :=
    lateChartWindow x d S.completion q ht
  have hu (m : ℕ) : u m q = 0 :=
    realReadingOfZero (β m q) (hβ m q hwindow.1) (E q)
  refine ⟨hu, ?_⟩
  intro m
  have hsource : ∀ᶠ z in 𝓝 (c q), β m (c.symm z) = 0 := by
    filter_upwards [hwindow.2] with z hz
    exact hβ m (c.symm z) hz
  let α : SC01.PointForms (M := P) (𝓡 4) 2 :=
    fun y => Complex.ofRealCLM.compContinuousAlternatingMap (β m y)
  let a := SC01.nativeCoordinate (𝓡 4) 2 α q
  let U := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E q j) : Model 4)
  have hgerm : a =ᶠ[𝓝 (c q)] fun _ => 0 :=
    nativeZeroGerm (β m) q hsource
  exact exteriorReadingOfZeroGerm a (c q) hgerm U

/- A point used in the filled construction is chosen only after
   excluding an empty complement. On an empty complement the given
   intersection integrals are already identically zero. -/
private theorem emptyIntersection
    {P : Type*} [MeasurableSpace P]
    (ν : Measure P)
    (h : ¬ Nonempty P)
    (F : ℕ → P → ℝ)
    (I : ℝ)
    (hI : Tendsto (fun m => ∫ q, F m q ∂ν) atTop (𝓝 I)) :
    I ≤ 0 := by
  have hzero (m : ℕ) : F m = fun _ => 0 := by
    funext q
    exact (h ⟨q⟩).elim
  have hseq : (fun m => ∫ q, F m q ∂ν) = fun _ => 0 := by
    funext m
    rw [hzero m]
    exact integral_zero P ℝ
  rw [hseq] at hI
  exact (tendsto_nhds_unique hI tendsto_const_nhds).le

/- The same frame must be used for both slots of a difference.
   First fix the representative over q and the chart point, then use
   its witness twice. There is no need to choose frames measurably
   or to interchange an almost-everywhere statement with a quantifier
   over chart representatives. -/
private theorem twoIndicesOfCommonFrame
    {P X Y R C Z : Type*} [MeasurableSpace P]
    (ν : Measure P)
    (v : P → Y)
    (g : R → Y)
    (inc : R → X)
    (dom : C → Set Z)
    (proj : C → Z → X)
    (gram : C → Z → (Fin 4 → Model 4) → Prop)
    (oriented : C → Z → (Fin 4 → Model 4) → Prop)
    (value : ℕ → C → Z → (Fin 4 → Model 4) → EuclideanSpace ℝ (Fin 6))
    (error : ℕ → C → Z → (Fin 4 → Model 4) → ℝ)
    (u : ℕ → P → EuclideanSpace ℝ (Fin 6))
    (err D : ℕ → P → ℝ)
    (hbound : ∀ m q, err m q ≤ D m q)
    (hall : ∀ q r, g r = v q →
      ∀ i z, z ∈ dom i → proj i z = inc r →
        ∃ f, gram i z f ∧ oriented i z f ∧
          ∀ m, value m i z f = u m q ∧ error m i z f ≤ err m q) :
    ∀ m k, ∀ᵐ q ∂ν, ∀ r, g r = v q →
      ∀ i z, z ∈ dom i → proj i z = inc r →
        ∃ f, gram i z f ∧ oriented i z f ∧
          value m i z f = u m q ∧
          value k i z f = u k q ∧
          error m i z f ≤ D m q := by
  intro m k
  refine Filter.Eventually.of_forall ?_
  intro q r hr i z hz he
  obtain ⟨f, hf, ho, hread⟩ := hall q r hr i z hz he
  exact ⟨f, hf, ho, (hread m).1, (hread k).1, (hread m).2.trans (hbound m q)⟩

/- Truncate only the comparison vector. On the discarded set both
   terms of the new difference vanish. This identity is pointwise. -/
private theorem restrictedDistance
    {P F : Type*} [NormedAddCommGroup F]
    (A : Set P)
    (v b : P → F)
    (hv : ∀ q, q ∉ A → v q = 0) :
    (fun q => ‖v q - A.indicator b q‖ ^ 2) =
      A.indicator (fun q => ‖v q - b q‖ ^ 2) := by
  funext q
  by_cases hq : q ∈ A
  · rw [indicator_of_mem hq, indicator_of_mem hq]
  · rw [indicator_of_notMem hq, indicator_of_notMem hq, hv q hq,
      sub_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]

/- No measurability assumption on the vector representative is needed.
   The scalar square is already integrable. -/
private theorem indicatorIntegralBounds
    {P : Type*} [MeasurableSpace P]
    (μ : Measure P)
    (A : Set P) (hA : MeasurableSet A)
    (D : P → ℝ)
    (hD : Integrable D μ)
    (hpos : ∀ q, 0 ≤ D q) :
    Integrable (A.indicator D) μ ∧
    0 ≤ (∫ q, A.indicator D q ∂μ) ∧
    (∫ q, A.indicator D q ∂μ) ≤ ∫ q, D q ∂μ := by
  have hi := hD.indicator hA
  refine ⟨hi, integral_nonneg ?_, integral_mono hi hD ?_⟩
  · intro q
    by_cases hq : q ∈ A
    · rw [indicator_of_mem hq]
      exact hpos q
    · rw [indicator_of_notMem hq]
      exact le_rfl
  · intro q
    by_cases hq : q ∈ A
    · rw [indicator_of_mem hq]
    · rw [indicator_of_notMem hq]
      exact hpos q

private theorem truncateComparison
    {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F]
    (μ : Measure P)
    (t : P → ℝ) (ht : Measurable t)
    (u : ℕ → P → F)
    (hu : ∀ m q, 2 ≤ t q → u m q = 0)
    (b : P → F)
    (hi : ∀ m, Integrable (fun q => ‖u m q - b q‖ ^ 2) μ)
    (hlim : Tendsto (fun m => ∫ q, ‖u m q - b q‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    let b' := {q | t q < 2}.indicator b
    (∀ q, 2 ≤ t q → b' q = 0) ∧
    (∀ m, Integrable (fun q => ‖u m q - b' q‖ ^ 2) μ) ∧
    Tendsto (fun m => ∫ q, ‖u m q - b' q‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  intro b'
  let A := {q | t q < 2}
  have hA : MeasurableSet A := measurableSet_lt ht measurable_const
  have heq (m : ℕ) :
      (fun q => ‖u m q - b' q‖ ^ 2) =
        A.indicator (fun q => ‖u m q - b q‖ ^ 2) :=
    restrictedDistance A (u m) b (fun q hq => hu m q (le_of_not_gt hq))
  have bounds (m : ℕ) :
      Integrable (fun q => ‖u m q - b' q‖ ^ 2) μ ∧
      0 ≤ (∫ q, ‖u m q - b' q‖ ^ 2 ∂μ) ∧
      (∫ q, ‖u m q - b' q‖ ^ 2 ∂μ) ≤ ∫ q, ‖u m q - b q‖ ^ 2 ∂μ := by
    rw [heq m]
    exact indicatorIntegralBounds μ A hA _ (hi m) (fun q => sq_nonneg _)
  refine ⟨?_, fun m => (bounds m).1, ?_⟩
  · intro q hq
    exact indicator_of_notMem (show q ∉ A from not_lt.mpr hq) b
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hlim (fun m => (bounds m).2.1) (fun m => (bounds m).2.2)


/- A.e. domination suffices even though the frame argument below
   uses a pointwise estimate. Repair the majorant on each exceptional
   set, then remove its tail. The repair has the same integral as D. -/
private theorem supportedMajorant
    {P : Type*} [MeasurableSpace P]
    (μ : Measure P)
    (t : P → ℝ) (ht : Measurable t)
    (err D : ℕ → P → ℝ)
    (hn : ∀ m q, 0 ≤ err m q)
    (hz : ∀ q, 2 ≤ t q → ∀ m, err m q = 0)
    (hb : ∀ m, ∀ᵐ q ∂μ, err m q ≤ D m q)
    (hi : ∀ m, Integrable (D m) μ)
    (h0 : Tendsto (fun m => ∫ q, D m q ∂μ) atTop (𝓝 0)) :
    let D' := fun m => {q | t q < 2}.indicator (fun q => max (err m q) (D m q))
    (∀ q, 2 ≤ t q → ∀ m, D' m q = 0) ∧
    (∀ m q, err m q ≤ D' m q) ∧
    (∀ m, Integrable (D' m) μ) ∧
    Tendsto (fun m => ∫ q, D' m q ∂μ) atTop (𝓝 0) := by
  intro D'
  let A := {q | t q < 2}
  let B := fun m q => max (err m q) (D m q)
  have hA : MeasurableSet A := measurableSet_lt ht measurable_const
  have heq (m : ℕ) : B m =ᵐ[μ] D m := by
    filter_upwards [hb m] with q hq
    exact max_eq_right hq
  have hBi (m : ℕ) : Integrable (B m) μ := (hi m).congr (heq m).symm
  have hBn (m : ℕ) (q : P) : 0 ≤ B m q := (hn m q).trans (le_max_left _ _)
  have hbounds (m : ℕ) :
      Integrable (D' m) μ ∧ 0 ≤ (∫ q, D' m q ∂μ) ∧
        (∫ q, D' m q ∂μ) ≤ ∫ q, D m q ∂μ := by
    rw [← integral_congr_ae (heq m)]
    exact indicatorIntegralBounds μ A hA (B m) (hBi m) (hBn m)
  have htail (q : P) (hq : 2 ≤ t q) (m : ℕ) : D' m q = 0 :=
    indicator_of_notMem (show q ∉ A from not_lt.mpr hq) (B m)
  refine ⟨htail, ?_, fun m => (hbounds m).1, ?_⟩
  · intro m q
    by_cases hq : t q < 2
    · change err m q ≤ A.indicator (B m) q
      rw [indicator_of_mem (show q ∈ A from hq)]
      exact le_max_left _ _
    · have hlate := le_of_not_gt hq
      rw [htail q hlate m, hz q hlate m]
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds h0 (fun m => (hbounds m).2.1) (fun m => (hbounds m).2.2)

set_option maxHeartbeats 7500000 in

theorem intersectionWithIntegrableMajorant :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ), 2 < n →
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    letI := S.completion.ambientCharts
    let P := ASDGeometry.Complement S.completion
    ∀ β : ℕ → (∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
    (∀ m, CovariantSobolev.SmoothTensor ℝ (fun q => (β m q).toContinuousMultilinearMap)) →
    ∀ lift : ℕ → Completion.Surface d.disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ,
    (∀ m p, ContDiffOn ℝ ∞ (lift m p)
      (uniformizingSource S.completion n (S.atlas.charts p).chart)) →
    (∀ m p, let C := (S.atlas.charts p).chart
          ∀ z : OffAxisSource n C, ∀ v : Fin 2 → Model 4,
            lift m p z.val v = β m (coverPoint n C z) (fun j => coverTangent n C z (v j))) →
    (∀ m (q : P), 7 / 4 < actualAttachedTime d.disk q.val → β m q = 0) →
    (∀ m p, let C := (S.atlas.charts p).chart
          ∀ z ∈ uniformizingSource S.completion n C,
            7 / 4 < actualAttachedTime d.disk (uniformizingMap S.completion n C z) →
              lift m p z = 0) →
    ∀ b : P → EuclideanSpace ℝ (Fin 6),
    ∀ E : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q,
    (∀ q a b, S.metricData.metric.tensor q (E q a) (E q b) = if a = b then 1 else 0) →
    (∀ q, 0 < ASDGeometry.orientationForm S.completion q (E q)) →
    let u := fun (m : ℕ) (q : P) =>
      (WithLp.toLp 2 (fun j => β m q ![E q (pairFirst j), E q (pairSecond j)]) :
        EuclideanSpace ℝ (Fin 6))
    let err := fun (m : ℕ) (q : P) =>
      let α : SC01.PointForms (M := P) (𝓡 4) 2 :=
        fun p => Complex.ofRealCLM.compContinuousAlternatingMap (β m p)
      let c := chartAt (Model 4) q
      let a₀ := SC01.nativeCoordinate (𝓡 4) 2 α q
      let U := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E q j) : Model 4)
      ∑ a : Fin 4, ‖extDeriv a₀ (c q) (a.removeNth U)‖ ^ 2
    let V := EuclideanSpace ℝ (Fin 6)
    let e := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    ∀ I : ℝ,
      Tendsto (fun m => ∫ q, inner ℝ (u m q) (J (u m q)) ∂S.measure) atTop (𝓝 I) →
      (∀ m, Integrable (fun q => ‖u m q - b q‖ ^ 2) S.measure) →
      Tendsto (fun m => ∫ q, ‖u m q - b q‖ ^ 2 ∂S.measure) atTop (𝓝 0) →
      ∀ D : ℕ → P → ℝ,
        (∀ m, ∀ᵐ q ∂S.measure, err m q ≤ D m q) →
        (∀ m, Integrable (D m) S.measure) →
        Tendsto (fun m => ∫ q, D m q ∂S.measure) atTop (𝓝 0) →
        I ≤ 0 := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu h3
    P β hβ lift hl hr hzβ hzl b E hE hpos u err V e J I hI hei he0 D hbound hdi hd0
  let := S.completion.ambientCharts
  let : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let t : P → ℝ := fun q => actualAttachedTime d.disk q.val
  have hcont : Continuous t :=
    (actualAttachedTime_continuous d.disk).comp
      (continuous_subtype_val : Continuous (fun q : P => q.val))
  let : BorelSpace P := ⟨rfl⟩
  have ht : Measurable t := hcont.measurable
  let b' := {q | t q < 2}.indicator b
  have htail := readingsOnClosedTail x d n S β hzβ E
  have hu (m : ℕ) (q : P) (hq : 2 ≤ t q) : u m q = 0 :=
    (htail q hq).1 m
  have truncated := truncateComparison S.measure t ht u hu b hei he0
  have hnerr (m : ℕ) (q : P) : 0 ≤ err m q := by
    dsimp only [err]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  let D' := fun m => {q | t q < 2}.indicator (fun q => max (err m q) (D m q))
  have majorant := supportedMajorant S.measure t ht err D
    hnerr (fun q hq => (htail q hq).2) hbound hdi hd0
  have hend (q : P) (hq : 2 ≤ t q) :
      (∀ m, u m q = 0) ∧ b' q = 0 ∧ ∀ m, D' m q = 0 :=
    ⟨(htail q hq).1, truncated.1 q hq, majorant.1 q hq⟩
  by_cases hP : Nonempty P
  · let p₀ := Classical.choice hP
    let : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
      Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
    let : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
    let : MeasurableSpace (retainedOriginalOpen x d S.completion w.B.gamma) := borel _
    let inc := retainedOriginalInclusion x d S.completion w.B.gamma
    let g := retainedOriginalAmbientPoint x d S.completion w.B.gamma
    let v : P → Completion.Ambient d.disk := Subtype.val
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    let T := CC.atlas
    let refBasis := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

    have hfill :=
      KnotHolonomy.ProofExecution20261113.OriginalFilledSequencesHaveCommonFrameReadings.filledSequencesHaveCommonFrameReadings
        x d n S hS hAb pos anchor hn w hR hphi mu
        p₀ β hβ lift hl hr hzβ hzl E hE hpos
    let β' := Classical.choose hfill
    have filled := Classical.choose_spec hfill

    -- Unpack the actual atlas readings once. Both the real part and
    -- the omitted slots are evaluated in the same oriented frame.
    let gram := fun (i : T.Chart) (z : Model 4) (f : Fin 4 → Model 4) =>
      (∀ a b, CC.metric.tensor i z (f a) (f b) = if a = b then 1 else 0)
    let oriented := fun (_ : T.Chart) (_ : Model 4) (f : Fin 4 → Model 4) =>
      0 < refBasis.det f
    let value := fun (m : ℕ) (i : T.Chart) (z : Model 4) (f : Fin 4 → Model 4) =>
      (WithLp.toLp 2 (fun j => ((β' m).coefficient i z
        ![f (pairFirst j), f (pairSecond j)]).re) : V)
    let chartErr := fun (m : ℕ) (i : T.Chart) (z : Model 4) (f : Fin 4 → Model 4) =>
      ∑ a : Fin 4, ‖(derivForm (β' m)).coefficient i z (a.removeNth f)‖ ^ 2
    have hpair := twoIndicesOfCommonFrame S.measure v g inc T.domain T.projection
      gram oriented value chartErr u err D' majorant.2.1 filled.2

    exact KnotHolonomy.ProofExecution20261113.OriginalPhysicalFrameWithSupportFromTimeTwo.physicalFrameWithSupportFromTimeTwo
      x d n S hS hAb pos anchor hn w hR hphi mu h3
      β' u b' D' I hend hI truncated.2.1 truncated.2.2
      majorant.2.2.1 majorant.2.2.2 filled.1 hpair
  · exact emptyIntersection S.measure hP
      (fun m q => inner ℝ (u m q) (J (u m q))) I hI

private theorem checkedExpected :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ), 2 < n →
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    letI := S.completion.ambientCharts
    let P := ASDGeometry.Complement S.completion
    ∀ β : ℕ → (∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
    (∀ m, CovariantSobolev.SmoothTensor ℝ (fun q => (β m q).toContinuousMultilinearMap)) →
    ∀ lift : ℕ → Completion.Surface d.disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ,
    (∀ m p, ContDiffOn ℝ ∞ (lift m p)
      (uniformizingSource S.completion n (S.atlas.charts p).chart)) →
    (∀ m p, let C := (S.atlas.charts p).chart
          ∀ z : OffAxisSource n C, ∀ v : Fin 2 → Model 4,
            lift m p z.val v = β m (coverPoint n C z) (fun j => coverTangent n C z (v j))) →
    (∀ m (q : P), 7 / 4 < actualAttachedTime d.disk q.val → β m q = 0) →
    (∀ m p, let C := (S.atlas.charts p).chart
          ∀ z ∈ uniformizingSource S.completion n C,
            7 / 4 < actualAttachedTime d.disk (uniformizingMap S.completion n C z) →
              lift m p z = 0) →
    ∀ b : P → EuclideanSpace ℝ (Fin 6),
    ∀ E : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q,
    (∀ q a b, S.metricData.metric.tensor q (E q a) (E q b) = if a = b then 1 else 0) →
    (∀ q, 0 < ASDGeometry.orientationForm S.completion q (E q)) →
    let u := fun (m : ℕ) (q : P) =>
      (WithLp.toLp 2 (fun j => β m q ![E q (pairFirst j), E q (pairSecond j)]) :
        EuclideanSpace ℝ (Fin 6))
    let err := fun (m : ℕ) (q : P) =>
      let α : SC01.PointForms (M := P) (𝓡 4) 2 :=
        fun p => Complex.ofRealCLM.compContinuousAlternatingMap (β m p)
      let c := chartAt (Model 4) q
      let a₀ := SC01.nativeCoordinate (𝓡 4) 2 α q
      let U := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E q j) : Model 4)
      ∑ a : Fin 4, ‖extDeriv a₀ (c q) (a.removeNth U)‖ ^ 2
    let V := EuclideanSpace ℝ (Fin 6)
    let e := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    ∀ I : ℝ,
      Tendsto (fun m => ∫ q, inner ℝ (u m q) (J (u m q)) ∂S.measure) atTop (𝓝 I) →
      (∀ m, Integrable (fun q => ‖u m q - b q‖ ^ 2) S.measure) →
      Tendsto (fun m => ∫ q, ‖u m q - b q‖ ^ 2 ∂S.measure) atTop (𝓝 0) →
      ∀ D : ℕ → P → ℝ,
        (∀ m, ∀ᵐ q ∂S.measure, err m q ≤ D m q) →
        (∀ m, Integrable (D m) S.measure) →
        Tendsto (fun m => ∫ q, D m q ∂S.measure) atTop (𝓝 0) →
        I ≤ 0 := intersectionWithIntegrableMajorant.{u}

end KnotHolonomy.ProofExecution20261113.OriginalIntersectionWithIntegrableMajorant
