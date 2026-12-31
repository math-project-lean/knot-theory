import KnotHolonomy.ProofExecution20261113.OriginalRetainedChargeDeterminesItsPhysicalAnnularDefect
import KnotHolonomy.ProofExecution20261113.OriginalRetainedQuantumIsChargedToItsOwnParentAtom
import KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasOneFinitePositivePhysicalEnergyMeasure
import KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorResidualHasItsActualWeakMeasureDefect

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 36000000

namespace KnotHolonomy.ProofExecution20261113.OriginalJointPhysicalBubbleChargesControlRelativeScales

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit (NativeCoulombLimit NativeCoulombLimitOf)
open OriginalCountableThresholdChildHasItsActualPositiveNativeChart
  (B2904Index B2904K B2904O B2904P B2904LimitMass)
open OriginalThresholdChildHasItsActualNativeOverlap
  (B2907OriginalChildChartData B2907AbsoluteStage B2907Overlap B2907Transition)
open OriginalThresholdChildHasItsActualCovariantCurvatureOverlap
open OriginalThresholdChildHasOneFinitePositivePhysicalEnergyMeasure
open OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD
open OriginalRetainedThresholdChildSuppliesItsActualCompactCoulombAtlas (B2903ActualCountableChildStages B2903SameChildCompactWindows)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound (ActualB2150NativeProjectedEnvelope)
open OriginalLargeWeakPhysicalLogCellHasItsActualPositiveSignedRescaledLimit (actualLargeWeakLogInverseDilation)
open private d231_closed_eventual_upper d231_finite_open_eventual_lower from
  KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorResidualHasItsActualWeakMeasureDefect
open OriginalRetainedChildHasItsSameQuantizedSignedCharge
open OriginalThresholdChildHasItsSameInvertedPhysicalExterior
open OriginalInvertedBubbleHasItsActualVanishingOuterChernPeriod (actualInvertedPotential)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeMatrixCurvature)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead actualAd)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond complementaryPair)
open OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit (actualCommonLimitCurvature)
open OriginalThresholdChildHasItsActualGlobalPhysicalFrame
  (B2924PhysicalDomain B2924PhysicalPotential B2924PhysicalCurvature B2924PhysicalTransition B2924PhysicalEnergyDensity)
open OriginalPhysicalSpherePullbackHasItsActualNonabelianCurvature
  (actualNativePulledOneForm the_same_physical_sphere_pullback_has_its_actual_nonabelian_curvature_and_energy_rhs)
open OriginalSmallCurvatureOnTheFixedNativeRoundSphereHasItsTwoLocalGauges (actualRoundCurvatureMass)
open OriginalPhysicalLogNeckHasItsActualGoodSpherePeriodsAndCaps (SameGoodSphereHasItsWeakActualPeriod)

open OriginalRetainedQuantumIsChargedToItsOwnParentAtom
open OriginalEveryPositiveInteriorAtomHasItsActualQuantizedDescendant
open OriginalRetainedChargeDeterminesItsPhysicalAnnularDefect

open private d231_closed_eventual_upper from
  KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorResidualHasItsActualWeakMeasureDefect

def jointCharge (k : ℤ) : ℝ := 4 * Real.pi ^ 2 * (-(k : ℝ))

def chartDisk (c : B2895NativeRetainedChildParameters) (i : ℕ) (R : ℝ) : Set E4 :=
  c.parentChart i '' Metric.closedBall (0 : E4) R

def jointClockRead
    (source j : ℕ → ℕ) (e raw : ℕ → E4 → ℝ) (Y : ℕ → E4) (s : ℕ → ℝ)
    (x₀ : E4) (U Kwin : Set E4) (pad : ℕ → FiniteMeasure E4) (Λ : FiniteMeasure E4)
    (p : E4) (c : B2895NativeRetainedChildParameters) (seq : ℕ → ℕ) (ν : Measure E4) (k : ℤ) : Prop :=
  StrictMono seq ∧ StrictMono (c.parentAt ∘ seq) ∧
  Tendsto (pad ∘ c.parentAt ∘ seq) atTop (𝓝 Λ) ∧
  (∀ n, 0 < c.inheritedScales (seq n)) ∧
  k < 0 ∧ jointCharge k = (ν Set.univ).toReal ∧ 4 * Real.pi ^ 2 ≤ (ν Set.univ).toReal ∧
  ν Set.univ ≤ (Λ : Measure E4) {p} ∧ ν Set.univ < ⊤ ∧
  (∀ z : E4, ν {z} = 0) ∧
  (∀ D : Set E4, IsCompact D →
     Tendsto (fun n =>
       ((pad (c.parentAt (seq n)) : Measure E4) (c.parentChart (seq n) '' D)).toReal)
       atTop (𝓝 ((ν D).toReal)) ∧
     ∀ a : ℝ, 0 < a → ∀ᶠ n in atTop, c.parentChart (seq n) '' D ⊆ Metric.closedBall p a) ∧
  ∃ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2))
    (δ E Q C₃ C₆ Csec M E₀ d δp : ℝ) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (w : B2895NativeRetainedChildRead x₀ p Kwin U δp j Y s raw pad Λ) (t : ℕ → ℕ),
    w.parameter = c ∧ StrictMono t ∧ 0 < d ∧ Metric.closedBall p d ⊆ interior Kwin ∧
    physicalRetainedWithTail b X δ E Q C₃ C₆ Csec M E₀ U g A J e source j Y s
      pad Λ p d c t ν k (fun r => r = seq ∧
        physicalAnnularLaw j Y s raw pad Kwin U c p r (((Λ : Measure E4) {p}).toReal - jointCharge k))

def jointScaleControl (pad : ℕ → FiniteMeasure E4)
    (c b : B2895NativeRetainedChildParameters) (i l : ℕ → ℕ) (δ : ℝ) : Prop :=
  ∃ R S C : ℝ, 0 < R ∧ 0 < S ∧ 1 ≤ C ∧
    ∀ᶠ n in atTop,
      let σ := c.inheritedScales (i n)
      let τ := b.inheritedScales (l n)
      let μ := (pad (c.parentAt (i n)) : Measure E4)
      δ/2 ≤ (μ (chartDisk c (i n) R ∩ chartDisk b (l n) S)).toReal ∧
      0 < σ ∧ 0 < τ ∧ σ ≤ C * τ ∧ τ ≤ C * σ ∧
      dist (c.inheritedCenters (i n)) (b.inheritedCenters (l n)) ≤ C * (σ + τ)

theorem every_compact_read_on_the_retained_parent_chart
    (z : B2904Index → E4) (pre : ℕ → Measure E4) (ν : Measure E4)
    (a : ℕ → Measure E4) (c : B2895NativeRetainedChildParameters)
    (seq : ℕ → ℕ) (p : E4) (d : ℝ)
    (hC : ∀ x : E4, ∃ i, x ∈ Metric.ball (z i) (1/64))
    (hTest : ∀ i D, MeasurableSet D → D ⊆ B2916ProtectedBaseSet (z i) →
      Tendsto (fun n => pre n D) atTop (𝓝 (ν D)))
    (hseq : StrictMono seq) (hn : Tendsto c.inheritedCenters atTop (𝓝 p))
    (hs : Tendsto c.inheritedScales atTop (𝓝 0))
    (hEq : ∀ n D, MeasurableSet D → MeasurableSet (c.parentChart (seq n) '' D) →
      c.parentChart (seq n) '' D ⊆ Metric.closedBall p d →
      pre n D = a n (c.parentChart (seq n) '' D))
    (hd : 0 < d) (hFin : ν Set.univ < ⊤) (D : Set E4) (hD₀ : IsCompact D) :
    let B := fun n => c.parentChart (seq n) '' D
    Tendsto (fun n => (a n (B n)).toReal) atTop (𝓝 ((ν D).toReal)) ∧
    ∀ u : ℝ, 0 < u → ∀ᶠ n in atTop, B n ⊆ Metric.closedBall p u := by
  classical
  intro B
  let U := fun i => Metric.ball (z i) (1/64)
  let C := fun i => B2916ProtectedBaseSet (z i)
  have hcv : D ⊆ ⋃ i, U i := by
    intro x _
    exact Set.mem_iUnion.mpr (hC x)
  obtain ⟨I,hI⟩ := hD₀.elim_finite_subcover U
    (fun _ => Metric.isOpen_ball) hcv
  have hsub : D ⊆ ⋃ i ∈ I, C i := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hI hx)
    obtain ⟨hiI,hx'⟩ := Set.mem_iUnion.mp hi
    refine Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hiI,?_⟩⟩
    dsimp only [C]
    rw [the_actual_closed_native_test_chart_has_its_protected_base_ball]
    exact Metric.ball_subset_closedBall hx'
  have hm (i : B2904Index) : MeasurableSet (C i) := by
    dsimp only [C]
    rw [the_actual_closed_native_test_chart_has_its_protected_base_ball]
    exact Metric.isClosed_closedBall.measurableSet
  have hsmall (u : ℝ) (hu : 0 < u) : ∀ᶠ n in atTop, B n ⊆ Metric.closedBall p u := by
    filter_upwards [hseq.tendsto_atTop.eventually
      (finite_chart_images_shrink_to_parent c z I p u hn hs hu)] with n h
    exact (Set.image_mono hsub).trans h
  have hD : MeasurableSet D := hD₀.isClosed.measurableSet
  have hlim := every_borel_subset_of_a_finite_test C pre ν hm hTest I D hD hsub
  have htop := (lt_of_le_of_lt (measure_mono (μ := ν) (Set.subset_univ D)) hFin).ne
  have ha : Tendsto (fun n => a n (B n)) atTop (𝓝 (ν D)) := by
    apply hlim.congr'
    filter_upwards [hsmall d hd] with n h
    have hc : Continuous (c.parentChart (seq n)) :=
      by
        have hz : Continuous (fun _ : E4 => c.inheritedCenters (seq n)) := continuous_const
        have ha : Continuous (fun _ : E4 => 8 * c.inheritedScales (seq n)) := continuous_const
        have ht := hz.add (ha.smul continuous_id)
        exact ht
    exact hEq n D hD (hD₀.image hc).isClosed.measurableSet h
  exact ⟨(ENNReal.tendsto_toReal htop).comp ha,hsmall⟩

theorem the_retained_annular_witness_supplies_its_exact_clock
    {m : ℕ} {b : OrthonormalBasis (Fin m) ℝ V} {X : Submodule ℝ (Jet 2)}
    {δ E Q C₃ C₆ Csec M E₀ : ℝ} {U : Set E4} {g : MetricField}
    {A : ℕ → Fin 4 → E4 → V} {J : ℕ → Fin 4 → Fin 4 → E4 → V}
    {e : ℕ → E4 → ℝ} {source j : ℕ → ℕ} {Y : ℕ → E4} {s : ℕ → ℝ}
    {pad : ℕ → FiniteMeasure E4} {Lpad : FiniteMeasure E4} {p : E4} {margin : ℝ}
    {c : B2895NativeRetainedChildParameters} {t : ℕ → ℕ} {ν : Measure E4} {k : ℤ}
    (x₀ : E4) (Kwin : Set E4) (δp : ℝ) (raw : ℕ → E4 → ℝ)
    (physical : ℕ → Measure E4) (w : B2895NativeRetainedChildRead x₀ p Kwin U δp j Y s raw pad Lpad)
    (hw : w.parameter = c)
    (hsPos : ∀ n, 0 < s n)
    (hd : 0 < margin) (hDisk : Metric.closedBall p margin ⊆ interior Kwin)
    (hPhys : ∀ n, physical n = (volume : Measure E4).withDensity
        (fun x => ENNReal.ofReal (e (source (j n)) x)))
    (hPad : ∀ n, (pad n : Measure E4) =
        (Measure.map (actualLargeWeakLogInverseDilation (Y n) (s n)) (physical n)).restrict Kwin)
    (ht₀ : StrictMono t) (hk : k < 0) (hCharge : jointCharge k = (ν Set.univ).toReal)
    (hFloor : 4 * Real.pi ^ 2 ≤ (ν Set.univ).toReal)
    (hAll : ν Set.univ ≤ (Lpad : Measure E4) {p})
    (hRaw : physicalRetainedWithTail b X δ E Q C₃ C₆ Csec M E₀ U g A J e source j Y s
      pad Lpad p margin c t ν k (fun σ => physicalAnnularLaw j Y s raw pad Kwin U c p σ
        (((Lpad : Measure E4) {p}).toReal - jointCharge k))) :
    ∃ seq : ℕ → ℕ,
      jointClockRead source j e raw Y s x₀ U Kwin pad Lpad p c seq ν k ∧
      physicalRetainedWithTail b X δ E Q C₃ C₆ Csec M E₀ U g A J e source j Y s
        pad Lpad p margin c t ν k (fun σ => σ = seq ∧ physicalAnnularLaw j Y s raw pad Kwin U c p σ
          (((Lpad : Measure E4) {p}).toReal - jointCharge k)) := by
  classical
  subst c
  let c := w.parameter
  obtain ⟨d₀,C,hC,hCover,i,j₁,x,η,r,q,startC,G,hi,hji,hz,hη,hBall,hr,hq,hiStart,
    hLower,hPos,hRelative,hScalar,a,L,H,DH,ha,hLG,hN,hL,hFweak,hDH,hDesc,hMassCap,hFinite,
    hAnchor,hAnchorPos,hRestrict,hTest,idx,Gu,Av,Fg,hAt,hAt0,hGu,hGlued,hAv,hAm,hF,hASD,
    hGlue,hEcont,hEint,hMeasure,hIntegral,hPositive,hBound,hNonflat,hInv,hSave,hTwo,
    hseq,hps,hl,hAnn,hTests⟩ := hRaw
  let seq := fun n => t (r (q (a n))) + C.sup d₀.N
  let pre := fun n => B2916OriginalRescaledPhysicalMeasure e (source ∘ c.physicalRow j)
    (c.center Y s) (c.scale s) (seq n)
  let measures := fun n => (pad (c.parentAt (seq n)) : Measure E4)
  have hEq (n : ℕ) (D : Set E4) (hm : MeasurableSet D)
      (hiD : MeasurableSet (c.parentChart (seq n) '' D))
      (hsub : c.parentChart (seq n) '' D ⊆ Metric.closedBall p margin) :
      pre n D = measures n (c.parentChart (seq n) '' D) :=
    the_original_chart_test_preserves_the_exact_mass c e source j Y s physical pad Kwin
      (seq n) D hm (hsPos _) (w.exact_scale_chart _).2.1 (w.exact_scale_chart _).2.2.2
      (hPhys _) (hPad _) (w.exact_scale_chart _).1 hiD (hsub.trans (hDisk.trans interior_subset))
  have hRet : physicalRetainedWithTail b X δ E Q C₃ C₆ Csec M E₀ U g A J e source j Y s
      pad Lpad p margin c t ν k (fun σ => σ = seq ∧ physicalAnnularLaw j Y s raw pad Kwin U c p σ
        (((Lpad : Measure E4) {p}).toReal - jointCharge k)) :=
    ⟨d₀,C,hC,hCover,i,j₁,x,η,r,q,startC,G,hi,hji,hz,hη,hBall,hr,hq,hiStart,
    hLower,hPos,hRelative,hScalar,a,L,H,DH,ha,hLG,hN,hL,hFweak,hDH,hDesc,hMassCap,hFinite,
    hAnchor,hAnchorPos,hRestrict,hTest,idx,Gu,Av,Fg,hAt,hAt0,hGu,hGlued,hAv,hAm,hF,hASD,
    hGlue,hEcont,hEint,hMeasure,hIntegral,hPositive,hBound,hNonflat,hInv,hSave,hTwo,
    hseq,hps,hl,⟨rfl,hAnn⟩,hTests⟩
  have ht : StrictMono (c.parentAt ∘ seq) := (w.observed_strict.comp w.child_strict).comp hseq
  refine ⟨seq,?_,hRet⟩
  refine ⟨hseq,ht,hl,fun n => (w.exact_scale_chart _).1,hk,hCharge,hFloor,hAll,hFinite,
    ?_,?_,m,b,X,δ,E,Q,C₃,C₆,Csec,M,E₀,margin,δp,g,A,J,w,t,rfl,ht₀,hd,hDisk,hRet⟩
  · intro z
    have hzero : (volume : Measure E4).restrict ({z} : Set E4) = 0 :=
      Measure.restrict_eq_zero.mpr (measure_singleton _)
    rw [hMeasure, withDensity_apply _ (measurableSet_singleton z), hzero, lintegral_zero_measure]
  · intro D hD
    exact every_compact_read_on_the_retained_parent_chart d₀.z pre ν
      measures c seq p margin d₀.cover hTest hseq w.parent_center_limit w.parent_scale_limit
      hEq hd hFinite D hD

theorem the_parent_chart_has_its_actual_linear_dilation
    (c : B2895NativeRetainedChildParameters) (i : ℕ) (hσ : 0 < c.inheritedScales i)
    (x y : E4) :
    dist (c.parentChart i x) (c.parentChart i y) = 8 * c.inheritedScales i * dist x y := by
  rw [B2895NativeRetainedChildParameters.parentChart,
    B2895NativeRetainedChildParameters.parentChart,dist_add_left,dist_eq_norm,← smul_sub,
    norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 8 * c.inheritedScales i),dist_eq_norm]

theorem the_original_chart_disk_is_measurable
    (c : B2895NativeRetainedChildParameters) (i : ℕ) (R : ℝ) :
    MeasurableSet (chartDisk c i R) := by
  have hz : Continuous (fun _ : E4 => c.inheritedCenters i) := continuous_const
  have ha : Continuous (fun _ : E4 => 8 * c.inheritedScales i) := continuous_const
  have hc : Continuous (c.parentChart i) := hz.add (ha.smul continuous_id)
  exact ((isCompact_closedBall (0 : E4) R).image hc).isClosed.measurableSet

theorem every_point_of_a_chart_disk_reads_its_parent_radius
    (c : B2895NativeRetainedChildParameters) (i : ℕ) (hσ : 0 < c.inheritedScales i)
    (R : ℝ) (z : E4) (hz : z ∈ chartDisk c i R) :
    dist z (c.inheritedCenters i) ≤ 8 * c.inheritedScales i * R := by
  obtain ⟨x,hx,rfl⟩ := hz
  have hzero : c.parentChart i 0 = c.inheritedCenters i := by
    simp [B2895NativeRetainedChildParameters.parentChart]
  have h := the_parent_chart_has_its_actual_linear_dilation c i hσ x 0
  rw [hzero] at h
  rw [h]
  exact mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hx) (by positivity)

theorem a_positive_overlap_has_a_common_point
    (μ : Measure E4) (X : Set E4) (η : ℝ) (hη : 0 < η) (hm : η ≤ (μ X).toReal) :
    X.Nonempty := by
  by_contra hh
  have he : X = ∅ := Set.not_nonempty_iff_eq_empty.mp hh
  rw [he,measure_empty,ENNReal.toReal_zero] at hm
  exact (not_lt_of_ge hm) hη

theorem compact_atomless_reads_have_a_uniform_small_ball_cover
    (μ : ℕ → FiniteMeasure E4) (c : B2895NativeRetainedChildParameters) (i : ℕ → ℕ)
    (ν : Measure E4) (R η : ℝ) (hη : 0 < η) (hf : ν Set.univ < ⊤)
    (hat : ∀ z : E4, ν {z} = 0)
    (ht : ∀ D : Set E4, IsCompact D →
      Tendsto (fun n => ((μ n : Measure E4) (c.parentChart (i n) '' D)).toReal)
        atTop (𝓝 ((ν D).toReal))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) R,
      ((μ n : Measure E4) (c.parentChart (i n) '' Metric.closedBall x ρ)).toReal < η := by
  classical
  letI : IsFiniteMeasure ν := ⟨hf⟩
  have hs (z : E4) : ∃ r : ℝ, 0 < r ∧ (ν (Metric.closedBall z (2*r))).toReal < η := by
    have hz : ν {z} < ENNReal.ofReal η := by
      rw [hat z]
      exact ENNReal.ofReal_pos.mpr hη
    obtain ⟨O,hzO,hO,hν⟩ := ({z} : Set E4).exists_isOpen_lt_of_lt (μ := ν) _ hz
    obtain ⟨a,ha,haO⟩ := Metric.isOpen_iff.mp hO z (hzO (Set.mem_singleton z))
    refine ⟨a/3,by positivity,?_⟩
    exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1
      ((measure_mono ((Metric.closedBall_subset_ball (by linarith : 2*(a/3) < a)).trans haO)).trans_lt hν)
  choose r hr hrν using hs
  let U := fun z => Metric.ball z (r z)
  have hcover : Metric.closedBall (0 : E4) R ⊆ ⋃ z, U z :=
    fun x _ => Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self (hr x)⟩
  obtain ⟨I,hI⟩ := (isCompact_closedBall (0 : E4) R).elim_finite_subcover U
    (fun _ => Metric.isOpen_ball) hcover
  have hmin (F : Finset E4) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ F, ρ ≤ r z := by
    induction F using Finset.induction_on with
    | empty => exact ⟨1,one_pos,by simp⟩
    | @insert z F _ ih =>
      obtain ⟨ρ,hρ,hl⟩ := ih
      refine ⟨min ρ (r z),lt_min hρ (hr z),?_⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hl w hw)
  obtain ⟨ρ,hρ,hle⟩ := hmin I
  have hall : ∀ᶠ n in atTop, ∀ z ∈ I,
      ((μ n : Measure E4) (c.parentChart (i n) '' Metric.closedBall z (2*r z))).toReal < η := by
    refine (Filter.eventually_all_finset I).2 (fun z _ => ?_)
    exact (ht _ (isCompact_closedBall z (2*r z))).eventually_lt_const (hrν z)
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hall] with n hn
  intro x hx
  obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (hI hx)
  obtain ⟨hzI,hxz⟩ := Set.mem_iUnion.mp hz
  have hsub : Metric.closedBall x ρ ⊆ Metric.closedBall z (2*r z) := by
    intro y hy
    have ha : dist x z < r z := Metric.mem_ball.mp hxz
    apply Metric.mem_closedBall.mpr
    linarith only [dist_triangle y x z,Metric.mem_closedBall.mp hy,hle z hzI,ha]
  exact lt_of_le_of_lt (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (Set.image_mono hsub))) (hn z hzI)

theorem a_positive_overlap_forces_one_scale_comparison
    (μ : ℕ → FiniteMeasure E4) (c b : B2895NativeRetainedChildParameters) (i l : ℕ → ℕ)
    (ν : Measure E4) (R S η : ℝ) (hS : 0 < S) (hη : 0 < η)
    (hσ : ∀ n, 0 < c.inheritedScales (i n)) (hτ : ∀ n, 0 < b.inheritedScales (l n))
    (hf : ν Set.univ < ⊤) (hat : ∀ z : E4, ν {z} = 0)
    (ht : ∀ D : Set E4, IsCompact D →
      Tendsto (fun n => ((μ n : Measure E4) (c.parentChart (i n) '' D)).toReal)
        atTop (𝓝 ((ν D).toReal)))
    (hm : ∀ᶠ n in atTop,
      η ≤ ((μ n : Measure E4) (chartDisk c (i n) R ∩ chartDisk b (l n) S)).toReal) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, c.inheritedScales (i n) ≤ C * b.inheritedScales (l n) := by
  obtain ⟨ρ,hρ,hsmall⟩ :=
    compact_atomless_reads_have_a_uniform_small_ball_cover μ c i ν R η hη hf hat ht
  refine ⟨(2*S)/ρ,by positivity,?_⟩
  filter_upwards [hm,hsmall] with n hn hs
  let X := chartDisk c (i n) R ∩ chartDisk b (l n) S
  obtain ⟨w,hw⟩ := a_positive_overlap_has_a_common_point (μ n : Measure E4) X η hη hn
  obtain ⟨x,hx,hxw⟩ := hw.1
  rw [div_mul_eq_mul_div,le_div_iff₀ hρ]
  by_contra! hbad
  have hsub : X ⊆ c.parentChart (i n) '' Metric.closedBall x ρ := by
    intro z hz
    obtain ⟨y,hy,hyz⟩ := hz.1
    refine ⟨y,Metric.mem_closedBall.mpr ?_,hyz⟩
    have hz' := every_point_of_a_chart_disk_reads_its_parent_radius b (l n) (hτ n) S z hz.2
    have hw' := every_point_of_a_chart_disk_reads_its_parent_radius b (l n) (hτ n) S w hw.2
    have he := the_parent_chart_has_its_actual_linear_dilation c (i n) (hσ n) y x
    rw [hyz,hxw] at he
    have htri := dist_triangle z (b.inheritedCenters (l n)) w
    rw [dist_comm (b.inheritedCenters (l n)) w] at htri
    apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0 : ℝ) < 8) (hσ n))
    linarith only [he,htri,hz',hw',hbad]
  have hle : η ≤ ((μ n : Measure E4) (c.parentChart (i n) '' Metric.closedBall x ρ)).toReal :=
    hn.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub))
  exact (not_lt_of_ge hle) (hs x hx)

theorem finite_parent_intersection_mass
    (μ : FiniteMeasure E4) (X Y : Set E4) (hy : MeasurableSet Y) :
    ((μ : Measure E4) X).toReal + ((μ : Measure E4) Y).toReal =
      ((μ : Measure E4) (X ∪ Y)).toReal + ((μ : Measure E4) (X ∩ Y)).toReal := by
  have hsplit := measure_sdiff_add_inter (μ := (μ : Measure E4)) X hy
  have hdis : Disjoint (X \ Y) Y := Set.disjoint_left.mpr (fun _ h hy' => h.2 hy')
  have hu : (X \ Y) ∪ Y = X ∪ Y := by
    ext x
    simp only [Set.mem_union,Set.mem_diff]
    tauto
  have hplus := (measure_union (μ := (μ : Measure E4)) hdis hy).symm
  rw [hu] at hplus
  have hs := congrArg ENNReal.toReal hsplit
  have hp := congrArg ENNReal.toReal hplus
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hs hp
  linarith only [hs,hp]

theorem the_same_parent_clock_forces_a_fixed_positive_overlap
    (μ : ℕ → FiniteMeasure E4) (Λ : FiniteMeasure E4) (p : E4)
    (c b : B2895NativeRetainedChildParameters) (i l : ℕ → ℕ)
    (ν ν₂ : Measure E4) (δ : ℝ) (hδ : 0 < δ)
    (he : δ = (ν Set.univ).toReal + (ν₂ Set.univ).toReal - ((Λ : Measure E4) {p}).toReal)
    (hf : ν Set.univ < ⊤) (hg : ν₂ Set.univ < ⊤)
    (hweak : Tendsto μ atTop (𝓝 Λ))
    (ht : ∀ D : Set E4, IsCompact D →
       Tendsto (fun n => ((μ n : Measure E4) (c.parentChart (i n) '' D)).toReal)
         atTop (𝓝 ((ν D).toReal)) ∧
       ∀ a : ℝ, 0 < a → ∀ᶠ n in atTop, c.parentChart (i n) '' D ⊆ Metric.closedBall p a)
    (hu : ∀ D : Set E4, IsCompact D →
       Tendsto (fun n => ((μ n : Measure E4) (b.parentChart (l n) '' D)).toReal)
         atTop (𝓝 ((ν₂ D).toReal)) ∧
       ∀ a : ℝ, 0 < a → ∀ᶠ n in atTop, b.parentChart (l n) '' D ⊆ Metric.closedBall p a) :
    ∃ R S : ℝ, 0 < R ∧ 0 < S ∧
      ∀ᶠ n in atTop, δ/2 ≤ ((μ n : Measure E4)
        (chartDisk c (i n) R ∩ chartDisk b (l n) S)).toReal := by
  let ε := fun _ : ℕ => δ/4
  have hε : ∀ n, 0 < ε n := fun _ => by dsimp only [ε]; positivity
  obtain ⟨r,R,_,_,_,hr⟩ :=
    outer_and_inner_radii_exhaust_the_original_masses Λ p 1 ν one_pos hf ε hε
  obtain ⟨_,S,_,_,_,hs⟩ :=
    outer_and_inner_radii_exhaust_the_original_masses Λ p 1 ν₂ one_pos hg ε hε
  obtain ⟨ha,_,hR,_,_,hup,hlo⟩ := hr 0
  obtain ⟨_,_,hS,_,_,_,hla⟩ := hs 0
  obtain ⟨h₁,h₁sub⟩ := ht _ (isCompact_closedBall (0 : E4) (R 0))
  obtain ⟨h₂,h₂sub⟩ := hu _ (isCompact_closedBall (0 : E4) (S 0))
  refine ⟨R 0,S 0,hR,hS,?_⟩
  filter_upwards [d231_closed_eventual_upper hweak Metric.isClosed_closedBall hup,
    h₁.eventually (Ioi_mem_nhds hlo),h₂.eventually (Ioi_mem_nhds hla),
    h₁sub _ ha,h₂sub _ ha] with n h0 h1 h2 hx hy
  let X := chartDisk c (i n) (R 0)
  let Y := chartDisk b (l n) (S 0)
  let m := (μ n : Measure E4)
  have hX : (ν Set.univ).toReal - δ/4/2 < (m X).toReal := h1
  have hY : (ν₂ Set.univ).toReal - δ/4/2 < (m Y).toReal := h2
  have hU : (m (X ∪ Y)).toReal < ((Λ : Measure E4) {p}).toReal + δ/4/2 := by
    apply (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1
    exact lt_of_le_of_lt (measure_mono (Set.union_subset hx hy)) h0
  have hxy : (m X).toReal + (m Y).toReal = (m (X ∪ Y)).toReal + (m (X ∩ Y)).toReal :=
    finite_parent_intersection_mass (μ n) X Y (the_original_chart_disk_is_measurable b (l n) (S 0))
  change δ/2 ≤ (m (X ∩ Y)).toReal
  linarith only [hxy,hU,hX,hY,he,hδ]

theorem the_two_retained_clocks_have_simultaneous_scale_control
    {source j : ℕ → ℕ} {e raw : ℕ → E4 → ℝ} {Y : ℕ → E4} {s : ℕ → ℝ}
    {x₀ : E4} {U Kwin : Set E4} {pad : ℕ → FiniteMeasure E4} {Λ : FiniteMeasure E4}
    {p : E4} {c b : B2895NativeRetainedChildParameters} {seq seq₂ : ℕ → ℕ}
    {ν ν₂ : Measure E4} {k k₂ : ℤ}
    (hc : jointClockRead source j e raw Y s x₀ U Kwin pad Λ p c seq ν k)
    (hb : jointClockRead source j e raw Y s x₀ U Kwin pad Λ p b seq₂ ν₂ k₂)
    (a₁ a₂ : ℕ → ℕ) (ha : StrictMono a₁) (hd : StrictMono a₂)
    (hclock : c.parentAt ∘ (seq ∘ a₁) = b.parentAt ∘ (seq₂ ∘ a₂)) :
    let gap := jointCharge k + jointCharge k₂ - ((Λ : Measure E4) {p}).toReal
    0 < gap → jointScaleControl pad c b (seq ∘ a₁) (seq₂ ∘ a₂) gap := by
  intro gap hp
  let i := seq ∘ a₁
  let l := seq₂ ∘ a₂
  let μ := fun n => pad (c.parentAt (i n))
  obtain ⟨_,_,hw,_,_,hQ,_,_,hf,hn,ht,hsrc⟩ := hc
  obtain ⟨_,_,_,_,_,hQ',_,_,hg,hn',hu,hsrc'⟩ := hb
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,w,_,hwc,_⟩ := hsrc
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,v,_,hvb,_⟩ := hsrc'
  have hσ (n : ℕ) : 0 < c.inheritedScales (i n) := by
    rw [← hwc]
    exact (w.exact_scale_chart _).1
  have hτ (n : ℕ) : 0 < b.inheritedScales (l n) := by
    rw [← hvb]
    exact (v.exact_scale_chart _).1
  have hsame : μ = fun n => pad (b.parentAt (l n)) := by
    funext n
    exact congrArg pad (congrFun hclock n)
  have hweak : Tendsto μ atTop (𝓝 Λ) := hw.comp ha.tendsto_atTop
  have hfirst (D : Set E4) (hD : IsCompact D) :
      Tendsto (fun n => ((μ n : Measure E4) (c.parentChart (i n) '' D)).toReal)
        atTop (𝓝 ((ν D).toReal)) ∧
      ∀ a : ℝ, 0 < a → ∀ᶠ n in atTop, c.parentChart (i n) '' D ⊆ Metric.closedBall p a :=
    ⟨(ht D hD).1.comp ha.tendsto_atTop,
      fun a h => ha.tendsto_atTop.eventually ((ht D hD).2 a h)⟩
  have hsecond (D : Set E4) (hD : IsCompact D) :
      Tendsto (fun n => ((μ n : Measure E4) (b.parentChart (l n) '' D)).toReal)
        atTop (𝓝 ((ν₂ D).toReal)) ∧
      ∀ a : ℝ, 0 < a → ∀ᶠ n in atTop, b.parentChart (l n) '' D ⊆ Metric.closedBall p a := by
    rw [hsame]
    exact ⟨(hu D hD).1.comp hd.tendsto_atTop,
      fun a h => hd.tendsto_atTop.eventually ((hu D hD).2 a h)⟩
  have he : gap = (ν Set.univ).toReal + (ν₂ Set.univ).toReal - ((Λ : Measure E4) {p}).toReal := by
    dsimp only [gap]
    rw [hQ,hQ']
  obtain ⟨R,S,hR,hS,hmeet⟩ := the_same_parent_clock_forces_a_fixed_positive_overlap
    μ Λ p c b i l ν ν₂ gap hp he hf hg hweak hfirst hsecond
  have hother : ∀ᶠ n in atTop, gap/2 ≤ ((μ n : Measure E4)
      (chartDisk b (l n) S ∩ chartDisk c (i n) R)).toReal := by
    filter_upwards [hmeet] with n hn₀
    rw [Set.inter_comm]
    exact hn₀
  obtain ⟨C,hC,hc₁⟩ := a_positive_overlap_forces_one_scale_comparison μ c b i l ν
    R S _ hS (half_pos hp) hσ hτ hf hn (fun D hD => (hfirst D hD).1) hmeet
  obtain ⟨D,hD,hc₂⟩ := a_positive_overlap_forces_one_scale_comparison μ b c l i ν₂
    S R _ hR (half_pos hp) hτ hσ hg hn' (fun T hT => (hsecond T hT).1) hother
  let A := 1 + C + D + 8 * R + 8 * S
  have hA : 1 ≤ A := by dsimp only [A]; linarith only [hC,hD,hR,hS]
  have hAC : C ≤ A := by dsimp only [A]; linarith only [hC,hD,hR,hS]
  have hAD : D ≤ A := by dsimp only [A]; linarith only [hC,hD,hR,hS]
  have hAR : 8 * R ≤ A := by dsimp only [A]; linarith only [hC,hD,hR,hS]
  have hAS : 8 * S ≤ A := by dsimp only [A]; linarith only [hC,hD,hR,hS]
  refine ⟨R,S,A,hR,hS,hA,?_⟩
  filter_upwards [hmeet,hc₁,hc₂] with n hm h₁ h₂
  exact ⟨hm,hσ n,hτ n,h₁.trans (mul_le_mul_of_nonneg_right hAC (hτ n).le),
    h₂.trans (mul_le_mul_of_nonneg_right hAD (hσ n).le),by
      obtain ⟨z,hz⟩ := a_positive_overlap_has_a_common_point (μ n : Measure E4)
        (chartDisk c (i n) R ∩ chartDisk b (l n) S) _ (half_pos hp) hm
      have hx := every_point_of_a_chart_disk_reads_its_parent_radius c (i n) (hσ n) R z hz.1
      have hy := every_point_of_a_chart_disk_reads_its_parent_radius b (l n) (hτ n) S z hz.2
      rw [dist_comm] at hx
      change dist (c.inheritedCenters (i n)) (b.inheritedCenters (l n)) ≤
        A * (c.inheritedScales (i n) + b.inheritedScales (l n))
      linarith only [dist_triangle (c.inheritedCenters (i n)) z (b.inheritedCenters (l n)),hx,hy,
        mul_le_mul_of_nonneg_right hAR (hσ n).le,mul_le_mul_of_nonneg_right hAS (hτ n).le]⟩

def ExactJointBubbleScaleComparison : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀
    (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V),
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (εg δg E Q C₃ C₆ Csec : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < εg ∧ 0 < δg ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < Csec ∧
      ∀ (x₀ p : E4) (K₀ O U Kwin : Set E4) (θ : E4 → ℝ) (g : MetricField)
        (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
        (M E₀ d : ℝ) (source j : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ)
        (physical : ℕ → Measure E4) (pad : ℕ → FiniteMeasure E4) (Lpad : FiniteMeasure E4),
      let raw := fun n => nativeObservedEnergyDensity g (A (source n)) (J (source n))
      let e := fun n => nativeCutoffEnergyDensity K₀ θ g (A n) (J n)
      IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ → x₀ ∈ U →
      Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
      g x₀ = 1 → Measurable g →
      (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
      (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => g x i j) U) →
      (∀ x ∈ K₀, (g x).PosDef) →
      (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
      (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
      0 ≤ M → ActualB2150NativeProjectedEnvelope g U A J M →
      IsCompact Kwin → 0 < d → Metric.closedBall p d ⊆ interior Kwin →
      0 ≤ E₀ → (∀ n, (∫ x, e (source n) x) ≤ E₀) →
      StrictMono j → Tendsto Y atTop (𝓝 x₀) → Tendsto s atTop (𝓝 0) → (∀ n, 0 < s n) →
      0 < (Lpad : Measure E4) {p} → Tendsto pad atTop (𝓝 Lpad) →
      (∀ n, physical n = (volume : Measure E4).withDensity
        (fun x => ENNReal.ofReal (e (source (j n)) x))) →
      (∀ n, (pad n : Measure E4) =
        (Measure.map (actualLargeWeakLogInverseDilation (Y n) (s n)) (physical n)).restrict Kwin) →
      (∀ᶠ n in atTop, (fun x : E4 => Y n + s n • x) '' Kwin ⊆ U ∧
        ∀ B : Set E4, MeasurableSet B → B ⊆ Kwin →
          (pad n : Measure E4) B = ENNReal.ofReal
            (∫ x in (fun x : E4 => Y n + s n • x) '' B, raw (j n) x)) →
      (Lpad : Measure E4) Set.univ ≤ ENNReal.ofReal E₀ ∧
      let δp := PositiveAtomCut Lpad p εg
      δp = min ((Lpad : Measure E4) {p}).toReal (εg^2/2) ∧ 0 < δp ∧
      ENNReal.ofReal δp ≤ (Lpad : Measure E4) {p} ∧
      ∃ w : B2895NativeRetainedChildRead x₀ p Kwin U δp j Y s raw pad Lpad,
        let c := w.parameter
        let row := source ∘ c.physicalRow j
        let y := c.center Y s
        let ρ := c.scale s
        0 < c.retainedMass ∧ c.retainedMass < δp ∧
        (∀ n, ENNReal.ofReal (δp/2) ≤ (pad (c.observed n) : Measure E4)
          (Metric.closedBall p (c.observedRadius n))) ∧
        (∀ n, (∫ x in Metric.closedBall (0 : E4) (1/8),
          (ρ n)^4 * e (row n) (c.chart Y s n x)) = c.retainedMass) ∧
        B2903SameChildCompactWindows b X tr εg δg E Q C₃ C₆ Csec M c.retainedMass
          x₀ U g A J e row y ρ ∧
        B2903ActualCountableChildStages b X εg δg E Q C₃ C₆ Csec M x₀ U g A J e row y ρ ∧
        ∀ t : ℕ → ℕ, StrictMono t →
        ∃ (ν : Measure E4) (k : ℤ),
          RetainedQuantumOf b X δg E Q C₃ C₆ Csec M E₀ U g A J e source j Y s
            pad Lpad p d c t ν k ∧
          k < 0 ∧ 4 * Real.pi ^ 2 * (-(k : ℝ)) = (ν Set.univ).toReal ∧
          4 * Real.pi ^ 2 ≤ (ν Set.univ).toReal ∧
          ν Set.univ ≤ (Lpad : Measure E4) {p} ∧
          ((Lpad : Measure E4) {p}).toReal ≤ E₀ ∧
          let Aₚ := ((Lpad : Measure E4) {p}).toReal
          let Δ := Aₚ - 4 * Real.pi ^ 2 * (-(k : ℝ))
          0 ≤ Δ ∧
          ∃ seq : ℕ → ℕ,
            jointClockRead source j e raw Y s x₀ U Kwin pad Lpad p c seq ν k ∧
            physicalRetainedWithTail b X δg E Q C₃ C₆ Csec M E₀ U g A J e source j Y s
              pad Lpad p d c t ν k (fun r => r = seq ∧
                physicalAnnularLaw j Y s raw pad Kwin U c p r Δ) ∧
            ∀ (c₂ : B2895NativeRetainedChildParameters) (seq₂ : ℕ → ℕ) (ν₂ : Measure E4) (k₂ : ℤ),
              jointClockRead source j e raw Y s x₀ U Kwin pad Lpad p c₂ seq₂ ν₂ k₂ →
              ∀ a₁ a₂ : ℕ → ℕ, StrictMono a₁ → StrictMono a₂ →
              let i := seq ∘ a₁
              let l := seq₂ ∘ a₂
              c.parentAt ∘ i = c₂.parentAt ∘ l →
              let gap := jointCharge k + jointCharge k₂ - Aₚ
              0 < gap → jointScaleControl pad c c₂ i l gap

theorem the_actual_joint_parent_clock_controls_its_overlapping_bubble_scales :
    ExactJointBubbleScaleComparison := by
  classical
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro m b
  obtain ⟨X,tr,εg,δg,E,Q,C₃,C₆,Csec,hGraph,hClosed,hComplete,hε,hδ,hE,hQ,hC₃,hC₆,hCsec,hAtlas⟩ :=
    the_original_positive_atom_controls_its_actual_annular_defect m b
  refine ⟨X,tr,εg,δg,E,Q,C₃,C₆,Csec,hGraph,hClosed,hComplete,hε,hδ,hE,hQ,hC₃,hC₆,hCsec,?_⟩
  intro x₀ p K₀ O U Kwin θ g A J M E₀ d source j Y s physical pad Lpad raw e
    hK₀ hO hU hUO hOK hx₀ hθ hθBounds hθOne hgAt hgMeas hgCont hgSmooth hgPos
    hWeak hLp hM hForce hKwin hd hDisk hE₀ hCap hj hY hs hsPos hAtom hPadWeak hPhys hPad hRead
  obtain ⟨hTot,hCut,hδpos,hLower,w,hα,hαδ,hObs,hInner,hWindows,hCount,hChoose⟩ :=
    hAtlas x₀ p K₀ O U Kwin θ g A J M E₀ d source j Y s physical pad Lpad
      hK₀ hO hU hUO hOK hx₀ hθ hθBounds hθOne hgAt hgMeas hgCont hgSmooth hgPos
      hWeak hLp hM hForce hKwin hd hDisk hE₀ hCap hj hY hs hsPos hAtom hPadWeak hPhys hPad hRead
  refine ⟨hTot,hCut,hδpos,hLower,w,hα,hαδ,hObs,hInner,hWindows,hCount,?_⟩
  intro t ht
  obtain ⟨ν,k,hq,hneg,hpay,hfloor,hdom,hcap,hΔ,htail⟩ := hChoose t ht
  obtain ⟨seq,hjoint,hRet⟩ := the_retained_annular_witness_supplies_its_exact_clock
    x₀ Kwin (PositiveAtomCut Lpad p εg) raw physical w rfl hsPos hd hDisk hPhys hPad
    ht hneg hpay hfloor hdom htail
  refine ⟨ν,k,hq,hneg,hpay,hfloor,hdom,hcap,hΔ,seq,hjoint,hRet,?_⟩
  intro c₂ seq₂ ν₂ k₂ hb a₁ a₂ ha₁ ha₂ i l hclock
  exact the_two_retained_clocks_have_simultaneous_scale_control hjoint hb a₁ a₂ ha₁ ha₂ hclock

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``every_compact_read_on_the_retained_parent_chart
  let some (.thmInfo info) := env.find? decl | throwError "B2981 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasOneFinitePositivePhysicalEnergyMeasure.the_actual_closed_native_test_chart_has_its_protected_base_ball, 1),
    (``KnotHolonomy.ProofExecution20261113.OriginalRetainedQuantumIsChargedToItsOwnParentAtom.finite_chart_images_shrink_to_parent, 8),
    (``KnotHolonomy.ProofExecution20261113.OriginalRetainedQuantumIsChargedToItsOwnParentAtom.every_borel_subset_of_a_finite_test, 9)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2981 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2981_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2981 unexpected axioms {decl} {axs}"
  logInfo m!"B2981_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``the_retained_annular_witness_supplies_its_exact_clock
  let some (.thmInfo info) := env.find? decl | throwError "B2981 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``KnotHolonomy.ProofExecution20261113.OriginalRetainedChargeDeterminesItsPhysicalAnnularDefect.the_original_chart_test_preserves_the_exact_mass, 20),
    (``every_compact_read_on_the_retained_parent_chart, 17)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2981 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2981_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2981 unexpected axioms {decl} {axs}"
  logInfo m!"B2981_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``every_point_of_a_chart_disk_reads_its_parent_radius
  let some (.thmInfo info) := env.find? decl | throwError "B2981 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``the_parent_chart_has_its_actual_linear_dilation, 5)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2981 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2981_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2981 unexpected axioms {decl} {axs}"
  logInfo m!"B2981_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``a_positive_overlap_forces_one_scale_comparison
  let some (.thmInfo info) := env.find? decl | throwError "B2981 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``compact_atomless_reads_have_a_uniform_small_ball_cover, 10),
    (``a_positive_overlap_has_a_common_point, 4),
    (``every_point_of_a_chart_disk_reads_its_parent_radius, 6),
    (``the_parent_chart_has_its_actual_linear_dilation, 5)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2981 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2981_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2981 unexpected axioms {decl} {axs}"
  logInfo m!"B2981_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``the_same_parent_clock_forces_a_fixed_positive_overlap
  let some (.thmInfo info) := env.find? decl | throwError "B2981 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``KnotHolonomy.ProofExecution20261113.OriginalRetainedChargeDeterminesItsPhysicalAnnularDefect.outer_and_inner_radii_exhaust_the_original_masses, 8),
    (``d231_closed_eventual_upper, 7),
    (``finite_parent_intersection_mass, 4),
    (``the_original_chart_disk_is_measurable, 3)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2981 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2981_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2981 unexpected axioms {decl} {axs}"
  logInfo m!"B2981_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``the_two_retained_clocks_have_simultaneous_scale_control
  let some (.thmInfo info) := env.find? decl | throwError "B2981 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``the_same_parent_clock_forces_a_fixed_positive_overlap, 17),
    (``a_positive_overlap_forces_one_scale_comparison, 16),
    (``a_positive_overlap_has_a_common_point, 4),
    (``every_point_of_a_chart_disk_reads_its_parent_radius, 6)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2981 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2981_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2981 unexpected axioms {decl} {axs}"
  logInfo m!"B2981_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``the_actual_joint_parent_clock_controls_its_overlapping_bubble_scales
  let some (.thmInfo info) := env.find? decl | throwError "B2981 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``KnotHolonomy.ProofExecution20261113.OriginalRetainedChargeDeterminesItsPhysicalAnnularDefect.the_original_positive_atom_controls_its_actual_annular_defect, 2),
    (``the_retained_annular_witness_supplies_its_exact_clock, 46),
    (``the_two_retained_clocks_have_simultaneous_scale_control, 26)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2981 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2981_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2981 unexpected axioms {decl} {axs}"
  logInfo m!"B2981_STD3 {decl} {axs}"

#print axioms the_actual_joint_parent_clock_controls_its_overlapping_bubble_scales
end KnotHolonomy.ProofExecution20261113.OriginalJointPhysicalBubbleChargesControlRelativeScales
