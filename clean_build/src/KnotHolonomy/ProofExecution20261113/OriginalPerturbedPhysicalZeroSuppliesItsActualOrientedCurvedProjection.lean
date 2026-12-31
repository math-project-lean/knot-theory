import Lean
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
import KnotHolonomy.ProofExecution20261113.OriginalCurvedCoulombCutHasItsActualCombinedWeakEquation
import KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows
import KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationCenteredNativeWeakRowsSupport
import KnotHolonomy.ProofExecution20261113.OriginalScalarAxisTestsKeepTheirActualCoverSelfDuality
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
import KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
import KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle Module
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
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 950000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball ClosedBall μ MetricField)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open scoped Matrix Matrix.Norms.Elementwise MatrixOrder

namespace KnotHolonomy.ProofExecution20261113.OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection
universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

open private mem_nativeEndRegion original_b2238_regions_supply_their_actual_uncut_b2481_reads from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open private pointTensorOfReadout pointTensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private axis physical_volume_coefficient_in_actual_axes native_ambient_inclusion_orientation_ne_zero
    hodge_in_physical_axes from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
open private cover_gram_is_metric_gram from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients

abbrev E4 := OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4
abbrev LocalAdjoint := ASDAdjoint.AdjointModel

def endRead (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool)
    (z : PhysicalBodyRead S) (q : NativeP S) : ActualReadVector := by
  classical
  exact if q ∈ nativeEndRegion S.completion side then z q else 0

private theorem support_of_Lp_limit {M Y : Type*} [MeasurableSpace M]
    [NormedAddCommGroup Y] {μ₀ : Measure M} (P : M → Prop)
    (a : ℕ → Lp Y 2 μ₀) (b : Lp Y 2 μ₀)
    (ha : ∀ n, ∀ᵐ q ∂μ₀, P q → a n q = 0) (hb : Tendsto a atTop (𝓝 b)) :
    ∀ᵐ q ∂μ₀, P q → b q = 0 := by
  obtain ⟨r,_,hr⟩ := (tendstoInMeasure_of_tendsto_Lp hb).exists_seq_tendsto_ae
  filter_upwards [hr,ae_all_iff.mpr ha] with q hq h
  intro hP
  have h0 : Tendsto (fun n => a (r n) q) atTop (𝓝 (0 : Y)) :=
    tendsto_const_nhds.congr (fun n => (h (r n) hP).symm)
  exact tendsto_nhds_unique hq h0

private theorem actual_mark (S : ASDSetup.Raw.{u} disk ν omega) (q : NativeP S) :
    ActiveEnd S q ↔ q ∈ nativeEndRegion S.completion true ∨
      q ∈ nativeEndRegion S.completion false := by
  constructor
  · rintro ⟨e,t,ht,hp,he⟩
    have hm := (mem_nativeEndRegion S.completion e q).mpr ⟨t,hp,ht,he.symm⟩
    cases e with
    | true => exact Or.inl hm
    | false => exact Or.inr hm
  · rintro (hk|hu)
    · obtain ⟨t,hp,ht,he⟩ := (mem_nativeEndRegion S.completion true q).mp hk
      exact ⟨true,t,ht,hp,he.symm⟩
    · obtain ⟨t,hp,ht,he⟩ := (mem_nativeEndRegion S.completion false q).mp hu
      exact ⟨false,t,ht,hp,he.symm⟩

def originalReadBalance (S : ASDSetup.Raw.{u} disk ν omega)
    (p z d : PhysicalBodyRead S) : Prop :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  let region := nativeEndRegion S.completion
  Disjoint (region false) (region true) ∧
  p + z + d = 0 ∧
  ∀ᵐ q ∂S.measure,
    (¬ ActiveEnd S q → z q = 0) ∧ (ActiveEnd S q → d q = 0) ∧
    (∀ e, q ∉ region e → endRead S e z q = 0) ∧
    endRead S true z q + endRead S false z q = z q ∧
    p q + (endRead S true z q + endRead S false z q + d q) = 0

private theorem balance_of_limits (S : ASDSetup.Raw.{u} disk ν omega)
    (hG : S.GeometryConditions) (p z d : PhysicalBodyRead S)
    (zn dn : ℕ → PhysicalBodyRead S) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    (∀ n, ∀ᵐ q ∂S.measure, ¬ ActiveEnd S q → zn n q = 0) →
    (∀ n, ∀ᵐ q ∂S.measure, ActiveEnd S q → dn n q = 0) →
    Tendsto zn atTop (𝓝 z) → Tendsto dn atTop (𝓝 d) →
    p + z + d = 0 → originalReadBalance S p z d := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hz hd hzt hdt hzero
  obtain ⟨_,hdis,_⟩ :=
    original_b2238_regions_supply_their_actual_uncut_b2481_reads S hG
  have hz' := support_of_Lp_limit (fun q => ¬ ActiveEnd S q) zn z hz hzt
  have hd' := support_of_Lp_limit (ActiveEnd S) dn d hd hdt
  refine ⟨hdis,hzero,?_⟩
  have h0 : (fun q => (p + z + d) q) =ᵐ[S.measure] fun _ => (0 : ActualReadVector) := by
    rw [hzero]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [hz',hd',Lp.coeFn_add p z,Lp.coeFn_add (p+z) d,h0] with q hzq hdq hadd htotal hq
  refine ⟨hzq,hdq,fun e he => by simp [endRead,he],?_⟩
  have hsplit : endRead S true z q + endRead S false z q = z q := by
    by_cases hk : q ∈ nativeEndRegion S.completion true
    · have hu : q ∉ nativeEndRegion S.completion false :=
        fun hu => Set.disjoint_left.mp hdis hu hk
      simp [endRead,hk,hu]
    by_cases hu : q ∈ nativeEndRegion S.completion false
    · simp [endRead,hk,hu]
    have hcore : ¬ ActiveEnd S q :=
      fun ha => ((actual_mark S q).mp ha).elim hk hu
    simp [endRead,hk,hu,hzq hcore]
  refine ⟨hsplit,?_⟩
  change (p+z) q = p q + z q at hadd
  change (p+z+d) q = (p+z) q + d q at htotal
  rw [hsplit,← add_assoc,← hadd,← htotal]
  exact hq

def ExpectedActualBodyAndMarkedEndsB3020 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ (X : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0),
      (∀ i q, q ∈ tsupport (X i).ζ → ¬ ActiveEnd S q) →
      ∃ (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
        sharpBodyTable S X value further D Ω ∧
        ∀ («Π₀» : FamilyAt K) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
          (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ)
          (b : Coefficients) (x : S.Configuration) (a : ℕ → ActualCore S)
          (y : ℕ → EquationSpace S) (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
          0 ≤ γ → γ < 1 → smallSelection γ path ε C M L B →
          actualFullZeroTrace S «Π₀» V path γ ε C M L B Ω b x a y F W →
          ∃ (H : ASDClosedGraph.TwoForm S.bundle)
            (p z d : PhysicalBodyRead S) (zn : ℕ → PhysicalBodyRead S),
            sameNativeWeakCurvature S x H ∧
            ((fun q => p q) =ᵐ[S.measure] readOriginalFullCurvature S
              (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric H)) ∧
            (∀ n, (fun q => zn n q) =ᵐ[S.measure] readOriginalFullCurvature S
              (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (W n))) ∧
            Tendsto zn atTop (𝓝 z) ∧ Tendsto (fun n => Ω (a n) b) atTop (𝓝 d) ∧
            originalReadBalance S p z d

theorem the_same_zero_trace_has_its_actual_two_marked_ends_and_body :
    ExpectedActualBodyAndMarkedEndsB3020.{u} := by
  classical
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hν hG hN hFlat hFrames X value further hInt
  obtain ⟨D,Ω,htable,hzero⟩ :=
    the_original_forced_body_has_its_actual_global_energy_control S hν hG hN hFlat hFrames X value further hInt
  refine ⟨D,Ω,htable,?_⟩
  intro «Π₀» V path γ ε C M L B b x a y F W hγ hγ1 hsel htr
  obtain ⟨H,κ,f,p,z,d,fn,zn,hH,_,_,_,hp,hfn,hzn,_,hz,hd,hbal,_⟩ :=
    hzero «Π₀» V path γ ε C M L B b x a y F W hγ hγ1 hsel htr
  refine ⟨H,p,z,d,zn,hH,hp,hzn,hz,hd,?_⟩
  refine balance_of_limits S hG p z d zn (fun n => Ω (a n) b) ?_ ?_ hz hd hbal
  · intro n
    obtain ⟨A,R,D₀,d₀,_,hl,hs,_⟩ := htr.2 n
    exact (actual_integrated_end_control S hG «Π₀» V path γ ε C M L B
      (a n) R (F n) (W n) (fn n) (zn n) hsel hl hs (hfn n) (hzn n)).1
  · intro n
    obtain ⟨A,T,H',_,_,_,_,_,_,_,hoff⟩ := htable.2.2 (a n)
    exact hoff b

def axisOrder (σ : ℝ) : Equiv.Perm (Fin 4) := by
  classical
  exact if σ = 1 then Equiv.refl _ else Equiv.swap 0 1

def chartTurn (σ : ℝ) : E4 ≃ₗᵢ[ℝ] E4 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (axisOrder σ)

def sample (c : E4) (r σ : ℝ) (x : E4) := c + r • chartTurn σ x

private theorem turn_axis (σ : ℝ) (i : Fin 4) :
    chartTurn σ (axis i) = axis (axisOrder σ i) := by
  classical
  ext k
  simp only [chartTurn,LinearIsometryEquiv.piLpCongrLeft_apply]
  change axis i ((axisOrder σ).symm k) = axis (axisOrder σ i) k
  simp [axis,EuclideanSpace.single_apply,Equiv.symm_apply_eq,Equiv.eq_symm_apply]

private theorem axis_is_original (i : Fin 4) :
    axis i = EuclideanSpace.basisFun (Fin 4) ℝ i := by
  simp only [axis,EuclideanSpace.basisFun_apply]

private theorem det_swap_columns (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (M.submatrix id (Equiv.swap 0 1)).det = -M.det := by
  have h : M.submatrix id (Equiv.swap 0 1) =
      (M.transpose.submatrix (Equiv.swap 0 1) id).transpose := rfl
  rw [h,Matrix.det_transpose,Matrix.det_permute,
    Equiv.Perm.sign_swap (show (0 : Fin 4) ≠ 1 by decide)]
  simp

private theorem turn_selects_positive (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (c d : ℝ) (hd : 0 < d) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (h : c * M.det = σ * d) :
    0 < c * (M.submatrix id (axisOrder σ)).det := by
  rcases hσ with rfl|rfl
  · have he : M.submatrix id (axisOrder 1) = M := by
      simp [axisOrder]
    rw [he,h,one_mul]
    exact hd
  · have he : axisOrder (-1) = Equiv.swap 0 1 := by norm_num [axisOrder]
    rw [he,det_swap_columns,mul_neg,h]
    linarith

def axisGram (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (s : Completion.Surface disk) (σ : ℝ) (w : E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let gC := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s)
  (CovariantSobolev.metricGram gC w).submatrix (axisOrder σ) (axisOrder σ)

private theorem axisGram_pos (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (s : Completion.Surface disk) (σ : ℝ) (w : E4) : (axisGram S hG s σ w).PosDef := by
  let gC := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s)
  exact (CFCMetricReadout.metricGram_posDef gC w).submatrix (axisOrder σ).injective

private theorem axisGram_smooth (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (s : Completion.Surface disk) (c : E4) (r σ : ℝ) (i j : Fin 4) :
    ContDiff ℝ ∞ (fun x => axisGram S hG s σ (sample c r σ x) i j) := by
  let gC := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s)
  let a := axis (axisOrder σ i)
  let b := axis (axisOrder σ j)
  have he : (fun z => axisGram S hG s σ z i j) =
      (fun z => originalCoverMetricLinear gC z a b) := by
    funext z
    exact (congrFun (congrFun (cover_gram_is_metric_gram gC z) (axisOrder σ i)) (axisOrder σ j)).symm
  have h1 : ContDiff ℝ ∞ (fun z => axisGram S hG s σ z i j) := by
    rw [he]
    exact original_cover_metric_pairing_smooth gC a b
  have h2 : ContDiff ℝ ∞ (sample c r σ) :=
    contDiff_const.add ((chartTurn σ).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.const_smul r)
  exact h1.comp h2

abbrev atCover (S : ASDSetup.Raw.{u} disk ν omega) (s : Completion.Surface disk) :=
  ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart

def actualOrdered (S : ASDSetup.Raw.{u} disk ν omega) (s : Completion.Surface disk)
    (H : ASDClosedGraph.TwoForm S.bundle) (w : ↥(atCover S s)) (i j : Fin 4) : LocalAdjoint := by
  let C := S.atlas.charts s
  let q := ASDAdjoint.coverPoint ν C.chart w
  let e := ASDAdjoint.coverTangent ν C.chart w
  exact C.fiberIsometry w (H q ![e (axis i),e (axis j)])

def decodedSlot (S : ASDSetup.Raw.{u} disk ν omega) (s : Completion.Surface disk)
    (w : ↥(atCover S s)) (i j : Fin 4) (b : ActualReadVector) : LocalAdjoint := by
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  let C := S.atlas.charts s
  let q := ASDAdjoint.coverPoint ν C.chart w
  let e := ASDAdjoint.coverTangent ν C.chart w
  let T := pointTensorOfReadout S.bundle S.adjoint S.metricData.metric q 2
  exact C.fiberIsometry w (T b ![e (axis i),e (axis j)])

private theorem decode_sum (S : ASDSetup.Raw.{u} disk ν omega) (s : Completion.Surface disk)
    (H : ASDClosedGraph.TwoForm S.bundle) (w : ↥(atCover S s)) (i j : Fin 4)
    (k a d : ActualReadVector)
    (h : readOriginalFullCurvature S H (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart w) +
      (k + a + d) = 0) :
    actualOrdered S s H w i j + (decodedSlot S s w i j k + decodedSlot S s w i j a +
      decodedSlot S s w i j d) = 0 := by
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  let C := S.atlas.charts s
  let q := ASDAdjoint.coverPoint ν C.chart w
  let e := ASDAdjoint.coverTangent ν C.chart w
  let T := pointTensorOfReadout S.bundle S.adjoint S.metricData.metric q 2
  let A : ASDAdjoint.CovariantTensor S.bundle 2 := fun q => (H q).toContinuousMultilinearMap
  have hrd : T (readOriginalFullCurvature S H q) = A q := by
    have h0 := unweighted_tensor_readout ASDDomains.coefficientBasis S.metricData.metric A q
    change T (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
      ASDDomains.coefficientBasis (fun _ => 1) A q) = A q
    rw [h0]
    exact pointTensor_readout S.bundle S.adjoint S.metricData.metric q 2 (A q)
  change readOriginalFullCurvature S H q + (k + a + d) = 0 at h
  have hh := congrArg (fun b => T b) h
  rw [map_add,map_add,map_add,hrd,map_zero] at hh
  have hev := congrArg (fun F => C.fiberIsometry w (F ![e (axis i),e (axis j)])) hh
  simp only [ContinuousMultilinearMap.add_apply,ContinuousMultilinearMap.zero_apply,
    map_add,map_zero] at hev
  exact hev

def coverSign (S : ASDSetup.Raw.{u} disk ν omega) (s : Completion.Surface disk)
    (w : ↥(atCover S s)) : ℝ := by
  classical
  let C := S.atlas.charts s
  let q := ASDAdjoint.coverPoint ν C.chart w
  exact if 0 < ASDGeometry.orientationForm S.completion q
    (fun i => ASDAdjoint.coverTangent ν C.chart w (axis i)) then (1 : ℝ) else -1

private theorem single_orientation (S : ASDSetup.Raw.{u} disk ν omega)
    (hG : S.GeometryConditions) (s : Completion.Surface disk) (c : E4) (R : ℝ)
    (hR : 0 < R)
    (hU : Metric.closedBall c R ⊆ ASDGeometry.uniformizingSource S.completion ν
      (S.atlas.charts s).chart) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ w : ↥(atCover S s), w.val ∈ Metric.ball c R → coverSign S s w = σ := by
  classical
  let U := ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart
  obtain ⟨_,_,_,_,_,_,f,hf,hpm,haxis,_⟩ :=
    OriginalScalarAxisTestsKeepTheirActualCoverSelfDuality.the_original_scalar_axis_tests_keep_their_actual_cover_self_duality
      S hG s
  have hsub : Metric.ball c R ⊆ U := Metric.ball_subset_closedBall.trans hU
  have hc : c ∈ Metric.ball c R := Metric.mem_ball_self hR
  have hc' := hpm c (hsub hc)
  have hcont : ContinuousOn f (Metric.ball c R) := hf.continuousOn.mono hsub
  have hconn : IsPreconnected (Metric.ball c R) := (convex_ball c R).isPreconnected
  have hne : ∀ x ∈ Metric.ball c R, f x ≠ 0 := by
    intro x hx
    rcases hpm x (hsub hx) with h|h <;> rw [h] <;> norm_num
  refine ⟨f c,hc',?_⟩
  intro w hw
  have hread : coverSign S s w = f w.val := by
    rw [haxis w]
    simp only [coverSign,axis_is_original]
  rw [hread]
  have hno (x y : E4) (hx : x ∈ Metric.ball c R) (hy : y ∈ Metric.ball c R)
      (h₁ : f x = -1) (h₂ : f y = 1) : False := by
    obtain ⟨z,hz,he⟩ := hconn.intermediate_value hx hy hcont
      (show (0 : ℝ) ∈ Set.Icc (f x) (f y) from ⟨by rw [h₁]; norm_num, by rw [h₂]; norm_num⟩)
    exact hne z hz he
  rcases hpm w.val (hsub hw) with h₀|h₀ <;> rcases hc' with h₁|h₁
  · exact h₀.trans h₁.symm
  · exact (hno c w.val hc hw h₁ h₀).elim
  · exact (hno w.val c hw hc h₀ h₁).elim
  · exact h₀.trans h₁.symm

private theorem positive_columns (S : ASDSetup.Raw.{u} disk ν omega)
    (hG : S.GeometryConditions) (s : Completion.Surface disk) (H : ASDClosedGraph.TwoForm S.bundle)
    (w : ↥(atCover S s)) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hs : coverSign S s w = σ) :
    ∀ l : Fin 6,
      positiveProjectedPair (axisGram S hG s σ w.val)
        (nativePairRead (fun i j => actualOrdered S s H w (axisOrder σ i) (axisOrder σ j))) l =
      actualOrdered S s (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric H) w
        (axisOrder σ (ASDGeometry.pairFirst l)) (axisOrder σ (ASDGeometry.pairSecond l)) := by
  classical
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  let g := S.metricData.metric
  let C := S.atlas.charts s
  let q := ASDAdjoint.coverPoint ν C.chart w
  let f := C.fiberIsometry w
  let gC := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s)
  let gram := CovariantSobolev.metricGram gC
  let perm := axisOrder σ
  have hTan := same_original_normal_cover_tangent_equiv G ν S.metricData hG.metric s
  rw [← hG.atlasReduction.1 s] at hTan
  obtain ⟨e,he⟩ := hTan w
  let v := fun i => e (axis i)
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    fun i j => (ASDGeometry.tangentCoordinates G q (v j)).ofLp i
  let A : Matrix (Fin 4) (Fin 4) ℝ := fun i j => g.tensor q (v i) (v j)
  have hAg : A = gram w.val := by
    funext i j
    change g.tensor q (e (axis i)) (e (axis j)) = _
    rw [he,he,← show originalCoverMetricLinear gC w.val (axis i) (axis j) = gram w.val i j from
      congrFun (congrFun (cover_gram_is_metric_gram gC w.val) i) j]
    rw [original_cover_metric_linear_value]
    exact actual_raw_original_metric_is_same_bundled_cover_pullback S hG s w (axis i) (axis j)
  have hA : A.PosDef := hAg.symm ▸ CFCMetricReadout.metricGram_posDef gC w.val
  have hsign : (if 0 < ASDGeometry.orientationForm G q v then (1:ℝ) else -1) = σ := by
    simpa only [coverSign,v,he,C,q,G] using hs
  have hOrient : ASDGeometry.volumeCoefficient G g q * M.det = σ * Real.sqrt A.det := by
    rw [← hsign]
    exact physical_volume_coefficient_in_actual_axes G g q e hA
      (native_ambient_inclusion_orientation_ne_zero G q)
  let e' := (chartTurn σ).toContinuousLinearEquiv.trans e
  let v' := fun i => e' (axis i)
  let M' : Matrix (Fin 4) (Fin 4) ℝ :=
    fun i j => (ASDGeometry.tangentCoordinates G q (v' j)).ofLp i
  let A' : Matrix (Fin 4) (Fin 4) ℝ := fun i j => g.tensor q (v' i) (v' j)
  have hv (i : Fin 4) : v' i = v (perm i) := congrArg e (turn_axis σ i)
  have hM : M' = M.submatrix id perm := by funext i j; simp only [M',M,hv,Matrix.submatrix_apply,id]
  have hA' : A' = axisGram S hG s σ w.val := by
    have hA0 : A' = A.submatrix perm perm := by funext i j; simp only [A',A,hv,Matrix.submatrix_apply]
    rw [hA0,hAg]
    rfl
  have hPos : A'.PosDef := hA'.symm ▸ axisGram_pos S hG s σ w.val
  have hV : 0 < ASDGeometry.volumeCoefficient G g q * M'.det := by
    rw [hM]
    exact turn_selects_positive σ hσ _ _ (Real.sqrt_pos.mpr hA.det_pos) M hOrient
  have hp := physical_volume_coefficient_in_actual_axes G g q e' hPos
    (native_ambient_inclusion_orientation_ne_zero G q)
  have hh : ASDGeometry.volumeCoefficient G g q * M'.det = 1 * Real.sqrt A'.det := by
    change ASDGeometry.volumeCoefficient G g q * M'.det =
      (if 0 < ASDGeometry.orientationForm G q v' then (1:ℝ) else -1) * Real.sqrt A'.det at hp
    split_ifs at hp
    · exact hp
    · linarith [Real.sqrt_nonneg A'.det]
  have hcol (i : Fin 4) : v' i = ASDAdjoint.coverTangent ν C.chart w (axis (perm i)) :=
    (hv i).trans (he _)
  let a := fun i => v' (ASDGeometry.pairFirst i)
  let b := fun i => v' (ASDGeometry.pairSecond i)
  have hslot (B : ASDClosedGraph.TwoForm S.bundle) (k : Fin 6) :
      actualOrdered S s B w (axisOrder σ (ASDGeometry.pairFirst k))
        (axisOrder σ (ASDGeometry.pairSecond k)) = f (B q ![a k,b k]) := by
    change _ = f (B q ![v' _,v' _])
    rw [hcol,hcol]
    rfl
  intro l
  have ht := hodge_in_physical_axes G g q e' (H q) hPos 1 hh l
  change ASDGeometry.hodgeAt G g q (H q) ![a l,b l] = (1 : ℝ) •
    ∑ k : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient A' l k •
      H q ![a k,b k] at ht
  rw [one_smul] at ht
  unfold positiveProjectedPair nativePairRead
  simp only [hslot,← hA']
  change (1 / 2 : ℝ) • (f (H q ![a l,b l]) + _) =
    f ((1 / 2 : ℝ) • (H q ![a l,b l] + ASDGeometry.hodgeAt G g q (H q) ![a l,b l]))
  rw [ht]
  simp only [map_smul,map_add,map_sum]

def localSlot (S : ASDSetup.Raw.{u} disk ν omega) (s : Completion.Surface disk)
    (σ : ℝ) (b : NativeP S → ActualReadVector) (x : E4) : PairValues := by
  classical
  exact fun i => if hx : x ∈ atCover S s then
    let w : ↥(atCover S s) := ⟨x,hx⟩
    decodedSlot S s w (axisOrder σ (ASDGeometry.pairFirst i))
      (axisOrder σ (ASDGeometry.pairSecond i)) (b (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart w))
    else 0

def scaledSlot (S : ASDSetup.Raw.{u} disk ν omega) (s : Completion.Surface disk)
    (c : E4) (r σ : ℝ) (b : NativeP S → ActualReadVector) (x : E4) : PairValues :=
  r ^ 2 • localSlot S s σ b (sample c r σ x)

private theorem pointwise_transfer (S : ASDSetup.Raw.{u} disk ν omega)
    (hG : S.GeometryConditions) (s : Completion.Surface disk) (H : ASDClosedGraph.TwoForm S.bundle)
    (t : E4) (ht : t ∈ atCover S s) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hs : coverSign S s ⟨t,ht⟩ = σ)
    (z d : PhysicalBodyRead S)
    (h : let q := ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨t,ht⟩
         readOriginalFullCurvature S (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric H) q +
           (endRead S true z q + endRead S false z q + d q) = 0) :
    ∀ i, positiveProjectedPair (axisGram S hG s σ t)
      (nativePairRead (fun i j => actualOrdered S s H ⟨t,ht⟩ (axisOrder σ i) (axisOrder σ j))) i +
      (localSlot S s σ (endRead S true z) t + localSlot S s σ (endRead S false z) t +
        localSlot S s σ (fun q => d q) t) i = 0 := by
  classical
  intro i
  rw [positive_columns S hG s H ⟨t,ht⟩ σ hσ hs i]
  simp only [localSlot,dif_pos ht,Pi.add_apply]
  let q := ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨t,ht⟩
  exact decode_sum S s (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric H)
    ⟨t,ht⟩ _ _ (endRead S true z q) (endRead S false z q) (d q) h

private theorem affine_turn_preserves (σ : ℝ) : MeasurePreserving (chartTurn σ) μ μ := by
  let T := chartTurn σ
  have h : MeasurePreserving T volume volume := T.measurePreserving
  have he : T ⁻¹' Ball = Ball := by
    ext x
    simp [Ball,Metric.mem_ball,dist_zero_right,T.norm_map]
  refine ⟨h.measurable,?_⟩
  change Measure.map T ((volume : Measure E4).restrict Ball) = volume.restrict Ball
  calc
    _ = Measure.map T ((volume : Measure E4).restrict (T ⁻¹' Ball)) := by rw [he]
    _ = (Measure.map T volume).restrict Ball := by
      rw [Measure.restrict_map h.measurable Metric.isOpen_ball.measurableSet]
    _ = volume.restrict Ball := by rw [h.map_eq]

private theorem pull_affine (c : E4) (r σ : ℝ) (hr : 0 < r) :
    let τ := (volume : Measure E4).restrict (Metric.closedBall c r)
    (∀ f : E4 → LocalAdjoint, MemLp f 2 τ →
      MemLp (fun x => r ^ 2 • f (sample c r σ x)) 2 μ) ∧
    (∀ P : E4 → Prop, (∀ᵐ w ∂τ, P w) → ∀ᵐ x ∂μ, P (sample c r σ x)) := by
  intro τ
  let T := fun x : E4 => c + r • x
  have hsub : T '' Ball ⊆ Metric.closedBall c r := by
    rintro _ ⟨x,hx,rfl⟩
    have hxn : ‖x‖ < 1 := by simpa [Ball,Metric.mem_ball,dist_zero_right] using hx
    rw [Metric.mem_closedBall,dist_eq_norm]
    simp only [T,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_lt_of_lt_one_right hr hxn).le
  have hρ := affine_turn_preserves σ
  have ht := OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap.the_actual_affine_overlap_measure_has_its_fourth_power_factor
    c r Ball hr Metric.isOpen_ball.measurableSet
  have hmp : MeasurePreserving T μ
      (ENNReal.ofReal ((r^4)⁻¹) • (volume : Measure E4).restrict (T '' Ball)) := ⟨ht.1.measurable,ht.2.2.1⟩
  constructor
  · intro f hf
    have h₀ := hf.mono_measure (Measure.restrict_mono hsub le_rfl)
    have h₁ := (h₀.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving hmp
    exact (h₁.comp_measurePreserving hρ).const_smul (r ^ 2)
  · intro P hp
    have him : ∀ᵐ y ∂(volume : Measure E4).restrict (T '' Ball), P y :=
      (ae_mono (Measure.restrict_mono hsub le_rfl)) hp
    have hs : ∀ᵐ y ∂(ENNReal.ofReal ((r^4)⁻¹) • (volume : Measure E4).restrict (T '' Ball)), P y :=
      (Measure.absolutelyContinuous_of_le_smul (le_refl _)).ae_le him
    exact hρ.quasiMeasurePreserving.ae (hmp.quasiMeasurePreserving.ae hs)

private theorem pull_cover_balance (S : ASDSetup.Raw.{u} disk ν omega)
    (hG : S.GeometryConditions) (s : Completion.Surface disk)
    (c : E4) (R : ℝ) (hc : ASDGeometry.normalProjection c = 0)
    (hR : 0 < R) (hClosed : Metric.closedBall c R ⊆
      ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart)
    (H : ASDClosedGraph.TwoForm S.bundle) (p z d : PhysicalBodyRead S) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    ((fun q => p q) =ᵐ[S.measure] readOriginalFullCurvature S
      (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric H)) →
    originalReadBalance S p z d →
    ∀ᵐ t ∂(volume : Measure E4).restrict (Metric.ball c R), ∃ ht : t ∈ atCover S s,
      let q := ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨t,ht⟩
      readOriginalFullCurvature S (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric H) q +
        (endRead S true z q + endRead S false z q + d q) = 0 := by
  let G := S.completion
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hp hbal
  let C := (S.atlas.charts s).chart
  let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s)
  let μ₀ := ((volume : Measure E4).restrict (Metric.ball c R)).withDensity (fun t => ENNReal.ofReal (ρ t))
  let W : Set (NativeP S) := {q | q.val ∈ C.chart.target ∧ dist (C.chart.symm q.val) c < R}
  let b := readOriginalFullCurvature S (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric H)
  obtain ⟨_,hsm,hpos,_,q,hq,heq,hoff⟩ :=
    MeasureSupport.the_same_original_centered_cover_ball_has_its_actual_full_physical_packet
      S hG s c R hc hR hClosed
  have hQ : MeasurePreserving q μ₀ (S.measure.restrict W) := ⟨hq,heq⟩
  have hz : ∀ᵐ y ∂S.measure, b y + (endRead S true z y + endRead S false z y + d y) = 0 := by
    filter_upwards [hp,hbal.2.2] with y hy h
    change p y = b y at hy
    rw [← hy]
    exact h.2.2.2.2
  have hz' : ∀ᵐ y ∂S.measure.restrict W, b y + (endRead S true z y + endRead S false z y + d y) = 0 :=
    ae_restrict_of_ae hz
  have hflat : (volume : Measure E4).restrict (Metric.ball c R) ≪ μ₀ := by
    apply withDensity_absolutelyContinuous' (hsm.continuous.measurable.ennreal_ofReal.aemeasurable)
    exact Eventually.of_forall fun t => ne_of_gt (ENNReal.ofReal_pos.mpr (hpos t))
  apply hflat.ae_le
  filter_upwards [hoff,hQ.quasiMeasurePreserving.ae hz'] with t ht hs
  obtain ⟨ht,_,htq⟩ := ht
  refine ⟨ht,?_⟩
  change b (q t) + (endRead S true z (q t) + endRead S false z (q t) + d (q t)) = 0 at hs
  rw [htq] at hs
  exact hs

def originalRawSlot (S : ASDSetup.Raw.{u} disk ν omega) (s : Completion.Surface disk)
    (H : ASDClosedGraph.TwoForm S.bundle) (i j : Fin 4) (t : E4) : LocalAdjoint := by
  classical
  exact if ht : t ∈ atCover S s then actualOrdered S s H ⟨t,ht⟩ i j else 0

private theorem raw_slots_memLp (S : ASDSetup.Raw.{u} disk ν omega)
    (hG : S.GeometryConditions) (x : S.Configuration) (H : ASDClosedGraph.TwoForm S.bundle)
    (hH : sameNativeWeakCurvature S x H)
    (s : Completion.Surface disk) (c : E4) (R r : ℝ) (hc : ASDGeometry.normalProjection c = 0)
    (hr : 0 < r) (hrR : r < R)
    (hClosed : Metric.closedBall c R ⊆
      ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) :
    ∀ i j, MemLp (originalRawSlot S s H i j) 2 ((volume : Measure E4).restrict (Metric.closedBall c r)) := by
  classical
  let G := S.completion
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (NativeP S) := borel _
  let K₀ := Metric.closedBall c r
  let U₀ := Metric.ball c r
  obtain ⟨a,da,Fref,BC,L,_,_,_,_,_,_,_,_,hA,hD,hread,_⟩ :=
    the_same_original_completed_configuration_supplies_its_actual_centered_cover_weak_rows
      S hG x H hH s c R hc (hr.trans hrR) hClosed K₀ U₀ U₀ (fun _ => 1)
      (isCompact_closedBall c r) (Metric.closedBall_subset_ball hrR)
      Metric.isOpen_ball Metric.ball_subset_closedBall Subset.rfl
      continuous_const (fun _ _ => ⟨zero_le_one,le_rfl⟩) (fun _ _ => rfl)
  intro i j
  have hslot := OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau.the_actual_native_weak_curvature_has_its_local_l2_read
    K₀ _ _ hA hD i j
  refine MemLp.ae_eq ?_ hslot
  filter_upwards [hread] with t ht
  obtain ⟨ht,hh⟩ := ht
  have ht' : t ∈ atCover S s := ht
  rw [originalRawSlot,dif_pos ht']
  exact hh i j

private theorem scale_projection (A : Matrix (Fin 4) (Fin 4) ℝ)
    (r : ℝ) (b : PairValues) (i : Fin 6) :
    positiveProjectedPair A (fun k => r ^ 2 • b k) i =
      r ^ 2 • positiveProjectedPair A b i := by
  unfold positiveProjectedPair
  rw [smul_comm (r ^ 2) (1 / 2 : ℝ)]
  apply congrArg (fun v : LocalAdjoint => (1 / 2 : ℝ) • v)
  rw [smul_add,Finset.smul_sum]
  apply congrArg (fun v : LocalAdjoint => r ^ 2 • b i + v)
  apply Finset.sum_congr rfl
  intro k _
  exact smul_comm _ _ _

def ExpectedActualOrientedAxisProjectionB3020 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    ∀ (hG : S.GeometryConditions) (x : S.Configuration) (H : ASDClosedGraph.TwoForm S.bundle)
      (p z d : PhysicalBodyRead S),
      sameNativeWeakCurvature S x H →
      ((fun q => p q) =ᵐ[S.measure] readOriginalFullCurvature S
        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric H)) →
      originalReadBalance S p z d →
      ∀ (s : Completion.Surface disk) (c : E4) (R : ℝ),
        ASDGeometry.normalProjection c = 0 → 0 < R →
        Metric.closedBall c R ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          (∀ w : ↥(atCover S s), w.val ∈ Metric.ball c R → coverSign S s w = σ) ∧
          ∀ r : ℝ, 0 < r → r < R →
            let g := fun y => axisGram S hG s σ (sample c r σ y)
            let ZK := scaledSlot S s c r σ (endRead S true z)
            let ZU := scaledSlot S s c r σ (endRead S false z)
            let Ω := scaledSlot S s c r σ (fun q => d q)
            (∀ i j, ContDiff ℝ ∞ (fun y => g y i j)) ∧ (∀ y ∈ ClosedBall, (g y).PosDef) ∧
            ∃ F : Fin 4 → Fin 4 → Lp LocalAdjoint 2 μ,
              (∀ᵐ y ∂μ, ∃ ht : sample c r σ y ∈ atCover S s, ∀ i j,
                F i j y = r ^ 2 • actualOrdered S s H ⟨sample c r σ y,ht⟩ (axisOrder σ i) (axisOrder σ j)) ∧
              ∀ ρ : E4 → ℝ, ∀ᵐ y ∂physicalVolume Ball ρ, ∀ ℓ,
                positiveProjectedPair (g y) (nativePairRead (fun i j => F i j y)) ℓ +
                  (ZK y + ZU y + Ω y) ℓ = 0

theorem the_same_body_zero_supplies_the_actual_oriented_curved_projection :
    ExpectedActualOrientedAxisProjectionB3020.{u} := by
  classical
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hG x H p z d hH hp hbal s c R hc hR hClosed
  obtain ⟨σ,hσ,hs⟩ := single_orientation S hG s c R hR hClosed
  refine ⟨σ,hσ,hs,?_⟩
  intro r hr hrR g ZK ZU Ω
  have hsub : Metric.closedBall c r ⊆ Metric.ball c R := Metric.closedBall_subset_ball hrR
  have hraw := raw_slots_memLp S hG x H hH s c R r hc hr hrR hClosed
  have hwhole := pull_cover_balance S hG s c R hc hR hClosed H p z d hp hbal
  obtain ⟨hL,hAE⟩ := pull_affine c r σ hr
  let perm := axisOrder σ
  let B := fun i j => originalRawSlot S s H (perm i) (perm j)
  let F := fun i j => (hL (B i j) (hraw (perm i) (perm j))).toLp
    (fun y => r ^ 2 • B i j (sample c r σ y))
  have hread : ∀ᵐ y ∂μ, ∀ i j, F i j y = r ^ 2 • B i j (sample c r σ y) := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    exact (hL (B i j) (hraw (perm i) (perm j))).coeFn_toLp
  have hmem : ∀ᵐ y ∂μ, sample c r σ y ∈ Metric.ball c R :=
    hAE (fun t => t ∈ Metric.ball c R)
      ((ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono fun _ ht => hsub ht)
  have heq : ∀ᵐ y ∂μ, ∃ ht : sample c r σ y ∈ atCover S s,
      let q := ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨sample c r σ y,ht⟩
      readOriginalFullCurvature S (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric H) q +
        (endRead S true z q + endRead S false z q + d q) = 0 :=
    hAE _ (ae_mono (Measure.restrict_mono hsub le_rfl) hwhole)
  have hactual : ∀ᵐ y ∂μ, ∃ ht : sample c r σ y ∈ atCover S s, ∀ i j,
      F i j y = r ^ 2 • actualOrdered S s H ⟨sample c r σ y,ht⟩ (perm i) (perm j) := by
    filter_upwards [hread,heq] with y hy h
    obtain ⟨ht,_⟩ := h
    exact ⟨ht,fun i j => by rw [hy]; simp only [B,originalRawSlot,dif_pos ht]⟩
  refine ⟨axisGram_smooth S hG s c r σ,fun y _ => axisGram_pos S hG s σ _,F,hactual,?_⟩
  intro ρ
  have hac : physicalVolume Ball ρ ≪ μ := withDensity_absolutelyContinuous _ _
  apply hac.ae_le
  filter_upwards [hactual,heq,hmem] with y hA hE hy
  obtain ⟨ht,hF⟩ := hA
  obtain ⟨ht',he⟩ := hE
  let t := sample c r σ y
  let w : ↥(atCover S s) := ⟨t,ht⟩
  let b := nativePairRead (fun i j => actualOrdered S s H w (perm i) (perm j))
  have hz := pointwise_transfer S hG s H t ht σ hσ (hs w hy) z d he
  intro ℓ
  have hf : nativePairRead (fun i j => F i j y) = fun k => r ^ 2 • b k := funext fun k =>
    hF (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k)
  rw [hf,scale_projection]
  have hh := congrArg (fun v : LocalAdjoint => r ^ 2 • v) (hz ℓ)
  simpa only [g,ZK,ZU,Ω,scaledSlot,Pi.add_apply,Pi.smul_apply,smul_add,smul_zero,b,w,t,perm] using hh

end KnotHolonomy.ProofExecution20261113.OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection
