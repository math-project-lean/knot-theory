import KnotHolonomy.ContractRevision20261021.WeakFixedChartMeasurability
import KnotHolonomy.ContractRevision20261021.NormalFiberChartNeighborhood
import KnotHolonomy.ContractRevision20261021.NormalCoverLocalMeasurability
import KnotHolonomy.ContractRevision20261020.NativeContinuousTensorNormalLift
import KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor

/-!
The SAME rough actual tensor has a measurable literal normal-cover lift.
Its original scalar weak coefficients are locally L2 in every genuine
fixed chart. Finite reconstruction first gives local physical model-field
measurability. The actual volume law then pulls that SAME field to a
normal-cover patch, where the original fiber map and covering derivative
are continuous. Countably many open patches give measurability on the
off-axis source; the fixed zero extension gives a measurable full lift.

No old global vector MemLp, inverse selected-coordinate measurability,
global smooth-core approximation, or reverse density is used as a premise.
This file does not claim all-order weak transformation or density.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.RoughNormalCoverMeasurability
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.WeakFixedChartMeasurability
open KnotHolonomy.ContractRevision20261021.NormalFiberChartNeighborhood
open KnotHolonomy.ContractRevision20261021.NormalCoverLocalMeasurability
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261020.NativeOrbifoldFiberChartContinuity
open KnotHolonomy.ContractRevision20261020.NativeContinuousTensorNormalLift
open KnotHolonomy.ContractRevision20261020.NativeOrbifoldBaseDifferential
open KnotHolonomy.ContractRevision20261020.NativeCoverCoordinateDifferential
open KnotHolonomy.ContractRevision20261020.NativeNormalComplementChart
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverPhysicalIntegration
open KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor
open KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients

/- These are the standard norm and topology of the SAME actual multilinear
tensor type. Its finite dimension is proved by evaluation on the existing
finite Euclidean basis. No new geometric or analytic input is requested. -/
local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup

local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

private def modelTensorBasisEvaluation (p : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel →ₗ[ℝ]
      ((Fin p → Fin 4) → AdjointModel) where
  toFun T index := T (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j))
  map_add' T U := by
    funext index
    exact ContinuousMultilinearMap.add_apply _ _ _
  map_smul' c T := by
    funext index
    exact ContinuousMultilinearMap.smul_apply _ _ _

private theorem modelTensorBasisEvaluation_injective (p : ℕ) :
    Injective (modelTensorBasisEvaluation p) := by
  intro T U h
  apply actualModelTensor_ext_basis
  intro index
  exact congrFun h index

local instance modelTensorFiniteDimensional (p : ℕ) :
    FiniteDimensional ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  FiniteDimensional.of_injective (modelTensorBasisEvaluation p)
    (modelTensorBasisEvaluation_injective p)

local instance modelTensorSecondCountable (p : ℕ) :
    SecondCountableTopology
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) := by
  let hproper : ProperSpace
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
    FiniteDimensional.proper ℝ _
  exact @secondCountable_of_proper
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (modelTensorNormedAddCommGroup p).toMetricSpace.toPseudoMetricSpace hproper

private def extendFromOpen {X W : Type*} [TopologicalSpace X] [Zero W]
    (O : TopologicalSpace.Opens X) (f : O → W) (x : X) : W := by
  classical
  exact if hx : x ∈ O then f ⟨x, hx⟩ else 0

private theorem extendFromOpen_apply {X W : Type*} [TopologicalSpace X] [Zero W]
    (O : TopologicalSpace.Opens X) (f : O → W) (x : O) :
    extendFromOpen O f x.val = f x := by
  simp only [extendFromOpen, dif_pos x.property]

private theorem extendFromOpen_continuousOn {X W : Type*}
    [TopologicalSpace X] [TopologicalSpace W] [Zero W]
    (O : TopologicalSpace.Opens X) (f : O → W) (hf : Continuous f) :
    ContinuousOn (extendFromOpen O f) O := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have he : (fun x : O => extendFromOpen O f x.val) = f := by
    funext x
    exact extendFromOpen_apply O f x
  change Continuous (fun x : O => extendFromOpen O f x.val)
  rw [he]
  exact hf

/-- Local measurable restrictions over an arbitrary open cover glue in a
second-countable space. A countable subcover is constructed in the proof. -/
private theorem measurable_of_open_neighborhoods {X W : Type*}
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [NormedAddCommGroup W] (mu : Measure X) (U : Set X) (f : X → W)
    (h : ∀ x ∈ U, ∃ P : Set X, IsOpen P ∧ x ∈ P ∧ P ⊆ U ∧
      AEStronglyMeasurable f (mu.restrict P)) :
    AEStronglyMeasurable f (mu.restrict U) := by
  classical
  choose P hPo hxP hPU hPm using fun x : U => h x.val x.property
  obtain ⟨J, hJc, hJun⟩ := TopologicalSpace.isOpen_iUnion_countable P hPo
  letI : Countable J := hJc.to_subtype
  have hcover : (⋃ j : J, P j.val) = U := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
      exact hPU j.val hxj
    · intro x hx
      have hx' : x ∈ ⋃ i, P i := mem_iUnion.mpr ⟨⟨x, hx⟩, hxP ⟨x, hx⟩⟩
      rw [← hJun] at hx'
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
      obtain ⟨hiJ, hxi⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨⟨i, hiJ⟩, hxi⟩
  rw [← hcover]
  exact AEStronglyMeasurable.iUnion (fun j : J => hPm j.val)

private theorem normalTensorComposition_continuous (p : ℕ) :
    Continuous (fun x : (AdjointModel →L[ℝ] AdjointModel) ×
        ((ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) ×
          (Model 4 →L[ℝ] Model 4)) =>
      actualNormalTensorModelComposition x.1 x.2.1 x.2.2) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact actualNormalTensorModelComposition_continuousAt _ _ _ x
    continuous_fst.continuousAt
    (continuous_fst.comp continuous_snd).continuousAt
    (continuous_snd.comp continuous_snd).continuousAt

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
/-- Each actual off-axis point has an open covering neighborhood on which
the literal pullback of the given rough tensor is strongly measurable. -/
theorem roughNormalTensor_measurable_near (s : Completion.Surface d)
    {p : ℕ} (T : CovariantTensor S.bundle p)
    (z₀ : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    (∀ a index out, LocallyL2 (chartDomain AdjointModel (V := Fiber S.bundle) a)
      (tensorCoefficient AdjointModel ASDDomains.coefficientBasis T a index out)) →
    ∃ P : Set (Model 4), IsOpen P ∧ z₀.val ∈ P ∧
      P ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart ∧
      AEStronglyMeasurable (nativeNormalTensorPullback S s T) (volume.restrict P) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hT
  let C := S.atlas.charts s
  let O : TopologicalSpace.Opens (Model 4) := ⟨OffAxisSource (G := S.completion) nu C.chart, C.offAxis_open⟩
  let a := coverPoint nu C.chart z₀
  obtain ⟨U₁, hU₁, ha₁, hU₁base, Q, hQ, hQeq⟩ :=
    actualFiberChart_continuous_near S.bundle S.adjoint C a
  obtain ⟨U₂, hU₂, ha₂, hU₂base, hT₂⟩ :=
    actualFixedChartModelTensor_measurable_near S.completion S.metricData.metric
      S.measure hS.volume S.bundle S.adjoint T a a
      (nativeTensorChartBase_self AdjointModel (V := Fiber S.bundle) a) (hT a)
  let U := U₁ ∩ U₂
  have hU : IsOpen U := hU₁.inter hU₂
  let P := actualCoverPatch S a s U
  have hP : IsOpen P := actualCoverPatch_isOpen S a s U hU
  have hPO : P ⊆ (O : Set (Model 4)) := actualCoverPatch_subset_offAxis S a s U
  have hzP : z₀.val ∈ P := (actualCoverPatch_mem_iff S a s U z₀).mpr ⟨ha₁, ha₂⟩
  have hUbase : U ⊆ nativeTensorChartBase AdjointModel (V := Fiber S.bundle) a :=
    fun _ hx => hU₂base hx.2
  let R : Model 4 → AdjointModel →L[ℝ] AdjointModel := extendFromOpen O Q
  have hR : ContinuousOn R P := (extendFromOpen_continuousOn O Q hQ).mono hPO
  have hmodel := actualCoverPatch_aestronglyMeasurable S hS a s U hU
    (nativeFixedChartModelTensor AdjointModel a T)
    (hT₂.mono_measure (Measure.restrict_mono inter_subset_right le_rfl))
  have hL : ContinuousOn (fun z => fderiv ℝ (coverCoordinates S.bundle C a) z) P := by
    intro z hz
    let zz : OffAxisSource (G := S.completion) nu C.chart := ⟨z, hPO hz⟩
    have hpoint : coverPoint nu C.chart zz ∈ U :=
      (actualCoverPatch_mem_iff S a s U zz).mp hz
    exact ((coverCoordinates_contDiffAt S.bundle C a zz (hUbase hpoint).1).continuousAt_fderiv
      (by simp)).continuousWithinAt
  have hm := (normalTensorComposition_continuous p).comp_aestronglyMeasurable
    ((hR.aestronglyMeasurable hP.measurableSet).prodMk
      (hmodel.prodMk (hL.aestronglyMeasurable hP.measurableSet)))
  refine ⟨P, hP, hzP, hPO, hm.congr ?_⟩
  filter_upwards [ae_restrict_mem hP.measurableSet] with z hz
  let zz : OffAxisSource (G := S.completion) nu C.chart := ⟨z, hPO hz⟩
  have hpoint : coverPoint nu C.chart zz ∈ U :=
    (actualCoverPatch_mem_iff S a s U zz).mp hz
  have hRz : R z = actualOrbifoldFiberChartMap S.bundle S.adjoint C a zz := by
    rw [show R z = Q zz from extendFromOpen_apply O Q zz]
    exact (hQeq zz hpoint.1).symm
  change actualNormalTensorModelComposition (R z)
    (nativeFixedChartModelTensor AdjointModel a T
      (actualNormalComplementChart S.completion C.chart a
        (ASDGeometry.normalUniformizingCoordinates nu z)))
    (fderiv ℝ (coverCoordinates S.bundle C a) z) = nativeNormalTensorPullback S s T z
  rw [hRz, actualNormalCover_chart_point S.completion nu C.chart a zz]
  exact actualTensorLift_fixedChart S.bundle S.adjoint C T (nativeNormalTensorPullback S s T)
    (nativeNormalTensorPullback_offAxis S s T) a zz (hUbase hpoint)

include hS in
/-- Measurability on the whole actual off-axis source follows from a
constructed countable collection of the preceding open neighborhoods. -/
theorem roughNormalTensor_aestronglyMeasurable_offAxis (s : Completion.Surface d)
    {p : ℕ} (T : CovariantTensor S.bundle p) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    (∀ a index out, LocallyL2 (chartDomain AdjointModel (V := Fiber S.bundle) a)
      (tensorCoefficient AdjointModel ASDDomains.coefficientBasis T a index out)) →
      AEStronglyMeasurable (nativeNormalTensorPullback S s T)
        (volume.restrict (OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hT
  exact measurable_of_open_neighborhoods volume _ _ (fun z hz =>
    roughNormalTensor_measurable_near S hS s T ⟨z, hz⟩ hT)

include hS in
/-- The literal fixed zero extension is globally measurable, including
the normal axis. Its off-axis values remain exactly the original tensor.
This is stronger than merely selecting an unrelated measurable version. -/
theorem roughNormalTensor_aestronglyMeasurable (s : Completion.Surface d)
    {p : ℕ} (T : CovariantTensor S.bundle p) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    (∀ a index out, LocallyL2 (chartDomain AdjointModel (V := Fiber S.bundle) a)
      (tensorCoefficient AdjointModel ASDDomains.coefficientBasis T a index out)) →
      AEStronglyMeasurable (nativeNormalTensorPullback S s T) volume := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hT
  have hm := (aestronglyMeasurable_indicator_iff (S.atlas.charts s).offAxis_open.measurableSet).mpr
    (roughNormalTensor_aestronglyMeasurable_offAxis S hS s T hT)
  have he : (OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart).indicator
      (nativeNormalTensorPullback S s T) = nativeNormalTensorPullback S s T := by
    classical
    funext z
    by_cases hz : z ∈ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart
    · exact Set.indicator_of_mem hz _
    · rw [Set.indicator_of_notMem hz, nativeNormalTensorPullback, dif_neg hz]
  rwa [he] at hm

include hS in
/-- Every tensor of ONE E21 weak family has this same full-cover
measurable pullback, including the terminal jet. No order is replaced by
an independently chosen scalar or tensor witness. -/
theorem weakJet_normalTensor_aestronglyMeasurable (s : Completion.Surface d)
    (degree k : ℕ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (J : WeakJetFamily (n := 4) (V := Fiber S.bundle) degree k),
      IsWeakJet AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
        S.measure (fun _ => 1) degree k J →
      ∀ j : Fin (k + 1), AEStronglyMeasurable (nativeNormalTensorPullback S s (J j)) volume := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro J hJ j
  apply roughNormalTensor_aestronglyMeasurable S hS s (J j)
  intro a
  exact Fin.cases (hJ.1 a) (fun i => (hJ.2.1 i).2.1 a) j

#print axioms roughNormalTensor_measurable_near
#print axioms roughNormalTensor_aestronglyMeasurable_offAxis
#print axioms roughNormalTensor_aestronglyMeasurable
#print axioms weakJet_normalTensor_aestronglyMeasurable

end KnotHolonomy.ContractRevision20261021.RoughNormalCoverMeasurability
