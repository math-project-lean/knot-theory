import KnotHolonomy.ProofExecution20261113.OriginalBeforeAnySequenceOneCountableAtlasOfTheTwoPhysicalTypesCoversEveryPossibleNormalizedWindowWithItsActualRows
import KnotHolonomy.ProofExecution20261113.OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm

open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (ClosedBall)
open OriginalAxisCenteredWindowsKeepTheirActualPhysicalCoverMeasure
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open KnotHolonomy.Dots.Development.SingularAnalysis

open OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint (SameFullPhysicalInput)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (MetricField)
open private pick_images ordinary_image branched_image from KnotHolonomy.ProofExecution20261113.OriginalBeforeAnySequenceOneCountableAtlasOfTheTwoPhysicalTypesCoversEveryPossibleNormalizedWindowWithItsActualRows
open scoped Matrix Matrix.Norms.Elementwise Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 630000000
set_option maxRecDepth 136000
set_option synthInstance.maxHeartbeats 4400000
set_option synthInstance.maxSize 6200

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePriorCountableAtlasAlsoCarriesThePhysicalSelfDualProjectionAtEverySelectedLift

universe u

theorem one_prior_countable_atlas_with_full_projection_witnesses_matches_every_full_physical_lift :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let B₂ := Metric.ball (0 : E4) (1 / 8 : ℝ)
    ∀ hG : S.GeometryConditions,
    let witness := fun (i : I) (R : ℝ) =>
      ∃ (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm E)
        (s : ℝ) (g : MetricField) (A : ℕ → Fin 4 → E4 → V)
        (D : ℕ → Fin 4 → Fin 4 → E4 → V),
        SameFullPhysicalInput S x F hG i R s g A D ∧ SameOriginalChartRows S x i R A
    let usable := fun (i : I) (R : ℝ) (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4) =>
      witness i R ∧
      0 < t ∧ (∀ z, α z = L (L.symm (ctr i) + t • z)) ∧
      α '' ClosedBall ⊆ Metric.ball (ctr i) R ∧
      MapsTo α B₂ (valid i)
    let isOrd := fun i : I => ∃ a : P, i = .inl a
    ∃ (ι : Type) (_ : Countable ι) (c : ι → I) (R₀ : ι → ℝ)
      (L₀ : ι → E4 ≃L[ℝ] E4) (t₀ : ι → ℝ) (α₀ : ι → E4 ≃ₜ E4),
      let q := fun j => proj (c j) ∘ α₀ j
      (∀ j, usable (c j) (R₀ j) (L₀ j) (t₀ j) (α₀ j) ∧
        ContDiff ℝ ∞ (α₀ j) ∧ ContinuousOn (q j) B₂ ∧
        (∀ U : Set E4, IsOpen U → U ⊆ B₂ → IsOpen (q j '' U)) ∧
        ∀ (x : ℕ → S.Configuration), (∃ R A, SameOriginalChartRows S x (c j) R A) →
          ∃ A, SameOriginalChartRows S x (c j) (R₀ j) A) ∧
      ∀ i R L t α, usable i R L t α →
        ∀ x ∈ B₂, ∃ j, (isOrd (c j) ↔ isOrd i) ∧ ∃ z ∈ B₂, q j z = proj i (α x) := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientSecondCountable
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  let : MeasurableSpace P := borel _
  intro I C χ T ctr proj valid B₂ hG witness usable isOrd
  have image_open (i : I) (U : Set E4) (ho : IsOpen U) (hu : U ⊆ valid i) :
      IsOpen (proj i '' U) := by
    cases i with
    | inl a => exact ordinary_image G a U ho hu
    | inr s => exact branched_image S hG s U ho hu
  have proj_cont (i : I) : ContinuousOn (proj i) (valid i) := by
    cases i with
    | inl a =>
      exact continuous_subtype_val.comp_continuousOn
        (continuousOn_extChartAt_symm (I := 𝓡 4) a)
    | inr s =>
      let F := ASDGeometry.normalUniformizingCoordinates ν
      have hm : MapsTo F (valid (.inr s)) (C s).chart.chart.source := fun _ hz => hz
      exact (C s).chart.chart.continuousOn.comp
        (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn hm
  have replace_rows (i : I) (R : ℝ)
      (hold : witness i R)
      (x : ℕ → S.Configuration) (hnew : ∃ R' A, SameOriginalChartRows S x i R' A) :
      ∃ A, SameOriginalChartRows S x i R A := by
    obtain ⟨y, _, _, _, B, _, _, hB⟩ := hold
    obtain ⟨R', A, hA⟩ := hnew
    cases i with
    | inl a =>
      obtain ⟨hr, hsub, r, _, _, hreg, hcoeff, _⟩ := hB
      obtain ⟨_, _, _, H, hH, _⟩ := hA
      let b := ASDDomains.coefficientBasis
      exact ⟨fun n j z => r j z +
          ∑ l, CovariantWeakSobolev.tensorCoefficient V b (H n) a ![j] l z • b l,
        hr, hsub, r, H, hH, hreg, hcoeff, rfl⟩
    | inr s =>
      obtain ⟨hr, hn, hsub, hy⟩ := hB
      obtain ⟨_, Y, Z, _, hY, hZ, hval, _⟩ := hy 0
      obtain ⟨_, _, _, hx⟩ := hA
      let H := fun n => Classical.choose (hx n)
      let e := S4StereographicMetric.basis
      refine ⟨fun n j z => Z (Y z (e j)) +
        originalActualOffAxisCoverTensor E J (C s) 1 (H n) z ![e j], hr, hn, hsub, ?_⟩
      intro n
      obtain ⟨_, _, hphys, _⟩ := Classical.choose_spec (hx n)
      exact ⟨H n, Y, Z, hphys, hY, hZ, hval, rfl⟩
  let W := {w : I × ℝ × (E4 ≃L[ℝ] E4) × ℝ × (E4 ≃ₜ E4) //
    usable w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2}
  let c := fun w : W => w.val.1
  let α := fun w : W => w.val.2.2.2.2
  let q := fun w : W => proj (c w) ∘ α w
  have hm (w : W) : MapsTo (α w) B₂ (valid (c w)) := w.property.2.2.2.2
  have ho (w : W) (U : Set E4) (hU : IsOpen U) (hsub : U ⊆ B₂) :
      IsOpen (q w '' U) := by
    change IsOpen ((proj (c w) ∘ α w) '' U)
    rw [image_comp]
    refine image_open (c w) _ ((α w).isOpenMap U hU) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hm w (hsub hz)
  obtain ⟨D, hD, hcover⟩ := pick_images (fun w : W => q w '' B₂)
    (fun w => ho w B₂ Metric.isOpen_ball Subset.rfl) (fun w => isOrd (c w))
  refine ⟨↥D, hD.to_subtype, fun j => c j.val, fun j => j.val.val.2.1,
    fun j => j.val.val.2.2.1, fun j => j.val.val.2.2.2.1, fun j => α j.val, ?_⟩
  intro q₀
  constructor
  · intro j
    let w := j.val
    refine ⟨w.property, ?_, (proj_cont (c w)).comp (α w).continuous.continuousOn (hm w),
      ho w, replace_rows (c w) _ w.property.1⟩
    let L := w.val.2.2.1
    let t := w.val.2.2.2.1
    have he : (α w : E4 → E4) = fun z => L (L.symm (ctr (c w)) + t • z) :=
      funext w.property.2.2.1
    change ContDiff ℝ ∞ (α w)
    rw [he]
    have hscale : ContDiff ℝ ∞ (fun z : E4 => t • z) :=
      (t • ContinuousLinearMap.id ℝ E4).contDiff
    have hshift : ContDiff ℝ ∞ (fun z : E4 => L.symm (ctr (c w)) + t • z) :=
      contDiff_const.add hscale
    exact L.contDiff.comp hshift
  · intro i R L t β hu x hx
    let w : W := ⟨(i, R, L, t, β), hu⟩
    obtain ⟨v, hv, htype, z, hz, he⟩ := hcover w (q w x) ⟨x, hx, rfl⟩
    exact ⟨⟨v, hv⟩, htype, z, hz, he⟩

end KnotHolonomy.ProofExecution20261113.OriginalOnePriorCountableAtlasAlsoCarriesThePhysicalSelfDualProjectionAtEverySelectedLift
