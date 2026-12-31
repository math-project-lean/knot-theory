import KnotHolonomy.ProofExecution20261113.OriginalSmallRegularAndAxisCoresCoverTheActualCompletedSpace
import KnotHolonomy.ProofExecution20261113.OriginalRegularAndAxisTargetsKeepCountablyManyActualChangesAtAllLifts
import KnotHolonomy.ProofExecution20261113.OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
import KnotHolonomy.ProofExecution20261113.OriginalAxisCenteredWindowsKeepTheirActualPhysicalCoverMeasure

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
open private lift_normal_coordinates from KnotHolonomy.ProofExecution20261113.OriginalSmallRegularAndAxisCoresCoverTheActualCompletedSpace
open private fixed_above_axis from KnotHolonomy.ProofExecution20261113.OriginalRegularAndAxisTargetsKeepCountablyManyActualChangesAtAllLifts
open private normalProjection_apply from KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
open scoped Matrix Matrix.Norms.Elementwise Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 310000000
set_option maxRecDepth 109000
set_option synthInstance.maxHeartbeats 3000000
set_option synthInstance.maxSize 5200

namespace KnotHolonomy.ProofExecution20261113.OriginalBeforeAnySequenceOneCountableAtlasOfTheTwoPhysicalTypesCoversEveryPossibleNormalizedWindowWithItsActualRows

universe u

open OriginalRegularWindowsReadEveryOrdinaryTargetAndItsActualPhysicalTangent

private theorem ordinary_image
    {Knot : Representative} {disk : ImmersedDisk Knot}
    (G : Completion.Geometry disk) (a : ASDGeometry.Complement G)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hsub : U ⊆ (extChartAt (𝓡 4) a).target) :
    IsOpen ((fun z => ((extChartAt (𝓡 4) a).symm z).val) '' U) := by
  let e := extChartAt (𝓡 4) a
  let P := ASDGeometry.Complement G
  have he : e.symm '' U = e.source ∩ e ⁻¹' U := by
    ext b
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e.map_target (hsub hz), show e (e.symm z) ∈ U by rw [e.right_inv (hsub hz)]; exact hz⟩
    · intro hb
      exact ⟨e b, hb.2, e.left_inv hb.1⟩
  have h : IsOpen (e.symm '' U) := by
    rw [he]
    exact isOpen_extChartAt_preimage' (I := 𝓡 4) a hU
  have hv := G.complementOpen.isOpen.isOpenMap_subtype_val _ h
  rw [image_image] at hv
  exact hv

private theorem branched_image
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (s : Completion.Surface disk) (U : Set (Model 4)) (hU : IsOpen U) :
    let G := S.completion
    let C := (S.atlas.charts s).chart
    U ⊆ ASDGeometry.uniformizingSource G ν C →
    IsOpen (ASDGeometry.uniformizingMap G ν C '' U) := by
  intro G C hsub
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let f := ASDGeometry.normalUniformizingCoordinates ν
  let q := ASDGeometry.uniformizingMap G ν C
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z, hz, rfl⟩
  have hsrc : f z ∈ C.chart.source := hsub hz
  by_cases hs : q z ∈ range (Completion.surfaceMap disk)
  · obtain ⟨h2, h3⟩ := (C.surface_iff (f z) hsrc).mp hs
    have hfix : f z = z := fixed_above_axis ν z h2 h3
    have hn : ASDGeometry.normalProjection z = 0 := by
      rw [hfix] at h2 h3
      apply WithLp.ofLp_injective 2
      funext i
      fin_cases i
      · exact (normalProjection_apply z).1.trans h2
      · exact (normalProjection_apply z).2.trans h3
    have hradius : ∀ w, dist (f w) z = dist w z :=
      (the_original_axis_centered_windows_keep_their_actual_physical_cover_measure
        S hG s z hn).1
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU z hz
    let O := C.chart.target ∩ C.chart.symm ⁻¹' Metric.ball z r
    have ho : IsOpen O := C.chart.isOpen_inter_preimage_symm Metric.isOpen_ball
    have hzO : q z ∈ O := by
      refine ⟨C.chart.map_source hsrc, ?_⟩
      change C.chart.symm (C.chart (f z)) ∈ Metric.ball z r
      rw [C.chart.left_inv hsrc, hfix]
      exact Metric.mem_ball_self hr
    refine mem_of_superset (ho.mem_nhds hzO) ?_
    intro y hy
    obtain ⟨w, hw⟩ := lift_normal_coordinates ν hG.metric.1 (C.chart.symm y)
    have hw' : f w = C.chart.symm y := hw
    refine ⟨w, hrU (Metric.mem_ball.mpr ?_), (congrArg C.chart hw').trans (C.chart.right_inv hy.1)⟩
    rw [← hradius w, hw']
    exact Metric.mem_ball.mp hy.2
  · let D := ASDAdjoint.OffAxisSource (G := G) ν C
    let z₀ : ↥D := ⟨z, hsub hz, hs⟩
    let a := ASDAdjoint.coverPoint ν C z₀
    let χ := extChartAt (𝓡 4) a
    have ha : a ∈ χ.source := mem_extChartAt_source (I := 𝓡 4) a
    obtain ⟨F, hzF, hD, hT, _, _, hread⟩ :=
      (the_same_fixed_ordinary_target_admits_both_the_original_ordinary_and_the_off_axis_physical_changes
        S a univ isOpen_univ).2 s U z₀ hU hz ha (mem_univ _)
    have ho := ordinary_image G a F.target F.open_target (fun _ ht => (hT ht).1)
    have hm : q z ∈ (fun w => (χ.symm w).val) '' F.target :=
      ⟨F z, F.map_source hzF, congrArg Subtype.val (hread z₀ hzF).1⟩
    refine mem_of_superset (ho.mem_nhds hm) ?_
    rintro _ ⟨w, hw, rfl⟩
    have hx := F.map_target hw
    let x : ↥D := ⟨F.symm w, (hD hx).1⟩
    refine ⟨F.symm w, (hD hx).2, ?_⟩
    have hreadx : χ.symm (F (F.symm w)) = ASDAdjoint.coverPoint ν C x := (hread x hx).1
    rw [F.right_inv hw] at hreadx
    exact congrArg Subtype.val hreadx.symm

private theorem pick_images {X I : Type} [TopologicalSpace X] [SecondCountableTopology X]
    (O : I → Set X) (hO : ∀ i, IsOpen (O i)) (p : I → Prop) :
    ∃ D : Set I, D.Countable ∧ ∀ i, ∀ x ∈ O i,
      ∃ j ∈ D, (p j ↔ p i) ∧ x ∈ O j := by
  have pick (q : I → Prop) : ∃ D : Set I, D.Countable ∧ ∀ i, q i → ∀ x ∈ O i,
      ∃ j ∈ D, q j ∧ x ∈ O j := by
    obtain ⟨t, ht, he⟩ := eq_open_union_countable (fun i : Subtype q => O i.val)
      (fun i => hO i.val)
    refine ⟨Subtype.val '' t, ht.image _, ?_⟩
    intro i hi x hx
    have hmem : x ∈ ⋃ j : Subtype q, O j.val := mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩
    rw [← he] at hmem
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hmem
    exact ⟨j.val, ⟨j, hj, rfl⟩, j.property, hxj⟩
  obtain ⟨D, hD, hd⟩ := pick p
  obtain ⟨E, hE, he⟩ := pick (fun i => ¬ p i)
  refine ⟨D ∪ E, hD.union hE, ?_⟩
  intro i x hx
  by_cases hi : p i
  · obtain ⟨j, hj, hp, hm⟩ := hd i hi x hx
    exact ⟨j, Or.inl hj, iff_of_true hp hi, hm⟩
  · obtain ⟨j, hj, hp, hm⟩ := he i hi x hx
    exact ⟨j, Or.inr hj, iff_of_false hp hi, hm⟩

theorem the_prior_countable_atlas_preserves_the_chart_type_every_open_lift_and_all_the_actual_connection_inputs :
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
    let usable := fun (i : I) (R : ℝ) (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4) =>
      (∃ (x : ℕ → S.Configuration) (A : ℕ → Fin 4 → E4 → V), SameOriginalChartRows S x i R A) ∧
      0 < t ∧ (∀ z, α z = L (L.symm (ctr i) + t • z)) ∧
      α '' ClosedBall ⊆ Metric.ball (ctr i) R ∧
      MapsTo α B₂ (valid i)
    let isOrd := fun i : I => ∃ a : P, i = .inl a
    S.GeometryConditions →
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
  intro I C χ T ctr proj valid B₂ usable isOrd hG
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
      (hold : ∃ x A, SameOriginalChartRows S x i R A)
      (x : ℕ → S.Configuration) (hnew : ∃ R' A, SameOriginalChartRows S x i R' A) :
      ∃ A, SameOriginalChartRows S x i R A := by
    obtain ⟨y, B, hB⟩ := hold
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

end KnotHolonomy.ProofExecution20261113.OriginalBeforeAnySequenceOneCountableAtlasOfTheTwoPhysicalTypesCoversEveryPossibleNormalizedWindowWithItsActualRows
