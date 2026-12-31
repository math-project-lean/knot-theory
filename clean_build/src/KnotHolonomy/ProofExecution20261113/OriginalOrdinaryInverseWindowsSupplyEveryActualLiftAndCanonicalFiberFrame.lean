import KnotHolonomy.ProofExecution20261113.OriginalEveryLiftOverAnOrdinaryPointHasASmoothSectionReadingAndExactNullTransport
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartsRealizeAllSectionReadingsInOneGenuineUnitaryFrame

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalAffineLiftPairsKeepTheirActualValueAndGaugeLawAtEveryScale
open scoped Matrix Matrix.Norms.Elementwise Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 21000
set_option maxHeartbeats 37000000
set_option synthInstance.maxHeartbeats 1500000
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball ClosedBall)
open OriginalNormalizedOverlapKeepsTheActualPhysicalUnitaryAndReferenceDifference

open OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore
set_option maxRecDepth 38000
set_option maxHeartbeats 98000000
open OriginalEveryLiftOverAnOrdinaryPointHasASmoothSectionReadingAndExactNullTransport OriginalPhysicalChartsRealizeAllSectionReadingsInOneGenuineUnitaryFrame
set_option maxHeartbeats 110000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOrdinaryInverseWindowsSupplyEveryActualLiftAndCanonicalFiberFrame

universe u

/-- The ordinary reading intertwines the actual endomorphism with
the specified frame, for each proof of membership in its base set. -/
private theorem canonical_action :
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
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    ∀ (a p : P) (h : p ∈ (T a).baseSet),
      let A := J.unitaryFrame a p h
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model
          ((T a).continuousLinearMapAt ℝ p (γ p)) (A v) =
            A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v) := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P T a p h A γ v
  let e := (T a).continuousLinearEquivAt ℝ p h
  have hread : (T a).continuousLinearMapAt ℝ p (γ p) = e (γ p) :=
    (congrFun (Trivialization.coe_continuousLinearEquivAt_eq (T a) h) (γ p)).symm
  have hconj : ASDAdjoint.AdjointFiber.toEnd SU2Model (e (γ p)) =
      ASDAdjoint.conjugateInFrame E p A (γ p) :=
    J.frame_conjugation a p h (γ p)
  rw [hread, hconj]
  change A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) (A.symm (A v))) = _
  rw [A.symm_apply_apply]

/-- Identify the ordinary point before evaluating any section, so that
the arguments of both endomorphisms live in the same dependent fiber. -/
private theorem canonical_reading_at_projection :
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
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let read := fun (a : P) (γ : ASDAdjoint.Section E) (z : Model 4) =>
      (T a).continuousLinearMapAt ℝ ((χ a).symm z) (γ ((χ a).symm z))
    ∀ (a : P) (z : Model 4) (p : P),
      (χ a).symm z ∈ (T a).baseSet →
      ((χ a).symm z).val = p.val →
      p ∈ (T a).baseSet ∧
      ∀ h : p ∈ (T a).baseSet,
        let A := J.unitaryFrame a p h
        ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
          ASDAdjoint.AdjointFiber.toEnd SU2Model (read a γ z) (A v) =
            A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v) := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P χ T read a z p hbase heq
  have hp : p = (χ a).symm z := Subtype.ext heq.symm
  subst p
  refine ⟨hbase, ?_⟩
  intro h
  exact canonical_action S a ((χ a).symm z) h

/-- At each inverse point, pair the source assertion supplied throughout
the normalized ball with the ordinary assertion at its projection. -/
private theorem pair_over_inverse
    {P M : Type*} (val : P → M)
    (q : Model 4 → M) (ordinary : Model 4 → P)
    (D X B : Set (Model 4)) (H : Model 4 → Model 4)
    (sourceFrame ordinaryFrame : Model 4 → P → Prop)
    (hmap : MapsTo H D X) (hsmall : X ⊆ B)
    (hsource : ∀ u ∈ B, ∀ p, q u = val p → sourceFrame u p)
    (hcanonical : ∀ z ∈ D, ∀ p, val (ordinary z) = val p → ordinaryFrame z p)
    (hproj : ∀ z ∈ D, q (H z) = val (ordinary z)) :
    ∀ z ∈ D, ∀ p, q (H z) = val p →
      sourceFrame (H z) p ∧ ordinaryFrame z p := by
  intro z hz p hp
  have hB : H z ∈ B := hsmall (hmap hz)
  have hsame : val (ordinary z) = val p :=
    (hproj z hz).symm.trans hp
  exact ⟨hsource (H z) hB p hp, hcanonical z hz p hsame⟩

theorem each_chosen_lift_transports_all_readings_to_the_canonical_unitary_frame_on_a_full_ordinary_patch :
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
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let M := Completion.Ambient disk
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A₀ : ℕ → Fin 4 → Model 4 → V)
      (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (α : Model 4 ≃ₜ Model 4)
      (O : Set M) (X : Set (Model 4)) (y : Model 4) (a : P) (R' : ℝ) (A' : ℕ → Fin 4 → Model 4 → V),
      let q := proj i ∘ α
      let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
      let lifts := fun K : Set M => (α ⁻¹' valid i) ∩ q ⁻¹' K
      SameOriginalChartRows S x i R A₀ → SameOriginalChartRows S x (.inl a) R' A' →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' ClosedBall ⊆ Metric.ball (ctr i) R →
      (∀ K : Set M, IsCompact K → K ⊆ closure O →
        lifts K ⊆ B₂ ∧ q '' lifts K = K) →
      IsOpen X → X ⊆ B₂ → y ∈ X → q y = a.val →
      ∃ (D : Set (Model 4)) (H : Model 4 → Model 4) (τ : Model 4 → V ≃ₗᵢ[ℝ] V),
        IsOpen D ∧ χ a a ∈ D ∧ D ⊆ (χ a).target ∧
        (∀ z ∈ D, (χ a).symm z ∈ (T a).baseSet) ∧
        H (χ a a) = y ∧ Set.MapsTo H D X ∧ ContDiffOn ℝ ∞ H D ∧
        ContDiffOn ℝ ∞ (fun z => (τ z).toContinuousLinearEquiv.toContinuousLinearMap) D ∧
        (∀ P₀ : Model 4 → Prop, (∀ᵐ u ∂(volume : Measure (Model 4)).restrict X, P₀ u) →
          ∀ᵐ z ∂(volume : Measure (Model 4)).restrict D, P₀ (H z)) ∧
        ∀ z ∈ D, q (H z) = ((χ a).symm z).val ∧
          Function.Surjective (fun γ => obs i γ (α (H z))) ∧
          (∀ γ, obs i γ (α (H z)) = τ z (obs (.inl a) γ z)) ∧
          ∀ p : P, q (H z) = p.val →
            (∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α (H z)) p A) ∧
            p ∈ (T a).baseSet ∧
            ∀ h : p ∈ (T a).baseSet, Frame (.inl a) z p (J.unitaryFrame a p h) := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  letI : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs valid M Frame hG
  intro x i R A₀ L t α O X y a R' A' q B₂ lifts
  intro hi hj ht hα himage hlifts hX hsmall hy hbase
  obtain ⟨D, H, τ, hopen, hcenter, htarget, htriv, hHy, hmap,
      hH, hτ, hnull, hread⟩ :=
    an_actual_lift_has_a_smooth_local_inverse_from_the_original_centered_chart_transporting_all_sections_and_null_sets
      S hG x i R A₀ L t α X y a R' A' hi hj ht hα himage hX hsmall hy hbase
  let sourceFrame := fun (u : Model 4) (p : P) =>
    ∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α u) p A
  let ordinaryFrame := fun (z : Model 4) (p : P) =>
    p ∈ (T a).baseSet ∧
      ∀ h : p ∈ (T a).baseSet, Frame (.inl a) z p (J.unitaryFrame a p h)
  have hsource : ∀ u ∈ B₂, ∀ p : P, q u = p.val → sourceFrame u p :=
    (actual_normalized_windows_have_unitary_readings_on_every_off_axis_lift_and_above_every_physical_support_point
      S hG x i R A₀ L t α O hi ht hα himage hlifts).1
  have hcanonical :
      ∀ z ∈ D, ∀ p : P, ((χ a).symm z).val = p.val → ordinaryFrame z p := by
    intro z hz p hp
    exact canonical_reading_at_projection S a z p (htriv z hz) hp
  have hproj : ∀ z ∈ D, q (H z) = ((χ a).symm z).val :=
    fun z hz => (hread z hz).1
  have hframes :
      ∀ z ∈ D, ∀ p : P, q (H z) = p.val →
        sourceFrame (H z) p ∧ ordinaryFrame z p :=
    pair_over_inverse (fun p : P => p.val) q (fun z => (χ a).symm z)
      D X B₂ H sourceFrame ordinaryFrame hmap hsmall hsource hcanonical hproj
  refine ⟨D, H, τ, hopen, hcenter, htarget, htriv, hHy, hmap,
    hH, hτ, hnull, ?_⟩
  intro z hz
  obtain ⟨hpoint, hsurj, hevery⟩ := hread z hz
  exact ⟨hpoint, hsurj, hevery, hframes z hz⟩

end KnotHolonomy.ProofExecution20261113.OriginalOrdinaryInverseWindowsSupplyEveryActualLiftAndCanonicalFiberFrame
