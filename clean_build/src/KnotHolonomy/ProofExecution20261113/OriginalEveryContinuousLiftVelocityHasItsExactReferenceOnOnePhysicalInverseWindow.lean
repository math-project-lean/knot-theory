import KnotHolonomy.ProofExecution20261113.OriginalOnTheSamePhysicalInverseWindowTheActualChosenLiftRetainsTheAffineShiftAndDerivative
import KnotHolonomy.ProofExecution20261113.OriginalTheActualInverseShiftCarriesTheWholeReferenceDerivativeAndAllPhysicalPerturbationsAtOnce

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
open OriginalOrdinaryInverseWindowsSupplyEveryActualLiftAndCanonicalFiberFrame
open private pullback_by_local_right_inverse from
  KnotHolonomy.ProofExecution20261113.OriginalEveryLiftOverAnOrdinaryPointHasASmoothSectionReadingAndExactNullTransport
set_option maxRecDepth 58000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency.types false
open OriginalOnTheSamePhysicalInverseWindowTheActualChosenLiftRetainsTheAffineShiftAndDerivative OriginalTheActualInverseShiftCarriesTheWholeReferenceDerivativeAndAllPhysicalPerturbationsAtOnce

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryContinuousLiftVelocityHasItsExactReferenceOnOnePhysicalInverseWindow

universe u

/-- Restriction and composition of the two continuous representatives use
different domains. The normalized representative is evaluated at the chosen
lift, while the ordinary representative is read at the original argument. -/
private theorem continuous_inverse_rows
    (D X W : Set (Model 4)) (H : Model 4 → Model 4)
    (A B : ℕ → Fin 4 → Model 4 → V)
    (hmap : MapsTo H D X) (hDW : D ⊆ W)
    (hH : ContDiffOn ℝ ∞ H D)
    (hAB : ∀ n k, ContinuousOn (A n k) X ∧ ContinuousOn (B n k) W) :
    ∀ n k, ContinuousOn (fun z => A n k (H z)) D ∧
      ContinuousOn (B n k) D := by
  intro n k
  obtain ⟨ha, hb⟩ := hAB n k
  have haD : ContinuousOn (fun z => A n k (H z)) D :=
    ha.comp hH.continuousOn hmap
  exact ⟨haD, hb.mono hDW⟩

/-- Put the two choices of representatives on a single full-measure set.
The normalized equality is pulled back as one predicate over all samples
and basis directions. No regularity of either original measurable row is
needed for this change of variables. -/
private theorem simultaneous_representatives
    (D X W : Set (Model 4)) (H : Model 4 → Model 4)
    (α : Model 4 ≃ₜ Model 4) (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ)
    (A₀ A' A B : ℕ → Fin 4 → Model 4 → V)
    (hDW : D ⊆ W)
    (hnull : ∀ P₀ : Model 4 → Prop,
      (∀ᵐ u ∂(volume : Measure (Model 4)).restrict X, P₀ u) →
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict D, P₀ (H z)) :
    let e := S4StereographicMetric.basis
    (∀ᵐ u ∂(volume : Measure (Model 4)).restrict X,
      ∀ n k, A n k u = t • ∑ i : Fin 4, (L (e k)) i • A₀ n i (α u)) →
    (∀ᵐ z ∂(volume : Measure (Model 4)).restrict W,
      ∀ n j, A' n j z = B n j z) →
    ∀ᵐ z ∂(volume : Measure (Model 4)).restrict D,
      (∀ n k, A n k (H z) =
        t • ∑ i : Fin 4, (L (e k)) i • A₀ n i (α (H z))) ∧
      (∀ n j, A' n j z = B n j z) := by
  intro e hA hB
  let P₀ := fun u : Model 4 =>
    ∀ n k, A n k u = t • ∑ i : Fin 4, (L (e k)) i • A₀ n i (α u)
  have haD : ∀ᵐ z ∂(volume : Measure (Model 4)).restrict D, P₀ (H z) :=
    hnull P₀ hA
  have hbD : ∀ᵐ z ∂(volume : Measure (Model 4)).restrict D,
      ∀ n j, A' n j z = B n j z :=
    ae_restrict_of_ae_restrict_of_subset hDW hB
  exact haD.and hbD

/-- At a single point, substitute the ordinary representative in each
direction of the physical transport before applying the outer basis change.
In particular the translation term is inside the scaled sum. -/
private theorem substitute_physical_row
    (a a₀ a' b : Fin 4 → V)
    (scale jac : Fin 4 → Fin 4 → ℝ)
    (t : ℝ) (σ : V ≃ₗᵢ[ℝ] V) (shift : Fin 4 → V)
    (ha : ∀ j, a j = t • ∑ i : Fin 4, scale j i • a₀ i)
    (hb : ∀ k, a' k = b k)
    (hphysical : ∀ i, a₀ i =
      σ (∑ k : Fin 4, jac i k • a' k) + shift i) :
    ∀ j, a j = t • ∑ i : Fin 4, scale j i •
      (σ (∑ k : Fin 4, jac i k • b k) + shift i) := by
  have hinner : ∀ i, (∑ k : Fin 4, jac i k • a' k) =
      ∑ k : Fin 4, jac i k • b k := by
    intro i
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [hb k]
  have hrow : ∀ i, a₀ i = σ (∑ k : Fin 4, jac i k • b k) + shift i := by
    intro i
    rw [hphysical i, hinner i]
  intro j
  rw [ha j]
  apply congrArg (fun v : V => t • v)
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [hrow i]

/-- Combine the affine shift, its frame derivative and the matrix witness
with both representative equalities. All three parts hold simultaneously
on the very same ordinary window. -/
private theorem inverse_affine_law
    (D : Set (Model 4)) (H g F : Model 4 → Model 4)
    (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ)
    (φ : Model 4 → V ≃ₗᵢ[ℝ] V) (r : Fin 4 → Model 4 → V)
    (A₀ A' A B : ℕ → Fin 4 → Model 4 → V) :
    let e := S4StereographicMetric.basis
    let T₀ := fun u => (φ u).toContinuousLinearEquiv.toContinuousLinearMap
    let σ := fun z => φ (g z)
    let unitary := fun z => ∃ M : Matrix2, star M * M = 1 ∧ M * star M = 1 ∧
      ∀ v : V, matrixRead (σ z v) = M * matrixRead v * star M
    let derivative := fun z => ∀ i v,
      (fderiv ℝ T₀ (g z) (e i)) v = bracket (σ z v) (r i (g z))
    (∀ᵐ z ∂(volume : Measure (Model 4)).restrict D,
      (∀ n j, A n j (H z) =
        t • ∑ i : Fin 4, (L (e j)) i • A₀ n i (g z)) ∧
      (∀ n k, A' n k z = B n k z)) →
    (∀ᵐ z ∂(volume : Measure (Model 4)).restrict D,
      unitary z ∧ derivative z ∧
      ∀ n i, A₀ n i (g z) =
        σ z (∑ k : Fin 4, (fderiv ℝ F (g z) (e i)) k • A' n k z) + r i (g z)) →
    ∀ᵐ z ∂(volume : Measure (Model 4)).restrict D,
      unitary z ∧ derivative z ∧
      ∀ n j, A n j (H z) = t • ∑ i : Fin 4, (L (e j)) i •
        (σ z (∑ k : Fin 4, (fderiv ℝ F (g z) (e i)) k • B n k z) + r i (g z)) := by
  intro e T₀ σ unitary derivative hrep hphysical
  filter_upwards [hrep, hphysical] with z hrows hframe
  obtain ⟨ha, hb⟩ := hrows
  obtain ⟨hU, hd, hshift⟩ := hframe
  refine ⟨hU, hd, ?_⟩
  intro n
  exact substitute_physical_row
    (fun j => A n j (H z)) (fun i => A₀ n i (g z))
    (fun k => A' n k z) (fun k => B n k z)
    (fun j i => (L (e j)) i) (fun i k => (fderiv ℝ F (g z) (e i)) k)
    t (σ z) (fun i => r i (g z)) (ha n) (hb n) (hshift n)


theorem the_continuous_chosen_rows_and_the_ordinary_physical_rows_share_one_reference_derivative_on_a_whole_lift :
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
      ∀ W : Set (Model 4), IsOpen W → χ a a ∈ W →
      ∀ A B : ℕ → Fin 4 → Model 4 → V,
        let e := S4StereographicMetric.basis
        (∀ n k, ContinuousOn (A n k) X ∧ ContinuousOn (B n k) W) →
        (∀ᵐ z ∂(volume : Measure (Model 4)).restrict X,
          ∀ n k, A n k z = t • ∑ i : Fin 4, (L (e k)) i • A₀ n i (α z)) →
        (∀ᵐ z ∂(volume : Measure (Model 4)).restrict W, ∀ n j, A' n j z = B n j z) →
        ∃ (D : Set (Model 4)) (H : Model 4 → Model 4) (σ : Model 4 → V ≃ₗᵢ[ℝ] V),
          IsOpen D ∧ χ a a ∈ D ∧ D ⊆ W ∧ D ⊆ (χ a).target ∧
          (∀ z ∈ D, (χ a).symm z ∈ (T a).baseSet) ∧
          H (χ a a) = y ∧ MapsTo H D X ∧ ContDiffOn ℝ ∞ H D ∧
          ContDiffOn ℝ ∞ (fun z => (σ z).toContinuousLinearEquiv.toContinuousLinearMap) D ∧
          ∀ z ∈ D, q (H z) = ((χ a).symm z).val ∧
            (∀ γ, obs i γ (α (H z)) = σ z (obs (.inl a) γ z)) ∧
            (∃ C₀, Frame i (α (H z)) ((χ a).symm z) C₀) ∧
            ∀ (v : Model 4) (r₁ : V) (d : ℕ → V),
              (∀ n, (∑ k : Fin 4, v k • B n k z) = r₁ + d n) →
              ∃ r₀ : V,
                (∀ s : Model 4 → V, DifferentiableAt ℝ s z →
                  let h := fun w => σ w (s w)
                  DifferentiableAt ℝ h z ∧
                  fderiv ℝ h z v + bracket r₀ (h z) = σ z (fderiv ℝ s z v + bracket r₁ (s z))) ∧
                ∀ n, (∑ k : Fin 4, (fderiv ℝ H z v) k • matrixRead (A n k (H z))) =
                  matrixRead (r₀ + σ z (d n)) := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  let : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs valid M Frame hG
    x i R A₀ L t α O X y a R' A' q B₂ lifts
    hi hj ht hα himage hlifts hX hsmall hy hbase W hW hwW
    A B e hAB hA hB
  obtain ⟨D, H, F, φ, r, hD, hwD, hDW, htarget, htriv, hHy,
      hmap, hH, hg, hσ, hr, hnull, hpoint, hphysical⟩ :=
    every_lift_of_an_ordinary_center_retains_the_entire_affine_law_on_a_prescribed_smaller_inverse_window
      S hG x i R A₀ L t α O X y a R' A'
        hi hj ht hα himage hlifts hX hsmall hy hbase W hW hwW
  let g := fun z => α (H z)
  let σ := fun z => φ (g z)
  let T₀ := fun u => (φ u).toContinuousLinearEquiv.toContinuousLinearMap
  have haff : ∀ z ∈ D, g z = L (L.symm (ctr i) + t • H z) :=
    fun z _ => hα (H z)
  have hinv : ∀ z ∈ D, F (g z) = z :=
    fun z hz => (hpoint z hz).1
  have hF : ∀ z ∈ D, ContDiffAt ℝ ∞ F (g z) :=
    fun z hz => (hpoint z hz).2.1
  have hT : ∀ z ∈ D, ContDiffAt ℝ ∞ T₀ (g z) :=
    fun z hz => (hpoint z hz).2.2.1
  have hrows := continuous_inverse_rows D X W H A B hmap hDW hH hAB
  have hrep := simultaneous_representatives D X W H α L t A₀ A' A B
    hDW hnull hA hB
  have hfull := inverse_affine_law D H g F L t φ r A₀ A' A B hrep hphysical
  have hvelocity :=
    every_lifted_velocity_has_one_reference_for_all_smooth_section_derivatives_and_every_perturbed_matrix_row
      D H g F L t (ctr i) φ r A B hD hH hg haff hinv hF hT hr hrows hfull
  refine ⟨D, H, σ, hD, hwD, hDW, htarget, htriv, hHy, hmap, hH, hσ, ?_⟩
  intro z hz
  obtain ⟨_, _, _, hproj, hsections, hframe⟩ := hpoint z hz
  refine ⟨hproj, hsections, hframe, ?_⟩
  intro v r₁ d hb
  exact hvelocity z hz v r₁ d hb

end KnotHolonomy.ProofExecution20261113.OriginalEveryContinuousLiftVelocityHasItsExactReferenceOnOnePhysicalInverseWindow
