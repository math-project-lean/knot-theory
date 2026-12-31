import KnotHolonomy.ProofExecution20261113.OriginalThePrescribedAtomAndItsFixedCutoffGiveTheSameOrdinaryVelocityLimitOnEveryBufferedPatch
import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalInverseWindowHasItsGaugeEquationForEveryLiftAndOneCommonNormalizedAction
import KnotHolonomy.ProofExecution20261113.OriginalEveryContinuousLiftVelocityHasItsExactReferenceOnOnePhysicalInverseWindow
import KnotHolonomy.ProofExecution20261113.OriginalEachPhysicalChosenWindowGivesTheActualTransportOfEveryLoopInItsOpenNeighborhood

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy hiding V
open B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open KnotHolonomy.FullContracts20261013.CobordismPerturbations (ConnectionCore coreConnection)
open B2853ActualLoopImageCutoffs
open private complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V E4)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalRegularSourceReadsRecoverTheActualSmoothOrdinaryFrameChange

open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalAChosenPhysicalLiftChangesSmoothlyToTheActualNormalizedLoopFrame OriginalTheSameTransportedGaugeOnTheCurveReadsThePhysicalReferenceAndTheActualPerturbationTogether
set_option synthInstance.maxHeartbeats 1750000
set_option maxHeartbeats 59000000
set_option maxRecDepth 58000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false
open OriginalTheSmoothChangeOnAnOrdinaryPatchCarriesTheSamePhysicalReadingsToTheActualLoopVelocity
set_option maxHeartbeats 76000000
open OriginalThePhysicalVelocityInOneOrdinaryPatchGivesTheLoopOperatorAtEveryLiftedDerivative OriginalEveryContinuousLiftVelocityHasItsExactReferenceOnOnePhysicalInverseWindow
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (ClosedBall)
open scoped Classical
set_option maxHeartbeats 125000000
set_option maxRecDepth 69000

open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ManifoldConnections
open OriginalTheSamePhysicalVelocityApproximatesAllCutColumnsUniformlyInOneOrdinaryPatch
open private physical_action_in_the_rotated_frame rotate_the_section_derivative from
  KnotHolonomy.ProofExecution20261113.OriginalEachPhysicalChosenWindowGivesTheActualTransportOfEveryLoopInItsOpenNeighborhood

open OriginalThePrescribedAtomAndItsFixedCutoffGiveTheSameOrdinaryVelocityLimitOnEveryBufferedPatch OriginalOnePhysicalInverseWindowHasItsGaugeEquationForEveryLiftAndOneCommonNormalizedAction
set_option maxHeartbeats 361000000
set_option maxRecDepth 95000
set_option synthInstance.maxHeartbeats 3700000

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalLiftIntoThePrescribedFrameHasTheSameClassicalEquationWithTheTrueCutColumnLimit

universe u

variable {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}

/-- Produce a frame before any gauge is specified. Equality of the
observations is available for every section, including nonsmooth ones. -/
private theorem observed_frame
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let E := S.bundle
    let P := ASDGeometry.Complement S.completion
    ∀ (p : P) (chosen ordinary : ASDAdjoint.Section E → V)
      (σ : V ≃ₗᵢ[ℝ] V),
      let observes := fun (read : ASDAdjoint.Section E → V)
          (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
        ∀ (Y : ASDAdjoint.Section E) (w : E.Fiber p),
          ASDAdjoint.AdjointFiber.toEnd SU2Model (read Y) (F w) =
            F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (Y p) w)
      (∀ Y, chosen Y = σ (ordinary Y)) →
      (∃ F, observes chosen F) →
      ∃ F, observes (fun Y => σ (ordinary Y)) F := by
  intro E P p chosen ordinary σ observes hread hframe
  obtain ⟨F, hF⟩ := hframe
  refine ⟨F, ?_⟩
  intro Y w
  have h := hF Y w
  rw [hread Y] at h
  exact h

/-- Restrict the ordinary inverse chart along the lift without losing
the fixed frame domain or the original neighborhood of the plateau. -/
private theorem domains_of_lift
    {P : Type*} (ψ : E4 → P) (D U : Set E4) (W F T : Set P)
    (hDU : D ⊆ U) (hW : MapsTo ψ U W) (hF : W ⊆ F)
    (hT : ∀ z ∈ D, ψ z ∈ T) :
    MapsTo ψ D W ∧ MapsTo ψ D F ∧ MapsTo ψ D T := by
  have hinto : MapsTo ψ D W := by
    intro z hz
    exact hW (hDU hz)
  refine ⟨hinto, ?_, ?_⟩
  · intro z hz
    exact hF (hinto hz)
  · intro z hz
    exact hT z hz

/-- Specialize the two estimates for the whole family at the row of
the gauge equation. All three conclusions refer to the same value,
even for a vanishing tangent. -/
private theorem read_one_row
    (S : ASDSetup.Raw.{u} disk ν omega) (Z : Atom S)
    (θ : ASDGeometry.Complement S.completion → ℝ)
    (x : ℕ → S.Configuration) (D₀ : ℝ) (v : E4) :
    letI := S.completion.ambientCharts
    let E := S.bundle
    ∀ (p : ASDGeometry.Complement S.completion) (u : TangentSpace (𝓡 4) p)
      (M : ℕ → Matrix2) (n : ℕ) (dG G P₀ : Matrix2),
      dG = G * M n - P₀ * G →
      (∀ (j : ℕ) (b : ActualCore S) (A₁ : ASDConfiguration.SmoothSU2Connection E),
        A₁.val.val = coreConnection S b →
        ‖cutColumnMatrix E Z.frameChart θ A₁ p u - M j‖ ≤
          D₀ * (∑ i : Fin 4, ‖v i‖) * dist (actualCoreOf S b) (x j)) →
      (∀ (j : ℕ) (b : ℕ → ActualCore S) (A₁ : ℕ → ASDConfiguration.SmoothSU2Connection E),
        (∀ m, (A₁ m).val.val = coreConnection S (b m)) →
        Tendsto (fun m => dist (actualCoreOf S (b m)) (x j)) atTop (𝓝 0) →
        let F := fun m => cutColumnMatrix E Z.frameChart θ (A₁ m) p u
        Tendsto F atTop (𝓝 (M j)) ∧ limUnder atTop F = M j) →
      ∃ M₀ : Matrix2,
        dG = G * M₀ - P₀ * G ∧
        (∀ (b : ActualCore S) (A₁ : ASDConfiguration.SmoothSU2Connection E),
          A₁.val.val = coreConnection S b →
          ‖cutColumnMatrix E Z.frameChart θ A₁ p u - M₀‖ ≤
            D₀ * (∑ i : Fin 4, ‖v i‖) * dist (actualCoreOf S b) (x n)) ∧
        ∀ (b : ℕ → ActualCore S) (A₁ : ℕ → ASDConfiguration.SmoothSU2Connection E),
          (∀ m, (A₁ m).val.val = coreConnection S (b m)) →
          Tendsto (fun m => dist (actualCoreOf S (b m)) (x n)) atTop (𝓝 0) →
          let F := fun m => cutColumnMatrix E Z.frameChart θ (A₁ m) p u
          Tendsto F atTop (𝓝 M₀) ∧ limUnder atTop F = M₀ := by
  let := S.completion.ambientCharts
  intro E p u M n dG G P₀ heq herr hlim
  exact ⟨M n, heq, herr n, hlim n⟩

theorem the_prescribed_atom_has_one_ordinary_lift_and_a_smooth_operator_for_the_actual_gauge_and_all_core_errors :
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
      ∀ (A : ℕ → Fin 4 → Model 4 → V),
        let e := S4StereographicMetric.basis
        (∀ n k, ContinuousOn (A n k) X) →
        (∀ᵐ z ∂(volume : Measure (Model 4)).restrict X,
          ∀ n k, A n k z = t • ∑ i : Fin 4, (L (e k)) i • A₀ n i (α z)) →
    ∀ (Z : Atom S) (W : Set P) (θ : P → ℝ),
    IsOpen W → a ∈ W → W ⊆ complementFrameDomain E Z.frameChart →
    (∀ j, ASDConfiguration.SmoothSection E (cutColumn E Z.frameChart θ j)) →
    (∀ p ∈ W, θ =ᶠ[𝓝 p] (fun _ => 1)) →
      ∃ (D : Set E4) (H : E4 → E4) (P₀ : E4 × (Fin 4 → V) → E4 →L[ℝ] Matrix2)
        (D₀ : ℝ),
        let ψ := (χ a).symm
        let R₁ := restrictedFrame E Z.frameChart
        IsOpen D ∧ χ a a ∈ D ∧ D ⊆ (χ a).target ∧ MapsTo ψ D W ∧
          0 ≤ D₀ ∧ H (χ a a) = y ∧ ContDiffOn ℝ ∞ H D ∧ MapsTo H D X ∧
          (∀ z ∈ D, q (H z) = (ψ z).val) ∧
          ContDiffOn ℝ ∞ P₀ (D ×ˢ Set.univ) ∧
          (∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
            (U : Set Y) (φ : Y → E4), IsOpen U → ContDiffOn ℝ ∞ φ U → MapsTo φ U D →
            ContDiffOn ℝ ∞ (H ∘ φ) U ∧
            ContDiffOn ℝ ∞ (fun p : Y × (Fin 4 → V) =>
              (P₀ (φ p.1, p.2)).comp (fderiv ℝ φ p.1)) (U ×ˢ Set.univ)) ∧
        ∀ (f : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p)
          (g : ℕ → P → SU2) (u₀ : ℕ → E4 → SU2) (B : ℕ → E4 → Fin 4 → V),
        let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
        let Q := fun n z => (u₀ n z : Matrix2)
        (∀ n p v w, E.Hermitian p (f n p v) (f n p w) = E.Hermitian p v w) →
        (∀ n p v w, E.Determinant p (f n p v) (f n p w) = E.Determinant p v w) →
        (∀ n z, z ∈ X → ∀ p : P, q z = p.val → ∀ A₁ : E.Fiber p ≃ₗᵢ[ℂ] SU2Model,
          Frame i (α z) p A₁ → ∀ v, op (Q n z) (A₁ v) = A₁ (f n p v)) →
        (∀ n p w, op (g n p : Matrix2) (R₁ p w) = R₁ p (f n p w)) →
        (∀ n, ContDiffOn ℝ 1 (Q n) X ∧ ∀ z ∈ X, ∀ j,
          fderiv ℝ (Q n) z (e j) = Q n z * matrixRead (A n j z) -
            matrixRead (B n z j) * Q n z) →
        let G₀ := fun n z => (g n (ψ z) : Matrix2)
        ∀ n, ∀ z ∈ D, DifferentiableAt ℝ (G₀ n) z ∧
        ∀ v : E4,
          let p := ψ z
          let u := mfderiv 𝓘(ℝ, E4) (𝓡 4) ψ z
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
          ∃ M₀ : Matrix2,
            fderiv ℝ (G₀ n) z v = G₀ n z * M₀ - P₀ (z, B n (H z)) v * G₀ n z ∧
            (∀ (b : ActualCore S) (A₁ : ASDConfiguration.SmoothSU2Connection E),
              A₁.val.val = coreConnection S b →
              ‖cutColumnMatrix E Z.frameChart θ A₁ p u - M₀‖ ≤
                D₀ * (∑ j : Fin 4, ‖v j‖) * dist (actualCoreOf S b) (x n)) ∧
            ∀ (b : ℕ → ActualCore S) (A₁ : ℕ → ASDConfiguration.SmoothSU2Connection E),
              (∀ m, (A₁ m).val.val = coreConnection S (b m)) →
              Tendsto (fun m => dist (actualCoreOf S (b m)) (x n)) atTop (𝓝 0) →
              let F := fun m => cutColumnMatrix E Z.frameChart θ (A₁ m) p u
              Tendsto F atTop (𝓝 M₀) ∧ limUnder atTop F = M₀ := by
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
    hi hj ht hα himage hlifts hX hsmall hy hbase
    A e hA hae Z W θ hW ha hdomain hcols hone
  obtain ⟨r', F', hphys, hr', hcoeff, hA'⟩ := hj.2.2
  obtain ⟨U, D₀, hU, haU, _, hUW, hD₀, hsamples⟩ :=
    the_chosen_cut_columns_read_both_native_derivatives_and_the_unique_limit_of_all_approximating_cores
      S hG a R' hj.1 hj.2.1 Z W θ hW ha hdomain hcols hone
  obtain ⟨B', hB', heq, hphysical⟩ :=
    hsamples x A' r' F' hphys hr' hcoeff hA'
  obtain ⟨D, H, σ, hD, haD, hDU, htarget, htriv, hcenter, hmap, hH, hσ, hpoint⟩ :=
    the_continuous_chosen_rows_and_the_ordinary_physical_rows_share_one_reference_derivative_on_a_whole_lift
      S hG x i R A₀ L t α O X y a R' A'
        hi hj ht hα himage hlifts hX hsmall hy hbase U hU haU
        A B' (fun n j => ⟨hA n j, hB' n j⟩) hae heq
  let ψ := (χ a).symm
  obtain ⟨hDW, hR, hT⟩ :=
    domains_of_lift ψ D U W (complementFrameDomain E Z.frameChart)
      (T a).baseSet hDU hUW hdomain htriv
  let read := fun z (Y₀ : ASDAdjoint.Section E) =>
    σ z ((T a).continuousLinearMapAt ℝ (ψ z) (Y₀ (ψ z)))
  let frame := fun z (F : E.Fiber (ψ z) ≃ₗᵢ[ℂ] SU2Model) =>
    ∀ (Y₀ : ASDAdjoint.Section E) (w : E.Fiber (ψ z)),
      ASDAdjoint.AdjointFiber.toEnd SU2Model (read z Y₀) (F w) =
        F (ASDAdjoint.AdjointFiber.toEnd _ (Y₀ (ψ z)) w)
  have hframes : ∀ z ∈ D, ∃ F, frame z F := by
    intro z hz
    obtain ⟨_, hobs, hframe, _⟩ := hpoint z hz
    exact observed_frame S (ψ z)
      (fun Y₀ => obs i Y₀ (α (H z))) (fun Y₀ => obs (.inl a) Y₀ z)
      (σ z) hobs hframe
  obtain ⟨P₀, hP₀, hpull, hsolve⟩ :=
    the_actual_normalized_gauge_has_the_same_velocity_equation_on_the_whole_chosen_inverse_window
      S Z a D σ hD htarget hT hR hσ hframes H X hH hX hmap
  refine ⟨D, H, P₀, D₀, hD, haD, htarget, hDW, hD₀, hcenter, hH, hmap,
    fun z hz => (hpoint z hz).1, hP₀, hpull, ?_⟩
  intro f g u₀ B op Q hHerm hDet haction hg hrow G₀ n z hz
  have hcompatible : ∀ w ∈ D, ∃ F, frame w F ∧
      ∀ j v, op (Q j (H w)) (F v) = F (f j (ψ w) v) := by
    intro w hw
    obtain ⟨hq, hobs, hframe, _⟩ := hpoint w hw
    exact physical_action_in_the_rotated_frame S (ψ w)
      (fun Y₀ => obs i Y₀ (α (H w))) (fun Y₀ => obs (.inl a) Y₀ w)
      (σ w) (fun j => Q j (H w)) (fun j => f j (ψ w))
      hobs hframe (fun j => haction j (H w) (hmap hw) (ψ w) hq)
  let rows := fun j k w => B j w k
  obtain ⟨hdiff, hequation⟩ :=
    hsolve f hHerm hDet g hg u₀ A rows hrow hcompatible n z hz
  refine ⟨hdiff, ?_⟩
  intro v p u
  obtain ⟨r, r₁, d, hsum, hordinary, hnormalized, herror, hlimit⟩ :=
    hphysical z (hDU hz) v
  obtain ⟨r₀, htransfer, hchosenRows⟩ :=
    (hpoint z hz).2.2.2 v r d hsum
  have hchosen :=
    rotate_the_section_derivative S a σ z v r r₀ htransfer hordinary
  have heqn := hequation v r₀ r₁ (d n) hchosen hnormalized (hchosenRows n)
  let U₁ := normalizedActualAdjointFrame E Z.frameChart
  let matrices := fun j => matrixRead (r₁ + U₁ p ((T a).symm p (d j)))
  exact read_one_row S Z θ x D₀ v p u matrices n
    (fderiv ℝ (G₀ n) z v) (G₀ n z) (P₀ (z, B n (H z)) v)
    heqn herror hlimit

end KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalLiftIntoThePrescribedFrameHasTheSameClassicalEquationWithTheTrueCutColumnLimit
