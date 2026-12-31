import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalVelocityApproximatesAllCutColumnsUniformlyInOneOrdinaryPatch
import KnotHolonomy.ProofExecution20261113.OriginalEveryContinuousLiftVelocityHasItsExactReferenceOnOnePhysicalInverseWindow
import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalVelocityInOneOrdinaryPatchGivesTheLoopOperatorAtEveryLiftedDerivative
import KnotHolonomy.ProofExecution20261113.OriginalEachPhysicalChosenWindowGivesTheActualTransportOfEveryLoopInItsOpenNeighborhood
import KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryPatchAlongTheActualLoopHasTheSameReferenceAndDirectionalReadingAsTheLimit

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
open private ordinary_velocity from
  KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryPatchAlongTheActualLoopHasTheSameReferenceAndDirectionalReadingAsTheLimit
set_option maxHeartbeats 164000000
set_option maxRecDepth 74000

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryActualWindowHasOneNormalizedPatchGivingTheFullTwoVelocityEstimateOnEverySmoothCurve

universe u

private abbrev patchOperatorGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] patchOperatorGroup

variable {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}

/-- The inverse patch lies in the original chart. Its cutoff is locally
one at the physical point itself, independently of any chosen curve. -/
private theorem ordinary_coordinates_and_cutoff
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M]
    (a : M) (D W : Set E4) (θ : M → ℝ) :
    let χ := extChartAt (𝓡 4) a
    let Ω := χ.source ∩ χ ⁻¹' D
    D ⊆ W →
    (∀ z ∈ W, θ =ᶠ[𝓝 (χ.symm z)] (fun _ => 1)) →
    ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ χ Ω ∧
      ∀ p ∈ Ω, θ =ᶠ[𝓝 p] (fun _ => 1) := by
  intro χ Ω hDW hone
  have hs : ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ χ χ.source := by
    unfold χ
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt (I := 𝓡 4) (x := a) (n := ∞)
  refine ⟨hs.mono (fun _ hp => hp.1), ?_⟩
  intro p hp
  have h := hone (χ p) (hDW hp.2)
  rw [χ.left_inv hp.1] at h
  exact h

/-- Evaluate the same linear reading after moving the base point and
velocity together. The tangent-space identification is the canonical
one and reduces to the identity after substitution. -/
private theorem same_cut_matrix
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let P := ASDGeometry.Complement G
    ∀ (b : P) (θ : P → ℝ) (A : ASDConfiguration.SmoothSU2Connection E)
      (p q : P), p = q →
      ∀ (w : TangentSpace (𝓡 4) p) (v : TangentSpace (𝓡 4) q),
      w = tangentSpaceCast (𝓡 4) q p v →
      cutColumnMatrix E b θ A p w = cutColumnMatrix E b θ A q v := by
  intro G E P b θ A p q hp w v hw
  subst p
  have he : w = v := hw
  subst w
  rfl

/-- The uniform estimate uses the ordinary speed even when its reference
matrix is subsequently written using the chosen lift speed. -/
private theorem core_error_on_curve
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    ∀ (a b : P) (θ : P → ℝ) (x : ℕ → S.Configuration)
      (γ : ℝ → P) (s : ℝ) (w : E4) (C : ℝ) (P₀ : ℕ → Matrix2),
      let χ := extChartAt (𝓡 4) a
      let z := χ (γ s)
      let u := mfderiv 𝓘(ℝ, E4) (𝓡 4) χ.symm z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w)
      ContinuousAt γ s → γ s ∈ χ.source →
      HasDerivAt (fun t => χ (γ t)) w s →
      (∀ (n : ℕ) (p : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection E),
        A.val.val = coreConnection S p →
        ‖cutColumnMatrix E b θ A (χ.symm z) u - P₀ n‖ ≤
          C * (∑ j : Fin 4, ‖w j‖) * dist (actualCoreOf S p) (x n)) →
      ∀ (n : ℕ) (p : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection E),
        A.val.val = coreConnection S p →
        ‖cutColumnMatrix E b θ A (γ s) (realCurveTangent (𝓡 4) γ s) - P₀ n‖ ≤
          C * (∑ j : Fin 4, ‖w j‖) * dist (actualCoreOf S p) (x n) := by
  intro G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E P
  let : MeasurableSpace P := borel _
  intro a b θ x γ s w C P₀ χ z u hc hsrc hw herror n p A hA
  have hp : χ.symm z = γ s := χ.left_inv hsrc
  have hu : u = tangentSpaceCast (𝓡 4) (γ s) (χ.symm z)
      (realCurveTangent (𝓡 4) γ s) :=
    ordinary_velocity a γ s w hc hsrc hw
  have heq := same_cut_matrix S b θ A (χ.symm z) (γ s) hp u
    (realCurveTangent (𝓡 4) γ s) hu
  exact (congrArg (fun M : Matrix2 => ‖M - P₀ n‖) heq).symm.le.trans (herror n p A hA)

theorem each_physical_window_has_the_corrected_gauge_equation_and_the_core_error_for_the_two_actual_velocities :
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
      ∀ (A : ℕ → Fin 4 → Model 4 → V) (Q : ℕ → Model 4 → Matrix2)
        (f : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
        let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
        let e := S4StereographicMetric.basis
        (∀ n k, ContinuousOn (A n k) X) →
        (∀ᵐ z ∂(volume : Measure (Model 4)).restrict X,
          ∀ n k, A n k z = t • ∑ i : Fin 4, (L (e k)) i • A₀ n i (α z)) →
        (∀ n p v w, E.Hermitian p (f n p v) (f n p w) = E.Hermitian p v w) →
        (∀ n p v w, E.Determinant p (f n p v) (f n p w) = E.Determinant p v w) →
        (∀ n z, z ∈ X → ∀ p : P, q z = p.val → ∀ A₁ : E.Fiber p ≃ₗᵢ[ℂ] SU2Model,
          Frame i (α z) p A₁ → ∀ v, op (Q n z) (A₁ v) = A₁ (f n p v)) →
        ∃ (Ω : Set P) (h : P → Model 4) (b : P) (θ : P → ℝ) (D₀ : ℝ),
          let K := restrictedFrame E b
          IsOpen Ω ∧ a ∈ Ω ∧
          ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ h Ω ∧
          ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ (χ a) Ω ∧ MapsTo h Ω X ∧
          (∀ j, ASDConfiguration.SmoothSection E (cutColumn E b θ j)) ∧
          (∀ p ∈ Ω, θ =ᶠ[𝓝 p] (fun _ => 1)) ∧
          ∀ (γ : ℝ → P) (s : ℝ), ContMDiff 𝓘(ℝ, ℝ) (𝓡 4) ∞ γ → γ s ∈ Ω →
            ∀ v w : Model 4,
              HasDerivAt (fun t => h (γ t)) v s →
              HasDerivAt (fun t => χ a (γ t)) w s →
              ∃ (T : ℝ → Matrix2 →L[ℝ] Matrix2) (dT : Matrix2 →L[ℝ] Matrix2) (r₀ : Matrix2),
                HasDerivAt T dT s ∧
                (∀ M, dT M = T s M * r₀ - r₀ * T s M) ∧
                (∃ D : Matrix2, D * star D = 1 ∧ star D * D = 1 ∧
                  ∀ M, T s M = D * M * star D) ∧
                (∀ n, ∀ᶠ t in 𝓝 s, ∀ z,
                  op (T t (Q n (h (γ t)))) (K (γ t) z) = K (γ t) (f n (γ t) z)) ∧
                ∀ (n : ℕ) (p : ActualCore S) (A₁ : ASDConfiguration.SmoothSU2Connection E),
                  A₁.val.val = coreConnection S p →
                  ‖cutColumnMatrix E b θ A₁ (γ s) (realCurveTangent (𝓡 4) γ s) -
                    (T s (∑ k : Fin 4, v k • matrixRead (A n k (h (γ s)))) + r₀)‖ ≤
                      D₀ * (∑ k : Fin 4, ‖w k‖) * dist (actualCoreOf S p) (x n) := by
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
    A Q f op e hA hae hHerm hDet haction
  obtain ⟨r', F', hphys, hr', hcoeff, hA'⟩ := hj.2.2
  obtain ⟨W, B, X₀, θ, D₀, hW, hwW, _, _, hdomain, hcols, hone,
      hB, heq, hphysical⟩ :=
    the_one_ordinary_neighborhood_supplies_both_reference_derivatives_and_a_uniform_core_error
      S hG a R' hj.1 hj.2.1 x A' r' F' hphys hr' hcoeff hA'
  obtain ⟨D, H, σ, hD, haD, hDW, htarget, htriv, _, hmap, hH, hσ, hpoint⟩ :=
    the_continuous_chosen_rows_and_the_ordinary_physical_rows_share_one_reference_derivative_on_a_whole_lift
      S hG x i R A₀ L t α O X y a R' A'
        hi hj ht hα himage hlifts hX hsmall hy hbase W hW hwW
        A B (fun n j => ⟨hA n j, hB n j⟩) hae heq
  let ψ := (χ a).symm
  let Ω := (χ a).source ∩ χ a ⁻¹' D
  let h := fun p => H (χ a p)
  let b := X₀.frameChart
  have hT : MapsTo ψ D (T a).baseSet := fun {z} hz => htriv z hz
  have hR : MapsTo ψ D (complementFrameDomain E b) :=
    fun {_} hz => hdomain (hDW hz)
  let read := fun z (Y₀ : ASDAdjoint.Section E) =>
    σ z ((T a).continuousLinearMapAt ℝ (ψ z) (Y₀ (ψ z)))
  let frame := fun z (F : E.Fiber (ψ z) ≃ₗᵢ[ℂ] SU2Model) =>
    ∀ (Y₀ : ASDAdjoint.Section E) (w : E.Fiber (ψ z)),
      ASDAdjoint.AdjointFiber.toEnd SU2Model (read z Y₀) (F w) =
        F (ASDAdjoint.AdjointFiber.toEnd _ (Y₀ (ψ z)) w)
  have hframes : ∀ z ∈ D, ∃ F, frame z F ∧
      ∀ n w, op (Q n (H z)) (F w) = F (f n (ψ z) w) := by
    intro z hz
    obtain ⟨hq, hobs, hframe, _⟩ := hpoint z hz
    exact physical_action_in_the_rotated_frame S (ψ z)
      (fun Y₀ => obs i Y₀ (α (H z))) (fun Y₀ => obs (.inl a) Y₀ z)
      (σ z) (fun n => Q n (H z)) (fun n => f n (ψ z))
      hobs hframe (fun n => haction n (H z) (hmap hz) (ψ z) hq)
  obtain ⟨hopen, hcenter, hsmooth, hinto, hloop⟩ :=
    the_actual_inverse_patch_supplies_the_transported_equation_at_the_derivative_of_the_chosen_lift
      S X₀ a D σ hD htarget hT hR hσ haD H X Q A f
        hH hmap hHerm hDet hframes
  obtain ⟨hchart, hcut⟩ :=
    ordinary_coordinates_and_cutoff a D W θ hDW hone
  refine ⟨Ω, h, b, θ, D₀, hopen, hcenter, hsmooth, hchart, hinto, hcols, hcut, ?_⟩
  intro γ s hγ hp v w hv hw
  let z := χ a (γ s)
  have hz : z ∈ D := hp.2
  obtain ⟨r, r₁, d, hsum, hordinary, hnormalized, herror⟩ :=
    hphysical z (hDW hz) w
  let U := normalizedActualAdjointFrame E b
  let P₀ := fun n => matrixRead (r₁ + U (ψ z) ((T a).symm (ψ z) (d n)))
  have hbound := core_error_on_curve S a b θ x γ s w D₀ P₀
    hγ.continuous.continuousAt hp.1 hw herror
  obtain ⟨r₀, htransfer, hchosenRows⟩ := (hpoint z hz).2.2.2 w r d hsum
  have hchosen :=
    rotate_the_section_derivative S a σ z w r r₀ htransfer hordinary
  have hresult := hloop γ s P₀ hγ hp (by
    intro w' hw'
    have he : w' = w := hw'.unique hw
    subst w'
    exact ⟨r₀, r₁, d, hchosen, hnormalized, hchosenRows, fun _ => rfl⟩) v hv
  obtain ⟨L₀, dL, c, hd, hcomm, hunit, hgauge, href⟩ := hresult
  refine ⟨L₀, dL, c, hd, hcomm, hunit, hgauge, ?_⟩
  intro n p A₁ hcore
  rw [href n]
  exact hbound n p A₁ hcore

end KnotHolonomy.ProofExecution20261113.OriginalEveryActualWindowHasOneNormalizedPatchGivingTheFullTwoVelocityEstimateOnEverySmoothCurve
