import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalVelocityInOneOrdinaryPatchGivesTheLoopOperatorAtEveryLiftedDerivative
import KnotHolonomy.ProofExecution20261113.OriginalEveryContinuousLiftVelocityHasItsExactReferenceOnOnePhysicalInverseWindow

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
private abbrev localGaugeOperatorGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] localGaugeOperatorGroup

namespace KnotHolonomy.ProofExecution20261113.OriginalEachPhysicalChosenWindowGivesTheActualTransportOfEveryLoopInItsOpenNeighborhood

universe u

variable {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}

/-- The frame implementing the chosen observation also implements the
rotated ordinary observation. Keep the same frame for every index. -/
private theorem physical_action_in_the_rotated_frame
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let E := S.bundle
    let P := ASDGeometry.Complement S.completion
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    ∀ (p : P) (chosen ordinary : ASDAdjoint.Section E → V)
      (σ : V ≃ₗᵢ[ℝ] V) (Q : ℕ → Matrix2)
      (f : ℕ → E.Fiber p ≃L[ℂ] E.Fiber p),
      let observes := fun (read : ASDAdjoint.Section E → V)
          (B : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
        ∀ (Y : ASDAdjoint.Section E) (w : E.Fiber p),
          ASDAdjoint.AdjointFiber.toEnd SU2Model (read Y) (B w) =
            B (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (Y p) w)
      (∀ Y, chosen Y = σ (ordinary Y)) →
      (∃ B, observes chosen B) →
      (∀ n B, observes chosen B → ∀ w, op (Q n) (B w) = B (f n w)) →
      ∃ B, observes (fun Y => σ (ordinary Y)) B ∧
        ∀ n w, op (Q n) (B w) = B (f n w) := by
  intro E P op p chosen ordinary σ Q f observes hread hframe haction
  obtain ⟨B, hB⟩ := hframe
  refine ⟨B, ?_, ?_⟩
  · intro Y w
    have h := hB Y w
    rw [hread Y] at h
    exact h
  · intro n w
    exact haction n B hB w

/-- Apply the derivative law to the actual section read in the
ordinary trivialization. The tangent stays in the inverse chart fiber. -/
private theorem rotate_the_section_derivative
    (S : ASDSetup.Raw.{u} disk ν omega) :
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
    ∀ (a : P) (σ : E4 → V ≃ₗᵢ[ℝ] V) (z v : E4) (r r₀ : V),
      let q := (extChartAt (𝓡 4) a).symm
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      let w := mfderiv 𝓘(ℝ, E4) (𝓡 4) q z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
      let read := fun (Y : ASDAdjoint.Section E) t =>
        T.continuousLinearMapAt ℝ (q t) (Y (q t))
      let nativeRead := fun (Y : ASDAdjoint.Section E) =>
        T.continuousLinearMapAt ℝ (q z) (S.nativeAdjoint.val Y (q z) w)
      (∀ s : E4 → V, DifferentiableAt ℝ s z →
        let h := fun t => σ t (s t)
        DifferentiableAt ℝ h z ∧
          fderiv ℝ h z v + bracket r₀ (h z) = σ z (fderiv ℝ s z v + bracket r (s z))) →
      (∀ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y →
        DifferentiableAt ℝ (read Y) z ∧
          fderiv ℝ (read Y) z v + bracket r (read Y z) = nativeRead Y) →
      ∀ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y →
        let h := fun t => σ t (read Y t)
        DifferentiableAt ℝ h z ∧
          fderiv ℝ h z v + bracket r₀ (h z) = σ z (nativeRead Y) := by
  intro G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P a σ z v r r₀ q T w read nativeRead hrotate hordinary Y hY h
  obtain ⟨hdiff, heq⟩ := hordinary Y hY
  obtain ⟨hrot, hformula⟩ := hrotate (read Y) hdiff
  exact ⟨hrot, hformula.trans (congrArg (fun b => σ z b) heq)⟩

/-- Restrict the ordinary frame domain and the trivialization domain
to the same inverse window used for every slice. -/
private theorem inverse_window_domains
    {P : Type*} (q : E4 → P) (D W : Set E4) (base domain : Set P)
    (hDW : D ⊆ W) (hbase : ∀ z ∈ D, q z ∈ base)
    (hdomain : MapsTo q W domain) :
    MapsTo q D base ∧ MapsTo q D domain ∧
      ∀ (χ : P → E4) (source : Set P) (p : P),
        p ∈ source ∩ χ ⁻¹' D → p ∈ source ∧ χ p ∈ W := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    exact hbase z hz
  · intro z hz
    exact hdomain (hDW hz)
  · intro χ source p hp
    exact ⟨hp.1, hDW hp.2⟩


theorem the_chosen_gauge_on_one_window_supplies_its_full_loop_equation_on_a_common_open_neighborhood :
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
        ∀ (X₀ : Atom S) (Q : ℕ → Model 4 → Matrix2)
          (f : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
        let R₁ := restrictedFrame E X₀.frameChart
        let U := normalizedActualAdjointFrame E X₀.frameChart
        let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
        let I₀ := Icc (0 : ℝ) 1
        let Y := ↥(tsupport X₀.ζ) × Fin X₀.arity × ↥I₀
        let τ := fun y : Y => y.2.2.val
        let c := extChartAt (𝓡 4) X₀.baseChart
        let γ := fun (y : Y) s => X₀.Q y.2.1 (c y.1.val, s)
        let p₀ := fun y => γ y (τ y)
        MapsTo (χ a).symm W (complementFrameDomain E X₀.frameChart) →
        (∀ n p v w, E.Hermitian p (f n p v) (f n p w) = E.Hermitian p v w) →
        (∀ n p v w, E.Determinant p (f n p v) (f n p w) = E.Determinant p v w) →
        (∀ n z, z ∈ X → ∀ p : P, q z = p.val → ∀ A₁ : E.Fiber p ≃ₗᵢ[ℂ] SU2Model,
          Frame i (α z) p A₁ → ∀ v, op (Q n z) (A₁ v) = A₁ (f n p v)) →
        ∀ P₀ : ℕ → Y → Matrix2,
        (∀ y : Y, p₀ y ∈ (χ a).source → χ a (p₀ y) ∈ W → ∀ v : Model 4,
              HasDerivAt (fun s => χ a (γ y s)) v (τ y) →
              let z := χ a (p₀ y)
              let w := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (χ a).symm z
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
              ∃ (r₀ r₁ : V) (d : ℕ → V),
                (∀ n, (∑ k : Fin 4, v k • B n k z) = r₀ + d n) ∧
                (∀ Y₀ : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y₀ →
                  let s := fun t => (T a).continuousLinearMapAt ℝ ((χ a).symm t) (Y₀ ((χ a).symm t))
                  DifferentiableAt ℝ s z ∧ fderiv ℝ s z v + bracket r₀ (s z) =
                    (T a).continuousLinearMapAt ℝ ((χ a).symm z) (S.nativeAdjoint.val Y₀ ((χ a).symm z) w)) ∧
                (∀ Y₀ : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y₀ →
                  let s := fun t => U t (Y₀ t)
                  ContMDiffAt (𝓡 4) 𝓘(ℝ, V) ∞ s ((χ a).symm z) ∧
                  mvfderiv (𝓡 4) s ((χ a).symm z) w + bracket r₁ (s ((χ a).symm z)) =
                    U ((χ a).symm z) (S.nativeAdjoint.val Y₀ ((χ a).symm z) w)) ∧
                ∀ n, P₀ n y = ASDAdjoint.modelMatrix
                  (r₁ + U ((χ a).symm z) ((T a).symm ((χ a).symm z) (d n)))) →
        ∃ (Ω : Set P) (h : P → Model 4), IsOpen Ω ∧ a ∈ Ω ∧
          ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ h Ω ∧ MapsTo h Ω X ∧
          ∀ y : Y, p₀ y ∈ Ω → ∀ v : Model 4,
            HasDerivAt (fun s => h (γ y s)) v (τ y) →
            ∃ (T : ℝ → Matrix2 →L[ℝ] Matrix2) (dT : Matrix2 →L[ℝ] Matrix2) (r : Matrix2),
              HasDerivAt T dT (τ y) ∧
              (∀ M, dT M = T (τ y) M * r - r * T (τ y) M) ∧
              (∃ D : Matrix2, D * star D = 1 ∧ star D * D = 1 ∧
                ∀ M, T (τ y) M = D * M * star D) ∧
              (∀ n, ∀ᶠ s in 𝓝 (τ y), ∀ w,
                op (T s (Q n (h (γ y s)))) (R₁ (γ y s) w) = R₁ (γ y s) (f n (γ y s) w)) ∧
              ∀ n, T (τ y) (∑ j : Fin 4, v j • matrixRead (A n j (h (p₀ y)))) + r = P₀ n y := by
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
    X₀ Q f R₁ U op I₀ Y τ c γ p₀ hdomain hHerm hDet haction P₀ hphysical
  obtain ⟨D, H, σ, hD, haD, hDW, htarget, htriv, _, hmap, hH, hσ, hpoint⟩ :=
    the_continuous_chosen_rows_and_the_ordinary_physical_rows_share_one_reference_derivative_on_a_whole_lift
      S hG x i R A₀ L t α O X y a R' A'
        hi hj ht hα himage hlifts hX hsmall hy hbase W hW hwW
        A B hAB hA hB
  let ψ := (χ a).symm
  let Ω := (χ a).source ∩ χ a ⁻¹' D
  let h := fun p => H (χ a p)
  obtain ⟨hT, hR, hrestrict⟩ :=
    inverse_window_domains ψ D W (T a).baseSet
      (complementFrameDomain E X₀.frameChart) hDW htriv hdomain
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
  refine ⟨Ω, h, hopen, hcenter, hsmooth, hinto, ?_⟩
  intro b hb
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 4) ∞ (γ b) :=
    X₀.smoothSlices b.2.1 (c b.1.val)
  have hp : γ b (τ b) ∈ Ω := hb
  obtain ⟨hsrc, hw⟩ := hrestrict (χ a) (χ a).source (p₀ b) hb
  let z := χ a (p₀ b)
  have hz : z ∈ D := hb.2
  have hvelocity := (hpoint z hz).2.2.2
  refine hloop (γ b) (τ b) (fun n => P₀ n b) hγ hp ?_
  intro v hv
  obtain ⟨r, r₁, d, hsum, hordinary, hnormalized, hreference⟩ :=
    hphysical b hsrc hw v hv
  obtain ⟨r₀, htransfer, hchosenRows⟩ := hvelocity v r d hsum
  have hchosen :=
    rotate_the_section_derivative S a σ z v r r₀ htransfer hordinary
  exact ⟨r₀, r₁, d, hchosen, hnormalized, hchosenRows, hreference⟩

end KnotHolonomy.ProofExecution20261113.OriginalEachPhysicalChosenWindowGivesTheActualTransportOfEveryLoopInItsOpenNeighborhood
