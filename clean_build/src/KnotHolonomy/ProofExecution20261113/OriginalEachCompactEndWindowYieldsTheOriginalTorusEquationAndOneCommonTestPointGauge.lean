import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalWindowCoverOfAnEndTorusSuppliesItsCorrectedGaugeEquationForAllActualRestrictions
import KnotHolonomy.ProofExecution20261113.OriginalEachRetainedCompactGaugeHasTheActualLoopEquationsAndTheSameAnchorActions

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
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations (EndRestrictionOutput)
open private endSlice from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
open OriginalEveryActualWindowHasOneNormalizedPatchGivingTheFullTwoVelocityEstimateOnEverySmoothCurve OriginalTheTrueEndWindowsAndVanishingCoreGapsGiveOneUniformEquationOnEveryActualTorus OriginalEachActualEndTorusHasSimultaneousUniformVelocitiesInTheLiftAndTheOrdinaryChart
set_option maxHeartbeats 196000000
open OriginalOneAlignedSubsequenceGivesAllActualAtomWindowsTheirOwnCauchyGaugeRatios
open private reindex_physical_rows all_small_lifts_in_one_window restrict_physical_samples offset_core_convergence from
  KnotHolonomy.ProofExecution20261113.OriginalEachRetainedCompactGaugeHasTheActualLoopEquationsAndTheSameAnchorActions
open OriginalOnePhysicalWindowCoverOfAnEndTorusSuppliesItsCorrectedGaugeEquationForAllActualRestrictions
set_option maxHeartbeats 223000000

namespace KnotHolonomy.ProofExecution20261113.OriginalEachCompactEndWindowYieldsTheOriginalTorusEquationAndOneCommonTestPointGauge

universe u

-- The cover is indexed by ambient windows, whereas the torus theorem
-- indexes its data in the universe of the generator. Lift the index alone.
private theorem cover_all_torus_parameters
    {M J : Type} {Y : Type u}
    (K : Set M) (p : Y → M)
    (O : J → Set M) (X : J → Set (Model 4))
    (q : J → Model 4 → M) (B₂ : Set (Model 4))
    (hanchor : ∀ a ∈ K, ∃ j, a ∈ O j ∧
      (∃ z ∈ X j, q j z = a) ∧
      ∀ z ∈ B₂, q j z = a → z ∈ X j)
    (hp : ∀ v, p v ∈ K) :
    ∀ v, ∃ w : ULift.{u} J, ∃ z ∈ X w.down, q w.down z = p v := by
  intro v
  obtain ⟨j, _, hz, _⟩ := hanchor (p v) (hp v)
  exact ⟨⟨j⟩, hz⟩

-- Fix the window before allowing a lift or a frame to vary. The same
-- evaluation Q n z witnesses the action and occurs in the relative product.
private theorem all_readings_at_one_point
    {M : Type} {T : Type*}
    (a : M) (X B₂ : Set (Model 4)) (q : Model 4 → M)
    (Q : ℕ → Model 4 → Matrix2) (u₀ : ℕ → Model 4 → SU2)
    (ϕ : ℕ → ℕ) (d : ℕ)
    (frame : Model 4 → T → Prop)
    (reads : ℕ → T → Matrix2 → Prop)
    (hall : ∀ z ∈ B₂, q z = a → z ∈ X)
    (hread : ∀ n z, z ∈ X → q z = a → ∀ B, frame z B → reads n B (Q n z))
    (hcauchy : ∀ z ∈ X, CauchySeq (fun n =>
      (u₀ (ϕ (d + n)) z : Matrix2) * star (Q n z))) :
    ∀ z ∈ B₂, q z = a → ∀ B, frame z B →
      ∃ A : ℕ → Matrix2, (∀ n, reads n B (A n)) ∧
        CauchySeq (fun n => (u₀ (ϕ (d + n)) z : Matrix2) * star (A n)) := by
  intro z hz heq B hB
  have hzX := hall z hz heq
  exact ⟨fun n => Q n z, fun n => hread n z hzX heq B hB, hcauchy z hzX⟩

-- Restrict on the original windows, retaining the simultaneous a.e.
-- identity for all four columns and all indices of the shifted sequence.
private theorem sampled_rows_on_the_cover
    {J : Type} (X : J → Set (Model 4))
    (F A : J → ℕ → Fin 4 → Model 4 → V)
    (ψ : ℕ → ℕ) (d : ℕ)
    (t : J → ℝ) (L : J → Model 4 ≃L[ℝ] Model 4)
    (α : J → Model 4 ≃ₜ Model 4) :
    let K := Metric.closedBall (0 : Model 4) (1 / 4 : ℝ)
    let e := S4StereographicMetric.basis
    let idx := fun n => ψ (d + n)
    (∀ w, X w ⊆ Metric.ball (0 : Model 4) (1 / 8 : ℝ)) →
    (∀ w n, (∀ k, ContinuousOn (F w n k) K) ∧
      (∀ᵐ z ∂(volume : Measure (Model 4)).restrict K,
        ∀ j, F w n j z = t w • ∑ k : Fin 4, (L w (e j)) k • A w n k (α w z))) →
    (∀ w : ULift.{u} J, ∀ n k, ContinuousOn (F w.down (idx n) k) (X w.down)) ∧
    (∀ w : ULift.{u} J, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict (X w.down),
      ∀ n j, F w.down (idx n) j z =
        t w.down • ∑ k : Fin 4, (L w.down (e j)) k • A w.down (idx n) k (α w.down z)) := by
  intro K e idx hX hF
  have hs := fun w : J =>
    restrict_physical_samples (X w) (F w) (A w) idx
      (t w) (L w) (α w) (hX w) (hF w)
  exact ⟨fun w => (hs w.down).1, fun w => (hs w.down).2⟩

theorem the_shifted_compact_window_carries_the_actual_torus_and_all_its_anchor_readings_at_the_given_point :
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
    ∀ (x : ℕ → S.Configuration) (p : ℕ → ActualCore S) (A₁ : ℕ → ASDConfiguration.SmoothSU2Connection E)
      (R : I → ℝ) (A₀ : I → ℕ → Fin 4 → Model 4 → V)
      (L : I → Model 4 ≃L[ℝ] Model 4) (t : I → ℝ) (α : I → Model 4 ≃ₜ Model 4)
      (O : I → Set M) (D₀ : Set I) (ψ ϕ : ℕ → ℕ)
      (F : ↥D₀ → ℕ → Fin 4 → Model 4 → V) (u₀ : ↥D₀ → ℕ → Model 4 → SU2),
      let q := fun i => proj i ∘ α i
      let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
      let lifts := fun i (K : Set M) => ((α i) ⁻¹' valid i) ∩ (q i) ⁻¹' K
      let e := S4StereographicMetric.basis
      let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
      (∀ n, (A₁ n).val.val = coreConnection S (p n)) →
      Tendsto (fun n => dist (actualCoreOf S (p n)) (x (ψ n))) atTop (𝓝 0) →
      (∀ i, SameOriginalChartRows S x i (R i) (A₀ i)) →
      (∀ i, 0 < t i ∧ (∀ z, α i z = L i ((L i).symm (ctr i) + t i • z)) ∧
        α i '' ClosedBall ⊆ Metric.ball (ctr i) (R i)) →
      (∀ i (K : Set M), IsCompact K → K ⊆ closure (O i) →
        lifts i K ⊆ B₂ ∧ q i '' lifts i K = K) →
      (∀ i, B₂ ⊆ (α i) ⁻¹' valid i) →
      (∀ (i : ↥D₀) n,
        let K₀ := Metric.closedBall (0 : Model 4) (1 / 4 : ℝ)
        (∀ j, ContinuousOn (F i n j) K₀) ∧
        (∀ᵐ z ∂(volume : Measure (Model 4)).restrict K₀,
          ∀ j, F i n j z = t i.val • ∑ k : Fin 4, (L i.val (e j)) k • A₀ i.val n k (α i.val z))) →
      ∀ (side : Bool) (r : Completion.PositiveTime) (ht : 1 < r.val)
        (g : IntrinsicGenerator (ASDGeometry.endKnot (K := Knot) side))
        (R₁ : ∀ n, EndRestrictionOutput S (coreConnection S (p n))),
        let Z := Complement (ASDGeometry.endKnot (K := Knot) side)
        let b := endSlice S.completion side r
        let I₀ := Icc (0 : ℝ) 1
        let Δ := {z : ℂ | ‖z‖ ≤ 1}
        let Y := ULift.{u} (Fin g.arity × ↥Δ × ↥I₀)
        let τ := fun y : Y => y.down.2.2.val
        let β := fun y : Y => g.tori.curve y.down.1 y.down.2.1.val
        let γ := fun y : Y => b ∘ β y
        let p₀ := fun y : Y => γ y (τ y)
        ∀ (y : Z) (K₀ : Set M),
          let X₀ := ASDWeightedGauge.OriginalTotal E
          (b y).val ∈ K₀ → (∀ v : Y, (p₀ v).val ∈ K₀) →
          SameActualCauchyWindows S D₀ α O ψ F ϕ u₀ K₀ →
          ∃ (d : ℕ) (U : Set P) (f : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
            IsOpen U ∧ b y ∈ U ∧
            (∀ n p v w, E.Hermitian p (f n p v) (f n p w) = E.Hermitian p v w) ∧
            (∀ n p v w, E.Determinant p (f n p v) (f n p w) = E.Determinant p v w) ∧
            (∀ n, ContinuousOn (fun z : X₀ => (⟨z.proj, f n z.proj z.snd⟩ : X₀))
              ((fun z : X₀ => z.proj) ⁻¹' U)) ∧
            (∃ j : ↥D₀, (b y).val ∈ O j.val ∧
              ∀ z ∈ B₂, q j.val z = (b y).val → ∀ B : E.Fiber (b y) ≃ₗᵢ[ℂ] SU2Model,
                Frame j.val (α j.val z) (b y) B →
                ∃ Q : ℕ → Matrix2, (∀ n w, op (Q n) (B w) = B (f n (b y) w)) ∧
                  CauchySeq (fun n => (u₀ j (ϕ (d + n)) z : Matrix2) * star (Q n))) ∧
            ∀ G₁ : ℕ → Z → SU2,
              (∀ n y z, op (G₁ n y : Matrix2) (ASDReference.endCoefficient E side (b y) z) =
                ASDReference.endCoefficient E side (b y) (f n (b y) z)) →
              ∃ H : ℕ → Y → Matrix2,
                (∀ n y, HasDerivWithinAt (fun s => (G₁ n (β y s) : Matrix2))
                  ((G₁ n (β y (τ y)) : Matrix2) *
                    ((R₁ (d + n)).connection side r ht).val (β y (τ y)) (realCurveTangent (𝓡 3) (β y) (τ y)) -
                      H n y * (G₁ n (β y (τ y)) : Matrix2)) I₀ (τ y)) ∧
                (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y, ‖H m y - H n y‖ < ε) := by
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
  intro I C χ T ctr proj obs valid M Frame hgeom
    x p A₁ R A₀ L t α O D₀ ψ ϕ F u₀ q B₂ lifts e op
    hcore hdist hrows hscale hlifts hvalid hF
    side r ht g R₁ Z b I₀ Δ Y τ β γ p₀ y K₀ X₀ hy htorus hwindows
  unfold SameActualCauchyWindows at hwindows
  obtain ⟨d, C₀, ι, hcover, hgeometry, hopen, hinside,
    f, Q, B, C₁, hgood, hcharts⟩ := hwindows
  let U := {a : P | ∃ w : ↥C₀, a.val ∈ w.val}
  let idx := fun n => ψ (d + n)
  let i := fun w : ↥C₀ => (ι w).val
  let X := fun w : ↥C₀ => lifts (i w) w.val
  have hHerm := fun n => (hgood n).1
  have hDet := fun n => (hgood n).2.1
  have hcont : ∀ n, ContinuousOn
      (fun z : X₀ => (⟨z.proj, f n z.proj z.snd⟩ : X₀))
      ((fun z : X₀ => z.proj) ⁻¹' U) :=
    fun n => (hgood n).2.2.1
  have hanchor :=
    all_small_lifts_in_one_window K₀ (fun w : ↥C₀ => w.val)
      (fun w => O (i w)) (fun w => (α (i w)) ⁻¹' valid (i w))
      (fun w => q (i w)) B₂ hcover
      (fun w => (hgeometry w).2.2.1)
      (fun w => hvalid (i w))
      (fun w K hK hsub => (hlifts (i w) K hK hsub).2)
  refine ⟨d, U, f, hopen, hinside (b y) hy, hHerm, hDet, hcont, ?_, ?_⟩
  · obtain ⟨w, ho, _, hall⟩ := hanchor (b y).val hy
    refine ⟨ι w, ho, ?_⟩
    refine all_readings_at_one_point (T := E.Fiber (b y) ≃ₗᵢ[ℂ] SU2Model)
      (b y).val (X w) B₂ (q (i w)) (Q w) (u₀ (ι w)) ϕ d
      (fun z A => Frame (i w) (α (i w) z) (b y) A)
      (fun n A m => ∀ v, op m (A v) = A (f n (b y) v))
      hall ?_ (hcharts w).2.2.2.2
    intro n z hz heq A hA
    exact (((hcharts w).2.1 n).2 z hz).2 (b y) heq A hA
  · let W := ULift.{u} ↥C₀
    let σ := fun w : W => i w.down
    let A := fun (w : W) n => F (ι w.down) (idx n)
    let A' := fun (j : I) n => A₀ j (idx n)
    have hX : ∀ w : ↥C₀, IsOpen (X w) ∧ X w ⊆ B₂ :=
      fun w => (hgeometry w).2.2.2
    have hs := sampled_rows_on_the_cover.{u} X
      (fun w => F (ι w)) (fun w => A₀ (i w)) ψ d
      (fun w => t (i w)) (fun w => L (i w)) (fun w => α (i w))
      (fun w => (hX w).2) (fun w => hF (ι w))
    have hp := cover_all_torus_parameters.{u} K₀ (fun v : Y => (p₀ v).val)
      (fun w => O (i w)) X (fun w => q (i w)) B₂ hanchor htorus
    -- The restriction is supplied by the same original smooth core,
    -- including at both endpoints of every parametrized curve.
    refine each_actual_covered_torus_has_the_uniformly_cauchy_coefficients_of_its_original_end_equation
      S hgeom (fun n => x (idx n)) (fun n => p (d + n)) (fun n => A₁ (d + n))
      R A' L t α O (fun n => hcore (d + n))
      (offset_core_convergence S p x ψ d hdist)
      (fun j => reindex_physical_rows S x j (R j) (A₀ j) idx (hrows j))
      hscale hlifts side r ht g (fun n => R₁ (d + n))
      W σ (fun w => X w.down) (fun w => Q w.down) A
      (fun w => B w.down) (fun w => C₁ w.down) f hp
      (fun w => hX w.down) hHerm hDet ?_ hs.1 hs.2 ?_ ?_
    · intro w n
      have hQ := (hcharts w.down).2.1 n
      exact ⟨hQ.1, fun z hz => (hQ.2 z hz).2⟩
    · intro w n k
      exact ((hcharts w.down).2.2.1 n k).2
    · intro w k
      exact ((hcharts w.down).2.2.2.1 k).2

end KnotHolonomy.ProofExecution20261113.OriginalEachCompactEndWindowYieldsTheOriginalTorusEquationAndOneCommonTestPointGauge
