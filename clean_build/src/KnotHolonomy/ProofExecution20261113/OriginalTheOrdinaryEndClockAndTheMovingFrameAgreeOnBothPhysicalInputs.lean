import KnotHolonomy.ProofExecution20261113.OriginalOneOrdinaryFrameTakesThePhysicalSectionsToTheThreeActualSums
import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryAffineColumnsUseTheSameShiftedFrameWithoutBounds

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 24000
set_option maxHeartbeats 600000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

open Set Filter MeasureTheory Function Bundle Manifold
open scoped _root_.Topology EuclideanSpace Manifold BigOperators ContDiff InnerProductSpace Classical Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections GaugeGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndMapDerivative
open Pro002Resume.OriginalEndJointNativeDirections
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure

private abbrev actualMatrixOperatorGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] actualMatrixOperatorGroup

open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalOneOrdinaryFrameTakesThePhysicalSectionsToTheThreeActualSums
open OriginalOrdinaryAffineColumnsUseTheSameShiftedFrameWithoutBounds

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOrdinaryEndClockAndTheMovingFrameAgreeOnBothPhysicalInputs

universe u

theorem the_ordinary_end_clock_and_the_moving_frame_agree_on_both_physical_inputs :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega), 0 < (ν : ℝ) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    ActualUncutEndRead S e c →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c x).val = endTimeProduct K e x) →
    S.GeometryConditions →
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Y := EndBase K e
    let F := ℝ × Model 3
    let Iend := 𝓘(ℝ, F)
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let Fcols : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    let U := nativeEndRegion G e
    let χend := fun q : NativeP S => ((θ q).1, σ (θ q).2)
    let dχend : NativeP S → Model 4 →L[ℝ] F :=
      fun q => mfderiv (𝓡 4) Iend χend q
    let Fₖ := fun q i => (dχend q).inverse (Fcols i (θ q).2)
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let R' := originalActualAdjointEndCoefficientLinear S.bundle e
    let C₀ := S.boundary e
    let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
    let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) C₀.val C₀.property.1 p.2 (v₀ p.2 j)))
    let X := Model 4
    let Γ := ASDAdjoint.Section S.bundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let Bundle₀ := S.bundle
    let coeff := ASDDomains.coefficientBasis
    let D₀ := S.nativeAdjoint
    let V := ASDAdjoint.AdjointModel
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let valid := fun i : I => Sum.elim (fun a => AdjointTensorChartReadout.chartDomain Bundle₀ J a)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let basis := S4StereographicMetric.basis
    ∀ (p : P) (R : ℝ),
      let i : I := .inl p
      let q₀ := (χ p).symm
      let Ω := Metric.ball (ctr i) R
      Metric.closedBall (ctr i) R ⊆ valid i →
      ∀ r : Fin 4 → X → V,
        (∀ z ∈ Ω, ∀ j (o l : Fin ASDDomains.coefficientDimension),
          coeff.repr (bracket (r j z) (coeff l)) o =
            CovariantWeakSobolev.connectionCoefficient V D₀.val coeff p j o l z) →
          let triv := fun a : P => trivializationAt V (ASDAdjoint.Fiber Bundle₀) a
          ∀ t : ℝ, 0 < t → ∀ (L : X ≃L[ℝ] X) (O : Set X),
            let α := fun z => ctr i + t • L z
            let Q₀ := q₀ ∘ α
            α '' O ⊆ Ω → IsOpen O → MapsTo Q₀ O U →
            let obsA := fun z (γ : Γ) => R' (Q₀ z) (γ (Q₀ z))
            let b := fun z (γ : Γ) =>
              (triv p).continuousLinearMapAt ℝ (Q₀ z) (γ (Q₀ z))
            let W := fun z => S.bundle.Fiber (Q₀ z)
            let Z := fun z (γ : Γ) =>
              ASDAdjoint.AdjointFiber.toEnd (W z) (γ (Q₀ z))
    ∀ (a : ℝ) (ha : 0 ≤ a) (f : NativeP S → NativeP S),
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f U →
      (∀ (x : Y × ↥Completion.PositiveTime) (hx : 1 < x.2.val),
        f (actualEndMap G e x) = actualEndMap G e (x.1, ⟨x.2.val + a, by
          change 0 < x.2.val + a
          exact add_pos_of_pos_of_nonneg (lt_trans zero_lt_one hx) ha⟩)) →
      let χa := fun q : NativeP S => ((θ q).1 + a, σ (θ q).2)
    ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2) (ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
      let E := fun z k => ψ₀ (SU2HilbertTrace.toMatrix
        (b₀ k ((θ (Q₀ z)).1 + a, (θ (Q₀ z)).2)))
      let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
      ∀ (Y₀ : X → Matrix2) (g₂ : F → Quaternion ℝ) (γ₀ : ∀ z, W z →L[ℂ] W z),
        let g₁ := g₂ ∘ (χa ∘ Q₀)
        (∀ z ∈ O, ∀ A : W z ≃ₗᵢ[ℂ] SU2Model,
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (obsA z γ) (A x) = A (Z z γ x)) →
          ∀ x, op (ρ₀ (g₁ z)) (A x) = A (γ₀ z x)) →
        (∀ z ∈ O, ∀ A : W z ≃ₗᵢ[ℂ] SU2Model,
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b z γ) (A x) = A (Z z γ x)) →
          ∀ x, op (Y₀ z) (A x) = A (γ₀ z x)) →
        let readQ := fun v : V => ψ₀ (matrixRead v)
        let col := fun (A : ASDAdjoint.CovariantTensor S.bundle 1) (q : P) (k : Fin 4) =>
          readQ (R' q (A q ![Fₖ q k]))
        ∃ (frame : X → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ),
          ContDiffOn ℝ ∞ (χa ∘ Q₀) O ∧
          ContDiffOn ℝ ∞ (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) O ∧
          ∀ z ∈ O, (fderiv ℝ (χa ∘ Q₀) z).IsInvertible ∧
            (∀ᶠ w in 𝓝 z, Y₀ w = ρ₀ (frame w (g₁ w))) ∧
            ∃ (M : Matrix (Fin 4) (Fin 4) ℝ) (C₁ : Fin 4 → Quaternion ℝ),
              (∀ x y, frame z (x * y) = frame z x * frame z y) ∧
              (∀ x j, fderiv ℝ (fun w => frame w x) z (basis j) =
                frame z x * C₁ j - C₁ j * frame z x) ∧
              (∀ i, fderiv ℝ (χa ∘ Q₀) z (basis i) =
                ∑ k, M k i • Fcols k (θ (Q₀ z)).2) ∧
              (∀ A B : ASDAdjoint.CovariantTensor S.bundle 1, ∀ j : Fin 4,
                let v := t • L (basis j)
                let r₀ := ∑ l : Fin 4, v.ofLp l • r l (α z)
                let X₀ := (continuousMultilinearCurryFin1 ℝ X V).symm
                  (anchoredHomRead V p A (α z)) (fun _ => v)
                let Z₀ := (continuousMultilinearCurryFin1 ℝ X V).symm
                  (anchoredHomRead V p B (α z)) (fun _ => v)
                ρ₀ (C₁ j + ∑ k, M k j • frame z (E z k)) = matrixRead r₀ ∧
                ρ₀ (C₁ j + ∑ k, M k j • frame z (E z k + col A (Q₀ z) k)) =
                  matrixRead (X₀ + r₀) ∧
                ρ₀ (∑ k, M k j • frame z (col B (Q₀ z) k)) = matrixRead Z₀) ∧
              ∃ (t' : ℝ) (g' h : Matrix (Fin 4) (Fin 4) ℝ),
                0 < t' ∧ Mᵀ * M = (t' ^ 2) • g' ∧ h * g' = 1 := by
  intro K disk ν omega S hν e c hc θ hθ hGeom G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro Y F Iend proj Fcols U χend dχend Fₖ J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro R' C₀ v₀ b₀ X Γ P
  let _ : MeasurableSpace P := borel _
  intro Bundle₀ coeff D₀ V I C χ ctr valid basis p R i q₀ Ω hvalid r hconn triv
    t ht L O α Q₀ hΩ hO hmap obsA b W Z a ha f hf hshift χa ρ₀ ψ₀ hρ hψ E op
    Y₀ g₂ γ₀ g₁ hg hY readQ col
  have hdomain (z : X) (hz : z ∈ O) :
      α z ∈ AdjointTensorChartReadout.chartDomain Bundle₀ J p :=
    hvalid (Metric.ball_subset_closedBall (hΩ ⟨z, hz, rfl⟩))
  have htarget : α '' O ⊆ (χ p).target := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hdomain z hz).1
  obtain ⟨hclock, M, hM⟩ :=
    ordinary_affine_columns_use_the_same_shifted_frame_without_bounds
      S hν e c hc θ hθ hGeom a ha f hf hshift p t L ht O hO htarget hmap
  obtain ⟨frame, hsmooth, hpoint⟩ :=
    one_ordinary_frame_takes_the_physical_sections_to_the_three_actual_sums
      S hν e c hc θ hθ hGeom p R hvalid r hconn t ht L O hΩ hO hmap M
      (fun z hz => (hM z hz).2.2.2.2.1) a ρ₀ ψ₀ hρ hψ Y₀ g₁ γ₀ hg hY
  refine ⟨frame, hclock, hsmooth, ?_⟩
  intro z hz
  obtain ⟨hinv, _, _, hcols, _, _, hgram⟩ := hM z hz
  obtain ⟨hevent, hmul, C₁, hdiff, hrows⟩ := hpoint z hz
  exact ⟨hinv, hevent, M z, C₁, hmul, hdiff, hcols, hrows, hgram⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega), 0 < (ν : ℝ) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    ActualUncutEndRead S e c →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c x).val = endTimeProduct K e x) →
    S.GeometryConditions →
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Y := EndBase K e
    let F := ℝ × Model 3
    let Iend := 𝓘(ℝ, F)
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let Fcols : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    let U := nativeEndRegion G e
    let χend := fun q : NativeP S => ((θ q).1, σ (θ q).2)
    let dχend : NativeP S → Model 4 →L[ℝ] F :=
      fun q => mfderiv (𝓡 4) Iend χend q
    let Fₖ := fun q i => (dχend q).inverse (Fcols i (θ q).2)
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let R' := originalActualAdjointEndCoefficientLinear S.bundle e
    let C₀ := S.boundary e
    let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
    let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) C₀.val C₀.property.1 p.2 (v₀ p.2 j)))
    let X := Model 4
    let Γ := ASDAdjoint.Section S.bundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let Bundle₀ := S.bundle
    let coeff := ASDDomains.coefficientBasis
    let D₀ := S.nativeAdjoint
    let V := ASDAdjoint.AdjointModel
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let valid := fun i : I => Sum.elim (fun a => AdjointTensorChartReadout.chartDomain Bundle₀ J a)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let basis := S4StereographicMetric.basis
    ∀ (p : P) (R : ℝ),
      let i : I := .inl p
      let q₀ := (χ p).symm
      let Ω := Metric.ball (ctr i) R
      Metric.closedBall (ctr i) R ⊆ valid i →
      ∀ r : Fin 4 → X → V,
        (∀ z ∈ Ω, ∀ j (o l : Fin ASDDomains.coefficientDimension),
          coeff.repr (bracket (r j z) (coeff l)) o =
            CovariantWeakSobolev.connectionCoefficient V D₀.val coeff p j o l z) →
          let triv := fun a : P => trivializationAt V (ASDAdjoint.Fiber Bundle₀) a
          ∀ t : ℝ, 0 < t → ∀ (L : X ≃L[ℝ] X) (O : Set X),
            let α := fun z => ctr i + t • L z
            let Q₀ := q₀ ∘ α
            α '' O ⊆ Ω → IsOpen O → MapsTo Q₀ O U →
            let obsA := fun z (γ : Γ) => R' (Q₀ z) (γ (Q₀ z))
            let b := fun z (γ : Γ) =>
              (triv p).continuousLinearMapAt ℝ (Q₀ z) (γ (Q₀ z))
            let W := fun z => S.bundle.Fiber (Q₀ z)
            let Z := fun z (γ : Γ) =>
              ASDAdjoint.AdjointFiber.toEnd (W z) (γ (Q₀ z))
    ∀ (a : ℝ) (ha : 0 ≤ a) (f : NativeP S → NativeP S),
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f U →
      (∀ (x : Y × ↥Completion.PositiveTime) (hx : 1 < x.2.val),
        f (actualEndMap G e x) = actualEndMap G e (x.1, ⟨x.2.val + a, by
          change 0 < x.2.val + a
          exact add_pos_of_pos_of_nonneg (lt_trans zero_lt_one hx) ha⟩)) →
      let χa := fun q : NativeP S => ((θ q).1 + a, σ (θ q).2)
    ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2) (ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
      let E := fun z k => ψ₀ (SU2HilbertTrace.toMatrix
        (b₀ k ((θ (Q₀ z)).1 + a, (θ (Q₀ z)).2)))
      let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
      ∀ (Y₀ : X → Matrix2) (g₂ : F → Quaternion ℝ) (γ₀ : ∀ z, W z →L[ℂ] W z),
        let g₁ := g₂ ∘ (χa ∘ Q₀)
        (∀ z ∈ O, ∀ A : W z ≃ₗᵢ[ℂ] SU2Model,
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (obsA z γ) (A x) = A (Z z γ x)) →
          ∀ x, op (ρ₀ (g₁ z)) (A x) = A (γ₀ z x)) →
        (∀ z ∈ O, ∀ A : W z ≃ₗᵢ[ℂ] SU2Model,
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b z γ) (A x) = A (Z z γ x)) →
          ∀ x, op (Y₀ z) (A x) = A (γ₀ z x)) →
        let readQ := fun v : V => ψ₀ (matrixRead v)
        let col := fun (A : ASDAdjoint.CovariantTensor S.bundle 1) (q : P) (k : Fin 4) =>
          readQ (R' q (A q ![Fₖ q k]))
        ∃ (frame : X → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ),
          ContDiffOn ℝ ∞ (χa ∘ Q₀) O ∧
          ContDiffOn ℝ ∞ (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) O ∧
          ∀ z ∈ O, (fderiv ℝ (χa ∘ Q₀) z).IsInvertible ∧
            (∀ᶠ w in 𝓝 z, Y₀ w = ρ₀ (frame w (g₁ w))) ∧
            ∃ (M : Matrix (Fin 4) (Fin 4) ℝ) (C₁ : Fin 4 → Quaternion ℝ),
              (∀ x y, frame z (x * y) = frame z x * frame z y) ∧
              (∀ x j, fderiv ℝ (fun w => frame w x) z (basis j) =
                frame z x * C₁ j - C₁ j * frame z x) ∧
              (∀ i, fderiv ℝ (χa ∘ Q₀) z (basis i) =
                ∑ k, M k i • Fcols k (θ (Q₀ z)).2) ∧
              (∀ A B : ASDAdjoint.CovariantTensor S.bundle 1, ∀ j : Fin 4,
                let v := t • L (basis j)
                let r₀ := ∑ l : Fin 4, v.ofLp l • r l (α z)
                let X₀ := (continuousMultilinearCurryFin1 ℝ X V).symm
                  (anchoredHomRead V p A (α z)) (fun _ => v)
                let Z₀ := (continuousMultilinearCurryFin1 ℝ X V).symm
                  (anchoredHomRead V p B (α z)) (fun _ => v)
                ρ₀ (C₁ j + ∑ k, M k j • frame z (E z k)) = matrixRead r₀ ∧
                ρ₀ (C₁ j + ∑ k, M k j • frame z (E z k + col A (Q₀ z) k)) =
                  matrixRead (X₀ + r₀) ∧
                ρ₀ (∑ k, M k j • frame z (col B (Q₀ z) k)) = matrixRead Z₀) ∧
              ∃ (t' : ℝ) (g' h : Matrix (Fin 4) (Fin 4) ℝ),
                0 < t' ∧ Mᵀ * M = (t' ^ 2) • g' ∧ h * g' = 1 := the_ordinary_end_clock_and_the_moving_frame_agree_on_both_physical_inputs.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheOrdinaryEndClockAndTheMovingFrameAgreeOnBothPhysicalInputs
