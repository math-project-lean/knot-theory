import KnotHolonomy.ProofExecution20261113.OriginalTheSameEndGermAndTheSameAffineGermGiveBothCommutators
import KnotHolonomy.ProofExecution20261113.OriginalOneConstantReadSuppliesTheActualDifferentiatedQuaternionFrame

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
open OriginalTheSameEndGermAndTheSameAffineGermGiveBothCommutators
open OriginalOneConstantReadSuppliesTheActualDifferentiatedQuaternionFrame

private abbrev actualMatrixOperatorGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] actualMatrixOperatorGroup

namespace KnotHolonomy.ProofExecution20261113.OriginalOneEndAndAffineFrameGivesTheActualTwoConnectionLaws

universe u

theorem one_end_and_affine_frame_gives_the_actual_two_connection_laws :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega), 0 < (ν : ℝ) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    ActualUncutEndRead S e c →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c x).val = endTimeProduct K e x) →
    ∀ _hGeom : S.GeometryConditions,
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
    let A₀ := S.reference.val.val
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
    ∀ (i : I) (R : ℝ),
      let Ω := Metric.ball (ctr i) R
      Metric.closedBall (ctr i) R ⊆ valid i →
      ∀ r : Fin 4 → X → V,
        Sum.elim (fun a : P => ∀ z ∈ Ω, ∀ j (o l : Fin ASDDomains.coefficientDimension),
          coeff.repr (bracket (r j z) (coeff l)) o =
            CovariantWeakSobolev.connectionCoefficient V D₀.val coeff a j o l z)
          (fun s => ASDGeometry.normalProjection (ctr i) = 0 ∧
            ∃ Y : X → X →L[ℝ] V →L[ℝ] V,
              ASDAdjoint.CoverConnectionCondition Bundle₀ (C s) J A₀ D₀ Y ∧
              ∀ j z, z ∈ Ω → bracket (r j z) = Y z (basis j)) i →
        ∀ q₀ : X → P,
          Sum.elim (fun a : P => q₀ = (χ a).symm)
            (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
              q₀ z.val = ASDAdjoint.coverPoint ν (C s).chart z) i →
          let D := Sum.elim (fun a : P => (χ a).target)
            (fun s => ASDAdjoint.OffAxisSource (G := G) ν (C s).chart) i
          let d := fun y => (mfderiv 𝓘(ℝ, X) (𝓡 4) q₀ y).comp
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
          let triv := fun a : P => trivializationAt V (ASDAdjoint.Fiber Bundle₀) a
          let obs := fun i : I => Sum.elim
            (fun (a : P) (v : ASDAdjoint.Section Bundle₀) (z : Model 4) =>
              (triv a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
            (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section Bundle₀) (z : Model 4) =>
              if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
                (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
          ∀ (Pscale : X ≃L[ℝ] X) (O : Set X),
            let α := actualAffineCoordinateEquiv (ctr i) Pscale
            α '' O ⊆ Ω → α '' O ⊆ D → IsOpen O →
            let Rc := fun (j : Fin 4) (z : X) =>
              ∑ k : Fin 4, (Pscale (basis j)).ofLp k • r k (α z)
            let Q₀ := q₀ ∘ α
            let a := fun z (γ : Γ) => R' (Q₀ z) (γ (Q₀ z))
            let b := fun z (γ : Γ) => obs i γ (α z)
            let W := fun z => S.bundle.Fiber (Q₀ z)
            let Z := fun z (γ : Γ) =>
              ASDAdjoint.AdjointFiber.toEnd (W z) (γ (Q₀ z))
            ∀ M : X → Matrix (Fin 4) (Fin 4) ℝ,
              MapsTo Q₀ O U →
              (∀ z ∈ O, ∀ j, d (α z) (Pscale (basis j)) = ∑ k, M z k j • Fₖ (Q₀ z) k) →
              (∀ z ∈ O, ∃ B : W z ≃ₗᵢ[ℂ] SU2Model,
                ∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b z γ) (B x) = B (Z z γ x)) →
    ∀ s : ℝ,
    ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2) (ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
      let B := fun z j => ψ₀ (matrixRead (Rc j z))
      let E := fun z k => ψ₀ (SU2HilbertTrace.toMatrix
        (b₀ k ((θ (Q₀ z)).1 + s, (θ (Q₀ z)).2)))
      let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
      ∃ (σ : X → V ≃ₗᵢ[ℝ] V) (T : X → Matrix2 →L[ℝ] Matrix2)
        (frame : X → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ),
        ContDiffOn ℝ ∞ (fun z => (σ z).toContinuousLinearEquiv.toContinuousLinearMap) O ∧
        (∀ z ∈ O, Function.Surjective (a z)) ∧
        (∀ z ∈ O, ∀ γ, b z γ = σ z (a z γ)) ∧
        ContDiffOn ℝ ∞ T O ∧
        (∀ z a, T z (matrixRead a) = matrixRead (σ z a)) ∧
        ContDiffOn ℝ ∞ (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) O ∧
        (∀ q, ContDiffOn ℝ ∞ (fun z => frame z q) O) ∧
        (∀ z ∈ O,
          ∀ {Y : Type u} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
            (A B : Y ≃ₗᵢ[ℂ] SU2Model) {Λ : Type u} (a b : Λ → V) (Z : Λ → (Y →L[ℂ] Y)),
            Function.Surjective a → (∀ γ, b γ = σ z (a γ)) →
            (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a γ) (A x) = A (Z γ x)) →
            (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b γ) (B x) = B (Z γ x)) →
            ∀ M x, op (T z M) (B x) = B (A.symm (op M (A x)))) ∧
        (∀ z ∈ O, ∃ A B' : W z ≃ₗᵢ[ℂ] SU2Model,
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a z γ) (A x) = A (Z z γ x)) ∧
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b z γ) (B' x) = B' (Z z γ x)) ∧
          ∀ L x, op (T z L) (B' x) = B' (A.symm (op L (A x)))) ∧
        ∀ z ∈ O, T z 1 = 1 ∧
          (∀ M N, T z (M * N) = T z M * T z N) ∧
          (∀ q, ρ₀ (frame z q) = T z (ρ₀ q)) ∧
          (∀ q w, frame z (q * w) = frame z q * frame z w) ∧
          ∀ X : Fin 4 → V,
            let C₀ := fun i => B z i - (∑ k, M z k i • frame z (E z k))
            (∀ i x, fderiv ℝ (fun w => frame w x) z (basis i) =
              frame z x * C₀ i - C₀ i * frame z x) ∧
            (∀ i, C₀ i + (∑ k, M z k i • frame z (E z k)) = B z i) ∧
            (∀ i, C₀ i + (∑ k, M z k i • frame z (E z k + ψ₀ (matrixRead (X k)))) =
              B z i + ψ₀ (matrixRead (∑ k, M z k i • σ z (X k)))) := by
  intro K disk ν omega S hν e c hc θ hθ hGeom G
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro Y F Iend proj Fcols U χend dχend Fₖ J
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro R' C₀ v₀ b₀ X Γ P
  letI : MeasurableSpace P := borel _
  intro Bundle₀ coeff A₀ D₀ V I C χ ctr valid basis i R Ω hvalid r hconn q₀ hq D d triv obs
    Pscale O α hΩ hD hO Rc Q₀ a b W Z M hmap hcols hframe s ρ₀ ψ₀ hρ hψ B E op
  obtain ⟨hframes, hgerms⟩ :=
    the_same_end_germ_and_the_same_affine_germ_give_both_commutators
      S hν e c hc θ hθ hGeom i R hvalid r hconn q₀ hq Pscale O hΩ hD
      M hmap hcols hframe s ρ₀ ψ₀ hρ hψ
  obtain ⟨σ, T, frame, hσ, honto, hread, hT, hmatrix, hsmooth, heval, hact, hlaws⟩ :=
    one_constant_read_supplies_the_actual_differentiated_quaternion_frame.{u}
      O hO ρ₀ ψ₀ hρ hψ W Γ a b Z hframes M B E hgerms
  refine ⟨σ, T, frame, hσ, honto, hread, hT, hmatrix, hsmooth, heval, hact, ?_, hlaws⟩
  intro z hz
  obtain ⟨A, B', hA, hB⟩ := hframes z hz
  exact ⟨A, B', hA, hB,
    hact z hz A B' (a z) (b z) (Z z) (honto z hz) (hread z hz) hA hB⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega), 0 < (ν : ℝ) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    ActualUncutEndRead S e c →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c x).val = endTimeProduct K e x) →
    ∀ _hGeom : S.GeometryConditions,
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
    let A₀ := S.reference.val.val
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
    ∀ (i : I) (R : ℝ),
      let Ω := Metric.ball (ctr i) R
      Metric.closedBall (ctr i) R ⊆ valid i →
      ∀ r : Fin 4 → X → V,
        Sum.elim (fun a : P => ∀ z ∈ Ω, ∀ j (o l : Fin ASDDomains.coefficientDimension),
          coeff.repr (bracket (r j z) (coeff l)) o =
            CovariantWeakSobolev.connectionCoefficient V D₀.val coeff a j o l z)
          (fun s => ASDGeometry.normalProjection (ctr i) = 0 ∧
            ∃ Y : X → X →L[ℝ] V →L[ℝ] V,
              ASDAdjoint.CoverConnectionCondition Bundle₀ (C s) J A₀ D₀ Y ∧
              ∀ j z, z ∈ Ω → bracket (r j z) = Y z (basis j)) i →
        ∀ q₀ : X → P,
          Sum.elim (fun a : P => q₀ = (χ a).symm)
            (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
              q₀ z.val = ASDAdjoint.coverPoint ν (C s).chart z) i →
          let D := Sum.elim (fun a : P => (χ a).target)
            (fun s => ASDAdjoint.OffAxisSource (G := G) ν (C s).chart) i
          let d := fun y => (mfderiv 𝓘(ℝ, X) (𝓡 4) q₀ y).comp
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
          let triv := fun a : P => trivializationAt V (ASDAdjoint.Fiber Bundle₀) a
          let obs := fun i : I => Sum.elim
            (fun (a : P) (v : ASDAdjoint.Section Bundle₀) (z : Model 4) =>
              (triv a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
            (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section Bundle₀) (z : Model 4) =>
              if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
                (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
          ∀ (Pscale : X ≃L[ℝ] X) (O : Set X),
            let α := actualAffineCoordinateEquiv (ctr i) Pscale
            α '' O ⊆ Ω → α '' O ⊆ D → IsOpen O →
            let Rc := fun (j : Fin 4) (z : X) =>
              ∑ k : Fin 4, (Pscale (basis j)).ofLp k • r k (α z)
            let Q₀ := q₀ ∘ α
            let a := fun z (γ : Γ) => R' (Q₀ z) (γ (Q₀ z))
            let b := fun z (γ : Γ) => obs i γ (α z)
            let W := fun z => S.bundle.Fiber (Q₀ z)
            let Z := fun z (γ : Γ) =>
              ASDAdjoint.AdjointFiber.toEnd (W z) (γ (Q₀ z))
            ∀ M : X → Matrix (Fin 4) (Fin 4) ℝ,
              MapsTo Q₀ O U →
              (∀ z ∈ O, ∀ j, d (α z) (Pscale (basis j)) = ∑ k, M z k j • Fₖ (Q₀ z) k) →
              (∀ z ∈ O, ∃ B : W z ≃ₗᵢ[ℂ] SU2Model,
                ∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b z γ) (B x) = B (Z z γ x)) →
    ∀ s : ℝ,
    ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2) (ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
      let B := fun z j => ψ₀ (matrixRead (Rc j z))
      let E := fun z k => ψ₀ (SU2HilbertTrace.toMatrix
        (b₀ k ((θ (Q₀ z)).1 + s, (θ (Q₀ z)).2)))
      let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
      ∃ (σ : X → V ≃ₗᵢ[ℝ] V) (T : X → Matrix2 →L[ℝ] Matrix2)
        (frame : X → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ),
        ContDiffOn ℝ ∞ (fun z => (σ z).toContinuousLinearEquiv.toContinuousLinearMap) O ∧
        (∀ z ∈ O, Function.Surjective (a z)) ∧
        (∀ z ∈ O, ∀ γ, b z γ = σ z (a z γ)) ∧
        ContDiffOn ℝ ∞ T O ∧
        (∀ z a, T z (matrixRead a) = matrixRead (σ z a)) ∧
        ContDiffOn ℝ ∞ (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) O ∧
        (∀ q, ContDiffOn ℝ ∞ (fun z => frame z q) O) ∧
        (∀ z ∈ O,
          ∀ {Y : Type u} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
            (A B : Y ≃ₗᵢ[ℂ] SU2Model) {Λ : Type u} (a b : Λ → V) (Z : Λ → (Y →L[ℂ] Y)),
            Function.Surjective a → (∀ γ, b γ = σ z (a γ)) →
            (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a γ) (A x) = A (Z γ x)) →
            (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b γ) (B x) = B (Z γ x)) →
            ∀ M x, op (T z M) (B x) = B (A.symm (op M (A x)))) ∧
        (∀ z ∈ O, ∃ A B' : W z ≃ₗᵢ[ℂ] SU2Model,
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a z γ) (A x) = A (Z z γ x)) ∧
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b z γ) (B' x) = B' (Z z γ x)) ∧
          ∀ L x, op (T z L) (B' x) = B' (A.symm (op L (A x)))) ∧
        ∀ z ∈ O, T z 1 = 1 ∧
          (∀ M N, T z (M * N) = T z M * T z N) ∧
          (∀ q, ρ₀ (frame z q) = T z (ρ₀ q)) ∧
          (∀ q w, frame z (q * w) = frame z q * frame z w) ∧
          ∀ X : Fin 4 → V,
            let C₀ := fun i => B z i - (∑ k, M z k i • frame z (E z k))
            (∀ i x, fderiv ℝ (fun w => frame w x) z (basis i) =
              frame z x * C₀ i - C₀ i * frame z x) ∧
            (∀ i, C₀ i + (∑ k, M z k i • frame z (E z k)) = B z i) ∧
            (∀ i, C₀ i + (∑ k, M z k i • frame z (E z k + ψ₀ (matrixRead (X k)))) =
              B z i + ψ₀ (matrixRead (∑ k, M z k i • σ z (X k)))) := one_end_and_affine_frame_gives_the_actual_two_connection_laws.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneEndAndAffineFrameGivesTheActualTwoConnectionLaws
