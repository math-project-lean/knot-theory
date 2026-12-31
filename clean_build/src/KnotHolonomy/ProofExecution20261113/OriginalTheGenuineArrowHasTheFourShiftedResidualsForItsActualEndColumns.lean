import KnotHolonomy.ProofExecution20261113.OriginalTheUnshiftedPhysicalArrowNeedsOnlyTheSingleEndGaugeReading
import KnotHolonomy.ProofExecution20261113.OriginalEachOrdinaryMatrixEquationGivesTheTranslatedFourResiduals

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
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization (StrongWithRowsAt)
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalTheUnshiftedPhysicalArrowNeedsOnlyTheSingleEndGaugeReading
open OriginalEachOrdinaryMatrixEquationGivesTheTranslatedFourResiduals
local notation "E₄" => Model 4
local notation "F₃" => (ℝ × Model 3)
local notation "Q" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalTheGenuineArrowHasTheFourShiftedResidualsForItsActualEndColumns

universe u

theorem the_genuine_arrow_has_the_four_shifted_residuals_for_its_actual_end_columns :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    let X := Model 4
    let V := ASDAdjoint.AdjointModel
    let H := S.endGeometry
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Tr := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : X) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : X) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let Frame := fun (i : I) (y : X) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    letI : MeasurableSpace P := borel _
    let g := S.metricData.metric
    let μ := S.measure
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let M := Completion.Ambient disk
    let proj := fun i : I => Sum.elim (fun a : P => fun y : X => ((χ a).symm y).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let Phys := fun (a : S.Configuration) (A : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val S.nativeAdjoint
        1 (S.order - 1) (fun _ => 1) a A
    S.GeometryConditions → Measured S → 0 < ν → S.order = 4 →
    ∀ (side : Bool) (c : NativeEndCylinder Knot side ≃ₜ ↥(nativeEndRegion S.completion side)),
    ActualUncutEndRead S side c →
    ∀ θ₀ : NativeP S → ℝ × EndBase Knot side,
    (∀ x, θ₀ (c x).val = endTimeProduct Knot side x) →
    let Y := EndBase Knot side
    let F := ℝ × Model 3
    let Iend := 𝓘(ℝ, F)
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := Knot) side (1 : Circle)) y.val
    let Fcols : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := Knot) side) (ν : ℝ) 1 y k)))
    let χend := fun q : NativeP S => ((θ₀ q).1, σ (θ₀ q).2)
    let dχend : NativeP S → Model 4 →L[ℝ] F :=
      fun q => mfderiv (𝓡 4) Iend χend q
    let Fₖ := fun q i => (dχend q).inverse (Fcols i (θ₀ q).2)
    let R' := originalActualAdjointEndCoefficientLinear S.bundle side
    let C₀ := S.boundary side
    let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := Knot) side) (ν : ℝ) 1 y
    let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) C₀.val C₀.property.1 p.2 (v₀ p.2 j)))
    ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2) (ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    ∀ U : Set P, IsOpen U → U ⊆ nativeEndRegion G side →
    (∀ y, ψ₀ (ρ₀ y) = y) →
    (∀ y z, ρ₀ (y * z) = ρ₀ y * ρ₀ z) →
    ∀ (V₀ : Set E₄) (Q₀ : E₄ → P),
      Measure.QuasiMeasurePreserving Q₀ (volume.restrict V₀) μ →
    ∀ (x : ℕ → S.Configuration) (g₁ : ℕ → F₃ → Q)
      (A B : ℕ → ASDAdjoint.CovariantTensor E 1),
    (∀ n : ℕ, ∃ u : S.Gauge,
      let γ := u.val.1
      (∀ p₀ : M, ∃ (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V)
          (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X) (Z : Set M) (O : Set X) (Y : X → Matrix2),
        let b₀ := ctr i
        let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
        p₀ ∈ interior Z ∧ IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ O ∧
        SameOriginalChartRows S x i R A ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball b₀ R ∧
        (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y)) ∧
        (∀ z ∈ O, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
          ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
            ∀ s, op (Y z) (F s) = F (γ.map p s)) ∧
      (∃ a b' : S.Configuration, weakArrow S u a b' ∧ Phys a (A n) ∧ Phys b' (B n)) ∧
        (∀ q ∈ U, ∀ F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model,
          (∀ (δ : ASDAdjoint.Section E) v,
            ASDAdjoint.AdjointFiber.toEnd SU2Model (R' q (δ q)) (F v) =
              F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (δ q) v)) →
          ∀ v, op (ρ₀ (g₁ n (χend q))) (F v) = F (γ.map q v)) ∧
        (∀ p ∈ U,
          let i : I := .inl p
          ∃ (R : ℝ) (A₀ : ℕ → Fin 4 → X → V)
            (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X) (O : Set X) (Y : X → Matrix2),
            let c := ctr i
            let W := Metric.ball c R
            SameOriginalChartRows S x i R A₀ ∧
            IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
            0 < t ∧ (∀ z, α z = L₀ (L₀.symm c + t • z)) ∧
            α '' Metric.closedBall (0 : X) 1 ⊆ W ∧
            (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y)) ∧
            (∀ z ∈ O, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
            (∀ z ∈ O, ∀ q : P, proj i (α z) = q.val →
              ∀ F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) q F →
                ∀ s, op (Y z) (F s) = F (γ.map q s)) ∧
            0 ∈ O)) →
      let D := fun q k => Fcols k (θ₀ q).2
      let B₁ := fun q k => ψ₀ (SU2HilbertTrace.toMatrix (b₀ k (θ₀ q)))
      let col := fun (h : ASDAdjoint.CovariantTensor E 1) (q : P) (k : Fin 4) =>
          ψ₀ (matrixRead (R' q (h q ![Fₖ q k])))
      let A₁ := fun n => B₁ + col (A n)
      let Z₁ := fun n => col (B n)
      ∀ (f : ℕ → P → P) (D₀ T : ℕ → Set P) (χ : ℕ → E₄ → F₃),
      (∀ n,
        let push : P → P := by classical exact (D₀ n).piecewise (f n) id
        MeasurePreserving push (μ.restrict (D₀ n)) (μ.restrict (T n))) →
      (∀ n, ∀ᵐ z ∂volume.restrict V₀,
        Q₀ z ∈ D₀ n ∧ f n (Q₀ z) ∈ U ∧ χ n z = χend (f n (Q₀ z))) →
      (∀ n, ∀ᵐ z ∂volume.restrict V₀,
        let p := χ n z
        let x := f n (Q₀ z)
        DifferentiableAt ℝ (g₁ n) p ∧
        (∀ k, fderiv ℝ (g₁ n) p (D x k) + B₁ x k * g₁ n p -
          g₁ n p * A₁ n x k + Z₁ n x k * g₁ n p = 0)) ∧
      (∀ᵐ z ∂volume.restrict V₀, ∀ n,
        let p := χ n z
        let x := f n (Q₀ z)
        DifferentiableAt ℝ (g₁ n) p ∧
        (∀ k, fderiv ℝ (g₁ n) p (D x k) + B₁ x k * g₁ n p -
          g₁ n p * A₁ n x k + Z₁ n x k * g₁ n p = 0)) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P X V H
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro I C χ op Tr obs Frame
  let _ : MeasurableSpace P := borel _
  intro g μ ctr M proj valid₀ Phys hg hmeas hν horder
    side c hc θ₀ hθ Yend Fend Iend σ Fcols χend dχend Fₖ R' C₀ v₀ b₀
    ρ₀ ψ₀ hρ hψ U hU hsub hleft hmul V₀ Q₀ hQ x g₁ A B hseq D B₁ col A₁ Z₁
  refine each_ordinary_matrix_equation_gives_the_translated_four_residuals
    ρ₀ ψ₀ hleft hmul S hg U hU χend V₀ Q₀ hQ g₁ (fun _ => D) (fun _ => B₁) A₁ Z₁ ?_
  intro n
  obtain ⟨u, hatlas, ⟨a, b', hab, hA, hB⟩, hgauge, hwindow⟩ := hseq n
  exact the_unshifted_physical_arrow_needs_only_the_single_end_gauge_reading
    S hg hmeas hν horder u x hatlas a b' hab (A n) (B n) hA hB
    side c hc θ₀ hθ ρ₀ ψ₀ hρ hψ U hU hsub (g₁ n) hgauge hwindow

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    let X := Model 4
    let V := ASDAdjoint.AdjointModel
    let H := S.endGeometry
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Tr := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : X) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : X) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let Frame := fun (i : I) (y : X) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    letI : MeasurableSpace P := borel _
    let g := S.metricData.metric
    let μ := S.measure
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let M := Completion.Ambient disk
    let proj := fun i : I => Sum.elim (fun a : P => fun y : X => ((χ a).symm y).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let Phys := fun (a : S.Configuration) (A : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val S.nativeAdjoint
        1 (S.order - 1) (fun _ => 1) a A
    S.GeometryConditions → Measured S → 0 < ν → S.order = 4 →
    ∀ (side : Bool) (c : NativeEndCylinder Knot side ≃ₜ ↥(nativeEndRegion S.completion side)),
    ActualUncutEndRead S side c →
    ∀ θ₀ : NativeP S → ℝ × EndBase Knot side,
    (∀ x, θ₀ (c x).val = endTimeProduct Knot side x) →
    let Y := EndBase Knot side
    let F := ℝ × Model 3
    let Iend := 𝓘(ℝ, F)
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := Knot) side (1 : Circle)) y.val
    let Fcols : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := Knot) side) (ν : ℝ) 1 y k)))
    let χend := fun q : NativeP S => ((θ₀ q).1, σ (θ₀ q).2)
    let dχend : NativeP S → Model 4 →L[ℝ] F :=
      fun q => mfderiv (𝓡 4) Iend χend q
    let Fₖ := fun q i => (dχend q).inverse (Fcols i (θ₀ q).2)
    let R' := originalActualAdjointEndCoefficientLinear S.bundle side
    let C₀ := S.boundary side
    let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := Knot) side) (ν : ℝ) 1 y
    let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) C₀.val C₀.property.1 p.2 (v₀ p.2 j)))
    ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2) (ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    ∀ U : Set P, IsOpen U → U ⊆ nativeEndRegion G side →
    (∀ y, ψ₀ (ρ₀ y) = y) →
    (∀ y z, ρ₀ (y * z) = ρ₀ y * ρ₀ z) →
    ∀ (V₀ : Set E₄) (Q₀ : E₄ → P),
      Measure.QuasiMeasurePreserving Q₀ (volume.restrict V₀) μ →
    ∀ (x : ℕ → S.Configuration) (g₁ : ℕ → F₃ → Q)
      (A B : ℕ → ASDAdjoint.CovariantTensor E 1),
    (∀ n : ℕ, ∃ u : S.Gauge,
      let γ := u.val.1
      (∀ p₀ : M, ∃ (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V)
          (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X) (Z : Set M) (O : Set X) (Y : X → Matrix2),
        let b₀ := ctr i
        let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
        p₀ ∈ interior Z ∧ IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ O ∧
        SameOriginalChartRows S x i R A ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball b₀ R ∧
        (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y)) ∧
        (∀ z ∈ O, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
          ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
            ∀ s, op (Y z) (F s) = F (γ.map p s)) ∧
      (∃ a b' : S.Configuration, weakArrow S u a b' ∧ Phys a (A n) ∧ Phys b' (B n)) ∧
        (∀ q ∈ U, ∀ F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model,
          (∀ (δ : ASDAdjoint.Section E) v,
            ASDAdjoint.AdjointFiber.toEnd SU2Model (R' q (δ q)) (F v) =
              F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (δ q) v)) →
          ∀ v, op (ρ₀ (g₁ n (χend q))) (F v) = F (γ.map q v)) ∧
        (∀ p ∈ U,
          let i : I := .inl p
          ∃ (R : ℝ) (A₀ : ℕ → Fin 4 → X → V)
            (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X) (O : Set X) (Y : X → Matrix2),
            let c := ctr i
            let W := Metric.ball c R
            SameOriginalChartRows S x i R A₀ ∧
            IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
            0 < t ∧ (∀ z, α z = L₀ (L₀.symm c + t • z)) ∧
            α '' Metric.closedBall (0 : X) 1 ⊆ W ∧
            (∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y)) ∧
            (∀ z ∈ O, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
            (∀ z ∈ O, ∀ q : P, proj i (α z) = q.val →
              ∀ F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) q F →
                ∀ s, op (Y z) (F s) = F (γ.map q s)) ∧
            0 ∈ O)) →
      let D := fun q k => Fcols k (θ₀ q).2
      let B₁ := fun q k => ψ₀ (SU2HilbertTrace.toMatrix (b₀ k (θ₀ q)))
      let col := fun (h : ASDAdjoint.CovariantTensor E 1) (q : P) (k : Fin 4) =>
          ψ₀ (matrixRead (R' q (h q ![Fₖ q k])))
      let A₁ := fun n => B₁ + col (A n)
      let Z₁ := fun n => col (B n)
      ∀ (f : ℕ → P → P) (D₀ T : ℕ → Set P) (χ : ℕ → E₄ → F₃),
      (∀ n,
        let push : P → P := by classical exact (D₀ n).piecewise (f n) id
        MeasurePreserving push (μ.restrict (D₀ n)) (μ.restrict (T n))) →
      (∀ n, ∀ᵐ z ∂volume.restrict V₀,
        Q₀ z ∈ D₀ n ∧ f n (Q₀ z) ∈ U ∧ χ n z = χend (f n (Q₀ z))) →
      (∀ n, ∀ᵐ z ∂volume.restrict V₀,
        let p := χ n z
        let x := f n (Q₀ z)
        DifferentiableAt ℝ (g₁ n) p ∧
        (∀ k, fderiv ℝ (g₁ n) p (D x k) + B₁ x k * g₁ n p -
          g₁ n p * A₁ n x k + Z₁ n x k * g₁ n p = 0)) ∧
      (∀ᵐ z ∂volume.restrict V₀, ∀ n,
        let p := χ n z
        let x := f n (Q₀ z)
        DifferentiableAt ℝ (g₁ n) p ∧
        (∀ k, fderiv ℝ (g₁ n) p (D x k) + B₁ x k * g₁ n p -
          g₁ n p * A₁ n x k + Z₁ n x k * g₁ n p = 0)) := the_genuine_arrow_has_the_four_shifted_residuals_for_its_actual_end_columns.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheGenuineArrowHasTheFourShiftedResidualsForItsActualEndColumns
