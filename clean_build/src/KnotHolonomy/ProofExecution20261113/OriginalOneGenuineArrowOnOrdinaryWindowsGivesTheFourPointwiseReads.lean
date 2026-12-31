import KnotHolonomy.ProofExecution20261113.OriginalAnOrdinaryPhysicalGaugeEquationNeedsNoSeparateFrameChoice
import KnotHolonomy.ProofExecution20261113.OriginalEachOrdinaryMatrixEquationGivesTheTranslatedFourResiduals

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
set_option maxHeartbeats 1080000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 6500000
set_option synthInstance.maxSize 7900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization (StrongWithRowsAt)
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalAnOrdinaryPhysicalGaugeEquationNeedsNoSeparateFrameChoice
open OriginalEachOrdinaryMatrixEquationGivesTheTranslatedFourResiduals
local notation "E₄" => Model 4
local notation "F₃" => (ℝ × Model 3)
local notation "Q" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalOneGenuineArrowOnOrdinaryWindowsGivesTheFourPointwiseReads

universe u

private theorem residual_of_matrix_reads
    (ρ : Q →L[ℝ] Matrix2) (Y d : Matrix2) (r X Z : ASDAdjoint.AdjointModel)
    (b a z : Q) (hb : ρ b = matrixRead r) (ha : ρ a = matrixRead (X + r))
    (hz : ρ z = matrixRead Z)
    (heq : d + matrixRead (Z + r) * Y = Y * matrixRead (X + r)) :
    d + ρ b * Y - Y * ρ a + ρ z * Y = 0 := by
  have hadd : matrixRead (Z + r) = matrixRead Z + matrixRead r :=
    OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.1 Z r
  rw [hadd, add_mul] at heq
  rw [hb, ha, hz, ← heq]
  abel

theorem one_genuine_arrow_on_ordinary_windows_gives_the_four_pointwise_reads :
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
    let Dₐ := S.nativeAdjoint
    let X := Model 4
    let V := ASDAdjoint.AdjointModel
    let b := ASDDomains.coefficientBasis
    let H := S.endGeometry
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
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
    let read := fun (i : I) (h : ASDAdjoint.CovariantTensor E 1) (z : X) => Sum.elim
      (fun a : P => (continuousMultilinearCurryFin1 ℝ X V).symm (anchoredHomRead V a h z))
      (fun s => originalActualOffAxisCoverTensor E J (C s) 1 h z) i
    let proj := fun i : I => Sum.elim (fun a : P => fun y : X => ((χ a).symm y).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let Phys := fun (a : S.Configuration) (A : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val S.nativeAdjoint
        1 (S.order - 1) (fun _ => 1) a A
    S.GeometryConditions → Measured S → 0 < ν → S.order = 4 →
    ∀ u : S.Gauge,
      let γ := u.val.1
      ∀ x : ℕ → S.Configuration,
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
            ∀ s, op (Y z) (F s) = F (γ.map p s)) →
        ∀ a b' : S.Configuration, weakArrow S u a b' →
          ∀ (A B : ASDAdjoint.CovariantTensor E 1), Phys a A → Phys b' B →
        ∀ (U : Set P) (ρ : Q →L[ℝ] Matrix2) (θ : P → F₃) (g₁ : F₃ → Q)
          (D : P → Fin 4 → F₃) (B₁ A₁ Z₁ : P → Fin 4 → Q),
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
            0 ∈ O ∧
            ∀ r : Fin 4 → X → V,
              (∀ j, ContDiffOn ℝ ∞ (r j) W) →
              (∀ z ∈ W, ∀ j (o l : Fin ASDDomains.coefficientDimension),
                b.repr (bracket (r j z) (b l)) o =
                  CovariantWeakSobolev.connectionCoefficient V Dₐ.val b p j o l z) →
              ∃ (ψ : X → F₃) (R' : X → Q ≃ₗᵢ[ℝ] Q),
                ∀ᵐ z ∂volume.restrict O,
                  let ξ := α z
                  let q := (χ p).symm ξ
                  ψ z = θ q ∧ ContDiffAt ℝ 1 ψ z ∧
                  (fderiv ℝ ψ z).IsInvertible ∧
                  ContDiffAt ℝ 1 (fun w => (R' w).toContinuousLinearEquiv.toContinuousLinearMap) z ∧
                  (∀ᶠ w in 𝓝 z, Y w = ρ (R' w (g₁ (ψ w)))) ∧
                  ∃ (N : Matrix (Fin 4) (Fin 4) ℝ) (C₁ : Fin 4 → Q),
                    (∀ x y, R' z (x * y) = R' z x * R' z y) ∧
                    (∀ x j, fderiv ℝ (fun w => R' w x) z (e j) =
                      R' z x * C₁ j - C₁ j * R' z x) ∧
                    (∀ j, fderiv ℝ ψ z (e j) = ∑ k, N k j • D q k) ∧
                    (∀ j,
                      let v := t • L₀ (e j)
                      let r₀ := ∑ l : Fin 4, v.ofLp l • r l ξ
                      let X₀ := read i A ξ (fun _ => v)
                      let Z₀ := read i B ξ (fun _ => v)
                      ρ (C₁ j + ∑ k, N k j • R' z (B₁ q k)) = matrixRead r₀ ∧
                      ρ (C₁ j + ∑ k, N k j • R' z (A₁ q k)) = matrixRead (X₀ + r₀) ∧
                      ρ (∑ k, N k j • R' z (Z₁ q k)) = matrixRead Z₀) ∧
                    ∃ (t' : ℝ) (g' h : Matrix (Fin 4) (Fin 4) ℝ),
                      0 < t' ∧ Nᵀ * N = (t' ^ 2) • g' ∧ h * g' = 1) →
        (∀ p ∈ U, ∃ (a : P) (O : Set E₄) (α : E₄ → E₄),
          let c := extChartAt (𝓡 4) a
          IsOpen O ∧ DifferentiableOn ℝ α O ∧ IsOpen (α '' O) ∧
          α '' O ⊆ c.target ∧ p ∈ c.source ∧ c p ∈ α '' O ∧
          ∃ (ψ : E₄ → F₃) (R : E₄ → Q ≃ₗᵢ[ℝ] Q) (Y : E₄ → Matrix2),
            ∀ᵐ z ∂volume.restrict O,
              let p := c.symm (α z)
              ψ z = θ p ∧ ContDiffAt ℝ 1 ψ z ∧
              (fderiv ℝ ψ z).IsInvertible ∧
              ContDiffAt ℝ 1 (fun w => (R w).toContinuousLinearEquiv.toContinuousLinearMap) z ∧
              ContDiffAt ℝ 1 Y z ∧
              (∀ᶠ w in 𝓝 z, Y w = ρ (R w (g₁ (ψ w)))) ∧
              ∃ (M : Matrix (Fin 4) (Fin 4) ℝ) (C Bc Ac Zc : Fin 4 → Q),
                (∀ x y, R z (x * y) = R z x * R z y) ∧
                (∀ x i, fderiv ℝ (fun w => R w x) z (EuclideanSpace.single i (1 : ℝ)) =
                  R z x * C i - C i * R z x) ∧
                (∀ i, fderiv ℝ ψ z (EuclideanSpace.single i (1 : ℝ)) = ∑ k, M k i • D p k) ∧
                (∀ i, C i + (∑ k, M k i • R z (B₁ p k)) = Bc i ∧
                  C i + (∑ k, M k i • R z (A₁ p k)) = Ac i ∧
                  (∑ k, M k i • R z (Z₁ p k)) = Zc i) ∧
                ∃ (t : ℝ) (g h : Matrix (Fin 4) (Fin 4) ℝ),
                  0 < t ∧ Mᵀ * M = (t ^ 2) • g ∧ h * g = 1 ∧
                  ∀ i, fderiv ℝ Y z (EuclideanSpace.single i (1 : ℝ)) +
                    ρ (Bc i) * Y z - Y z * ρ (Ac i) + ρ (Zc i) * Y z = 0) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P Dₐ X V b H
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro I C χ e op Tr obs Frame
  let _ : MeasurableSpace P := borel _
  intro g μ ctr M read proj valid₀ Phys hg hmeas hν horder u γ x hatlas
    a b' hab A B hA hB U ρ θ g₁ D B₁ A₁ Z₁ hwindow p hp
  let i : I := .inl p
  obtain ⟨R, A₀, L₀, t, α, O, Y, hrows, hopen, hsmall, ht, hα,
    hball, hstrong, hunit, hmap, hzero, hcompat⟩ := hwindow p hp
  obtain ⟨r, _, _, hsmooth, hlaw, L, hL, _, hdiff, hder, hopen', hsub, hsrc, him, heqn⟩ :=
    an_ordinary_physical_gauge_equation_needs_no_separate_frame_choice
      S hg hmeas hν horder u x hatlas a b' hab A B hA hB p R A₀ L₀ t α O Y
        hrows hopen hsmall ht hα hball hstrong hunit hmap hzero
  obtain ⟨ψ, R', hpoint⟩ := hcompat r hsmooth hlaw
  refine ⟨p, O, α, hopen, hder, hopen', hsub, hsrc, him, ψ, R', Y, ?_⟩
  have he (j : Fin 4) : e j = EuclideanSpace.single j (1 : ℝ) := by
    unfold e
    rw [EuclideanSpace.basisFun_apply]
  filter_upwards [hpoint, heqn, ae_restrict_mem hopen.measurableSet] with z hz hpde hmem
  obtain ⟨hq, hψ, hinv, hR, hy, N, C₁, hprod, hrot, hdir, hread,
    t', g', h, ht', hgram, hleft⟩ := hz
  let q := (χ p).symm (α z)
  let Bc := fun j => C₁ j + ∑ k, N k j • R' z (B₁ q k)
  let Ac := fun j => C₁ j + ∑ k, N k j • R' z (A₁ q k)
  let Zc := fun j => ∑ k, N k j • R' z (Z₁ q k)
  refine ⟨hq, hψ, hinv, hR, hdiff z hmem, hy, N, C₁, Bc, Ac, Zc, hprod, ?_, ?_,
    fun _ => ⟨rfl, rfl, rfl⟩, t', g', h, ht', hgram, hleft, ?_⟩
  · intro y j
    rw [← he j]
    exact hrot y j
  · intro j
    rw [← he j]
    exact hdir j
  · intro j
    rw [← he j]
    let v := t • L₀ (e j)
    let r₀ := ∑ l : Fin 4, v.ofLp l • r l (α z)
    let X₀ := read i A (α z) (fun _ => v)
    let Z₀ := read i B (α z) (fun _ => v)
    obtain ⟨hb, ha, hz'⟩ := hread j
    refine residual_of_matrix_reads ρ (Y z) (fderiv ℝ Y z (e j)) r₀ X₀ Z₀
      (Bc j) (Ac j) (Zc j) hb ha hz' ?_
    have hj := hpde j
    simp only [hL] at hj
    exact hj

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
    let Dₐ := S.nativeAdjoint
    let X := Model 4
    let V := ASDAdjoint.AdjointModel
    let b := ASDDomains.coefficientBasis
    let H := S.endGeometry
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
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
    let read := fun (i : I) (h : ASDAdjoint.CovariantTensor E 1) (z : X) => Sum.elim
      (fun a : P => (continuousMultilinearCurryFin1 ℝ X V).symm (anchoredHomRead V a h z))
      (fun s => originalActualOffAxisCoverTensor E J (C s) 1 h z) i
    let proj := fun i : I => Sum.elim (fun a : P => fun y : X => ((χ a).symm y).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let Phys := fun (a : S.Configuration) (A : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val S.nativeAdjoint
        1 (S.order - 1) (fun _ => 1) a A
    S.GeometryConditions → Measured S → 0 < ν → S.order = 4 →
    ∀ u : S.Gauge,
      let γ := u.val.1
      ∀ x : ℕ → S.Configuration,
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
            ∀ s, op (Y z) (F s) = F (γ.map p s)) →
        ∀ a b' : S.Configuration, weakArrow S u a b' →
          ∀ (A B : ASDAdjoint.CovariantTensor E 1), Phys a A → Phys b' B →
        ∀ (U : Set P) (ρ : Q →L[ℝ] Matrix2) (θ : P → F₃) (g₁ : F₃ → Q)
          (D : P → Fin 4 → F₃) (B₁ A₁ Z₁ : P → Fin 4 → Q),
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
            0 ∈ O ∧
            ∀ r : Fin 4 → X → V,
              (∀ j, ContDiffOn ℝ ∞ (r j) W) →
              (∀ z ∈ W, ∀ j (o l : Fin ASDDomains.coefficientDimension),
                b.repr (bracket (r j z) (b l)) o =
                  CovariantWeakSobolev.connectionCoefficient V Dₐ.val b p j o l z) →
              ∃ (ψ : X → F₃) (R' : X → Q ≃ₗᵢ[ℝ] Q),
                ∀ᵐ z ∂volume.restrict O,
                  let ξ := α z
                  let q := (χ p).symm ξ
                  ψ z = θ q ∧ ContDiffAt ℝ 1 ψ z ∧
                  (fderiv ℝ ψ z).IsInvertible ∧
                  ContDiffAt ℝ 1 (fun w => (R' w).toContinuousLinearEquiv.toContinuousLinearMap) z ∧
                  (∀ᶠ w in 𝓝 z, Y w = ρ (R' w (g₁ (ψ w)))) ∧
                  ∃ (N : Matrix (Fin 4) (Fin 4) ℝ) (C₁ : Fin 4 → Q),
                    (∀ x y, R' z (x * y) = R' z x * R' z y) ∧
                    (∀ x j, fderiv ℝ (fun w => R' w x) z (e j) =
                      R' z x * C₁ j - C₁ j * R' z x) ∧
                    (∀ j, fderiv ℝ ψ z (e j) = ∑ k, N k j • D q k) ∧
                    (∀ j,
                      let v := t • L₀ (e j)
                      let r₀ := ∑ l : Fin 4, v.ofLp l • r l ξ
                      let X₀ := read i A ξ (fun _ => v)
                      let Z₀ := read i B ξ (fun _ => v)
                      ρ (C₁ j + ∑ k, N k j • R' z (B₁ q k)) = matrixRead r₀ ∧
                      ρ (C₁ j + ∑ k, N k j • R' z (A₁ q k)) = matrixRead (X₀ + r₀) ∧
                      ρ (∑ k, N k j • R' z (Z₁ q k)) = matrixRead Z₀) ∧
                    ∃ (t' : ℝ) (g' h : Matrix (Fin 4) (Fin 4) ℝ),
                      0 < t' ∧ Nᵀ * N = (t' ^ 2) • g' ∧ h * g' = 1) →
        (∀ p ∈ U, ∃ (a : P) (O : Set E₄) (α : E₄ → E₄),
          let c := extChartAt (𝓡 4) a
          IsOpen O ∧ DifferentiableOn ℝ α O ∧ IsOpen (α '' O) ∧
          α '' O ⊆ c.target ∧ p ∈ c.source ∧ c p ∈ α '' O ∧
          ∃ (ψ : E₄ → F₃) (R : E₄ → Q ≃ₗᵢ[ℝ] Q) (Y : E₄ → Matrix2),
            ∀ᵐ z ∂volume.restrict O,
              let p := c.symm (α z)
              ψ z = θ p ∧ ContDiffAt ℝ 1 ψ z ∧
              (fderiv ℝ ψ z).IsInvertible ∧
              ContDiffAt ℝ 1 (fun w => (R w).toContinuousLinearEquiv.toContinuousLinearMap) z ∧
              ContDiffAt ℝ 1 Y z ∧
              (∀ᶠ w in 𝓝 z, Y w = ρ (R w (g₁ (ψ w)))) ∧
              ∃ (M : Matrix (Fin 4) (Fin 4) ℝ) (C Bc Ac Zc : Fin 4 → Q),
                (∀ x y, R z (x * y) = R z x * R z y) ∧
                (∀ x i, fderiv ℝ (fun w => R w x) z (EuclideanSpace.single i (1 : ℝ)) =
                  R z x * C i - C i * R z x) ∧
                (∀ i, fderiv ℝ ψ z (EuclideanSpace.single i (1 : ℝ)) = ∑ k, M k i • D p k) ∧
                (∀ i, C i + (∑ k, M k i • R z (B₁ p k)) = Bc i ∧
                  C i + (∑ k, M k i • R z (A₁ p k)) = Ac i ∧
                  (∑ k, M k i • R z (Z₁ p k)) = Zc i) ∧
                ∃ (t : ℝ) (g h : Matrix (Fin 4) (Fin 4) ℝ),
                  0 < t ∧ Mᵀ * M = (t ^ 2) • g ∧ h * g = 1 ∧
                  ∀ i, fderiv ℝ Y z (EuclideanSpace.single i (1 : ℝ)) +
                    ρ (Bc i) * Y z - Y z * ρ (Ac i) + ρ (Zc i) * Y z = 0) := one_genuine_arrow_on_ordinary_windows_gives_the_four_pointwise_reads.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneGenuineArrowOnOrdinaryWindowsGivesTheFourPointwiseReads
