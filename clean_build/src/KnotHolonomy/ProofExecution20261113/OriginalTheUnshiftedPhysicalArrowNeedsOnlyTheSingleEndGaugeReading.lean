import KnotHolonomy.ProofExecution20261113.OriginalTheOrdinaryEndClockAndTheMovingFrameAgreeOnBothPhysicalInputs
import KnotHolonomy.ProofExecution20261113.OriginalOneGenuineArrowOnOrdinaryWindowsGivesTheFourPointwiseReads
import KnotHolonomy.ProofExecution20261113.OriginalAnOrdinaryPhysicalGaugeEquationNeedsNoSeparateFrameChoice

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
open OriginalTheOrdinaryEndClockAndTheMovingFrameAgreeOnBothPhysicalInputs
open OriginalOneGenuineArrowOnOrdinaryWindowsGivesTheFourPointwiseReads
open OriginalAnOrdinaryPhysicalGaugeEquationNeedsNoSeparateFrameChoice
local notation "E₄" => Model 4
local notation "F₃" => (ℝ × Model 3)
local notation "Q" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalTheUnshiftedPhysicalArrowNeedsOnlyTheSingleEndGaugeReading

universe u

theorem the_unshifted_physical_arrow_needs_only_the_single_end_gauge_reading :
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
    ∀ g₁ : F₃ → Q,
        (∀ q ∈ U, ∀ F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model,
          (∀ (δ : ASDAdjoint.Section E) v,
            ASDAdjoint.AdjointFiber.toEnd SU2Model (R' q (δ q)) (F v) =
              F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (δ q) v)) →
          ∀ v, op (ρ₀ (g₁ (χend q))) (F v) = F (γ.map q v)) →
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
            0 ∈ O) →
        let D := fun q k => Fcols k (θ₀ q).2
        let B₁ := fun q k => ψ₀ (SU2HilbertTrace.toMatrix (b₀ k (θ₀ q)))
        let col := fun (h : ASDAdjoint.CovariantTensor E 1) (q : P) (k : Fin 4) =>
          ψ₀ (matrixRead (R' q (h q ![Fₖ q k])))
        let A₁ := B₁ + col A
        let Z₁ := col B
        (∀ p ∈ U, ∃ (a : P) (O : Set E₄) (α : E₄ → E₄),
          let c := extChartAt (𝓡 4) a
          IsOpen O ∧ DifferentiableOn ℝ α O ∧ IsOpen (α '' O) ∧
          α '' O ⊆ c.target ∧ p ∈ c.source ∧ c p ∈ α '' O ∧
          ∃ (ψ : E₄ → F₃) (R : E₄ → Q ≃ₗᵢ[ℝ] Q) (Y : E₄ → Matrix2),
            ∀ᵐ z ∂volume.restrict O,
              let p := c.symm (α z)
              ψ z = χend p ∧ ContDiffAt ℝ 1 ψ z ∧
              (fderiv ℝ ψ z).IsInvertible ∧
              ContDiffAt ℝ 1 (fun w => (R w).toContinuousLinearEquiv.toContinuousLinearMap) z ∧
              ContDiffAt ℝ 1 Y z ∧
              (∀ᶠ w in 𝓝 z, Y w = ρ₀ (R w (g₁ (ψ w)))) ∧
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
                    ρ₀ (Bc i) * Y z - Y z * ρ₀ (Ac i) + ρ₀ (Zc i) * Y z = 0) := by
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
  intro g μ ctr M proj valid₀ Phys hg hmeas hν horder u γ x hatlas a b' hab A B hA hB
    side c hc θ₀ hθ Yend Fend Iend σ Fcols χend dχend Fₖ R' C₀ v₀ b₀
    ρ₀ ψ₀ hρ hψ U hU hsub g₁ hgauge hwindow D B₁ col A₁ Z₁
  refine one_genuine_arrow_on_ordinary_windows_gives_the_four_pointwise_reads
    S hg hmeas hν horder u x hatlas a b' hab A B hA hB U ρ₀ χend g₁ D B₁ A₁ Z₁ ?_
  intro p hp
  let i : I := .inl p
  obtain ⟨R, A₀, L₀, t, α, O, Y, hrows, hopen, hsmall, ht, hα,
    hball, hstrong, hunit, hmap, hzero⟩ := hwindow p hp
  obtain ⟨_, _, hvalid, _, _, L, hL, ha, _, _, _, htarget, hsource, _, _⟩ :=
    an_ordinary_physical_gauge_equation_needs_no_separate_frame_choice
      S hg hmeas hν horder u x hatlas a b' hab A B hA hB p R A₀ L₀ t α O Y
        hrows hopen hsmall ht hα hball hstrong hunit hmap hzero
  let β := fun z : X => ctr i + t • L₀ z
  have heq : ⇑α = β := by
    funext z
    exact (ha z).trans (congrArg (ctr i + ·) (hL z))
  let Q₀ := (χ p).symm ∘ β
  have hcenter : Q₀ 0 = p := by
    change (χ p).symm (ctr i + t • L₀ 0) = p
    rw [map_zero, smul_zero, add_zero]
    exact (χ p).left_inv hsource
  let O₁ := O ∩ Q₀ ⁻¹' U
  have hO₁ : IsOpen O₁ := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have htgt : β z ∈ (χ p).target := htarget ⟨z, hz.1, congrFun heq z⟩
    have hβ : Continuous β := heq ▸ α.continuous
    have hq : ContinuousAt Q₀ z :=
      (continuousAt_extChartAt_symm'' htgt).comp hβ.continuousAt
    exact inter_mem (hopen.mem_nhds hz.1) (hq.preimage_mem_nhds (hU.mem_nhds hz.2))
  have hzero₁ : (0 : X) ∈ O₁ := ⟨hzero, show Q₀ 0 ∈ U from hcenter.symm ▸ hp⟩
  have hregion : MapsTo Q₀ O₁ (nativeEndRegion G side) := fun _ hz => hsub hz.2
  have hΩ : β '' O₁ ⊆ Metric.ball (ctr i) R := by
    rintro _ ⟨z, hz, rfl⟩
    have hz₁ : z ∈ Metric.closedBall (0 : X) 1 :=
      Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by norm_num : (1 : ℝ)/8 ≤ 1) (hsmall hz.1))
    exact hball ⟨z, hz₁, congrFun heq z⟩
  refine ⟨R, A₀, L₀, t, α, O₁, Y, hrows, hO₁, fun _ hz => hsmall hz.1, ht,
    hα, hball, fun z hz => hstrong z hz.1, fun z hz => hunit z hz.1,
    fun z hz => hmap z hz.1, hzero₁, ?_⟩
  intro r _hsmooth hlaw
  rw [heq] at hmap ⊢
  have hν' : 0 < (ν : ℝ) := by exact_mod_cast hν
  have hdata := the_ordinary_end_clock_and_the_moving_frame_agree_on_both_physical_inputs
    S hν' side c hc θ₀ hθ hg p R hvalid r hlaw t ht L₀ O₁ hΩ hO₁ hregion
    0 le_rfl id contMDiffOn_id (by
      intro y hy
      simp)
    ρ₀ ψ₀ hρ hψ Y g₁ (fun z => (γ.map (Q₀ z)).toContinuousLinearMap)
    (fun z hz F hF v => by
      simp only [Function.comp_apply, add_zero]
      exact hgauge (Q₀ z) hz.2 F hF v)
    (fun z hz F hF v => hmap z hz.1 (Q₀ z) rfl F hF v)
  simp only [add_zero] at hdata
  obtain ⟨frame, hclock, hsmooth, hall⟩ := hdata
  refine ⟨χend ∘ Q₀, frame, ?_⟩
  filter_upwards [ae_restrict_mem hO₁.measurableSet] with z hz
  obtain ⟨hinv, hevent, N, C₁, hmul, hrot, hdir, hread, hgram⟩ := hall z hz
  have he (j : Fin 4) : EuclideanSpace.basisFun (Fin 4) ℝ j = S4StereographicMetric.basis j := by
    simp only [EuclideanSpace.basisFun_apply, S4StereographicMetric.basis]
  refine ⟨rfl, (hclock.contDiffAt (hO₁.mem_nhds hz)).of_le (by simp), hinv,
    (hsmooth.contDiffAt (hO₁.mem_nhds hz)).of_le (by simp), hevent,
    N, C₁, hmul, ?_, ?_, ?_, hgram⟩
  · intro y j
    rw [he j]
    exact hrot y j
  · intro j
    rw [he j]
    exact hdir j
  · intro j
    rw [he j]
    exact hread A B j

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
    ∀ g₁ : F₃ → Q,
        (∀ q ∈ U, ∀ F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model,
          (∀ (δ : ASDAdjoint.Section E) v,
            ASDAdjoint.AdjointFiber.toEnd SU2Model (R' q (δ q)) (F v) =
              F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (δ q) v)) →
          ∀ v, op (ρ₀ (g₁ (χend q))) (F v) = F (γ.map q v)) →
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
            0 ∈ O) →
        let D := fun q k => Fcols k (θ₀ q).2
        let B₁ := fun q k => ψ₀ (SU2HilbertTrace.toMatrix (b₀ k (θ₀ q)))
        let col := fun (h : ASDAdjoint.CovariantTensor E 1) (q : P) (k : Fin 4) =>
          ψ₀ (matrixRead (R' q (h q ![Fₖ q k])))
        let A₁ := B₁ + col A
        let Z₁ := col B
        (∀ p ∈ U, ∃ (a : P) (O : Set E₄) (α : E₄ → E₄),
          let c := extChartAt (𝓡 4) a
          IsOpen O ∧ DifferentiableOn ℝ α O ∧ IsOpen (α '' O) ∧
          α '' O ⊆ c.target ∧ p ∈ c.source ∧ c p ∈ α '' O ∧
          ∃ (ψ : E₄ → F₃) (R : E₄ → Q ≃ₗᵢ[ℝ] Q) (Y : E₄ → Matrix2),
            ∀ᵐ z ∂volume.restrict O,
              let p := c.symm (α z)
              ψ z = χend p ∧ ContDiffAt ℝ 1 ψ z ∧
              (fderiv ℝ ψ z).IsInvertible ∧
              ContDiffAt ℝ 1 (fun w => (R w).toContinuousLinearEquiv.toContinuousLinearMap) z ∧
              ContDiffAt ℝ 1 Y z ∧
              (∀ᶠ w in 𝓝 z, Y w = ρ₀ (R w (g₁ (ψ w)))) ∧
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
                    ρ₀ (Bc i) * Y z - Y z * ρ₀ (Ac i) + ρ₀ (Zc i) * Y z = 0) := the_unshifted_physical_arrow_needs_only_the_single_end_gauge_reading.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheUnshiftedPhysicalArrowNeedsOnlyTheSingleEndGaugeReading
