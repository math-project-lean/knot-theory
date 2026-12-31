import KnotHolonomy.ProofExecution20261113.OriginalOneLateEquationIsReadSimultaneouslyOnEverySmallerBand
import KnotHolonomy.ProofExecution20261113.OriginalEveryActualShiftUsesTheSameFourClockDifferentials
import KnotHolonomy.ProofExecution20261113.OriginalAWholePhysicalConnectionReturnsFromEitherFarEndToOneFixedThickStrip

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 132000
set_option maxHeartbeats 1100000000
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

private abbrev landingOperatorGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] landingOperatorGroup

open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization (StrongWithRowsAt)
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalTheUnshiftedPhysicalArrowNeedsOnlyTheSingleEndGaugeReading
open CovariantSobolev CobordismPerturbations
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open OriginalASDRegularSourcePRO002NativeEndJointNorm
open Pro002Resume.OriginalEndJointRankOneCoefficients
local notation "F₃" => (ℝ × Model 3)
local notation "Q" => Quaternion ℝ

open OriginalOneLateEquationIsReadSimultaneouslyOnEverySmallerBand
open OriginalEveryActualShiftUsesTheSameFourClockDifferentials
open OriginalAWholePhysicalConnectionReturnsFromEitherFarEndToOneFixedThickStrip

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalEquationOnAChosenLateStripNeedsNoExtraTranslation

universe u

private def complexCoordinate (x y : ℝ) : ℂ :=
  (x : ℂ) + (y : ℂ) * Complex.I

private def orderedMatrix (q : Quaternion ℝ) : Matrix2 :=
  let a := complexCoordinate q.re q.imI
  let b := complexCoordinate q.imJ q.imK
  !![a, b; -star b, star a]

private theorem multiplyPhysicalEntries
    (ρ : Quaternion ℝ →L[ℝ] Matrix2)
    (hentries : ∀ q : Quaternion ℝ,
        ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) :
    ∀ q r, ρ (q * r) = ρ q * ρ r := by
  have hρ (q : Quaternion ℝ) : ρ q = orderedMatrix q := by
    obtain ⟨h₀₀, h₀₁, h₁₀, h₁₁⟩ := hentries q
    ext i j : 1
    fin_cases i <;> fin_cases j
    · exact h₀₀
    · exact h₀₁
    · change ρ q 1 0 = -star (complexCoordinate q.imJ q.imK)
      rw [h₁₀, h₀₁, complexCoordinate]
    · change ρ q 1 1 = star (complexCoordinate q.re q.imI)
      rw [h₁₁, h₀₀, complexCoordinate]
  intro q r
  rw [hρ (q * r), hρ q, hρ r]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [orderedMatrix, complexCoordinate, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im] <;> ring

private theorem sameOpenRegion
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (e : Bool) :
    nativeEndRegion G e =
      {p : ASDGeometry.Complement G |
        p.val ∈ Set.range (ASDGeometry.openEndMap (d := disk) e) ∧
          1 < actualCompletedHeight disk p.val} := by
  apply Set.ext
  intro p
  constructor
  · rintro ⟨z, ht, hz⟩
    refine ⟨⟨z, hz⟩, ?_⟩
    have he := (congrArg (actualCompletedHeight disk) hz).symm.trans
      (actualCompletedHeight_openEnd disk e z)
    exact lt_of_lt_of_eq (show 1 < z.2.val from ht) he.symm
  · rintro ⟨⟨z, hz⟩, ht⟩
    refine ⟨z, ?_, hz⟩
    have he := (congrArg (actualCompletedHeight disk) hz).symm.trans
      (actualCompletedHeight_openEnd disk e z)
    exact lt_of_lt_of_eq ht he

private theorem samePiecewisePush
    {P : Type u} [TopologicalSpace P] [MeasurableSpace P] (μ : Measure P)
    {U V : Set P} (h : U = V) (f : OpenPartialHomeomorph P P)
    (hmp : MeasurePreserving (V.piecewise (f : P → P) id)
      (μ.restrict V) (μ.restrict f.target)) :
    MeasurePreserving (U.piecewise (f : P → P) id)
      (μ.restrict U) (μ.restrict f.target) := by
  subst V
  exact hmp

theorem the_physical_equation_on_a_chosen_late_strip_needs_no_extra_translation :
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
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := Knot) side (1 : Circle)) y.val
    let Fcols : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := Knot) side) (ν : ℝ) 1 y k)))
    let χend := fun q : NativeP S => ((θ₀ q).1, σ (θ₀ q).2)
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
    let U := nativeEndRegion G side
    ∀ t₀ : ℕ → ℕ, (∀ n, 3 ≤ t₀ n) →
    let s := fun n => ((t₀ n - 3 : ℕ) : ℝ)
    let W := {u : P | u ∈ U ∧ 5/2 < actualCompletedHeight disk u.val ∧
      actualCompletedHeight disk u.val < 129/32}
    let Dland := fun n => {u : P | u ∈ U ∧
      (t₀ n : ℝ) - 1 < actualCompletedHeight disk u.val ∧
      actualCompletedHeight disk u.val < (t₀ n : ℝ) + 2}
    let π₀ := fun n (p : P) => ((θ₀ p).1 + s n, (θ₀ p).2)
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
        (∀ q ∈ Dland n, ∀ F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model,
          (∀ (δ : ASDAdjoint.Section E) v,
            ASDAdjoint.AdjointFiber.toEnd SU2Model (R' q (δ q)) (F v) =
              F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (δ q) v)) →
          ∀ v, op (ρ₀ (g₁ n (χend q))) (F v) = F (γ.map q v)) ∧
        (∀ p ∈ Dland n,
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
      letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
      letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
      letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
      letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
      letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
        fun q => ASDAdjoint.fiberFiniteDimensional E q
      letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
        fun q => ASDAdjoint.fiberCompleteSpace E q
      letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
        fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
      letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
        fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
      letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
        fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
      let η := ψ₀.comp SU2HilbertTrace.toMatrix
      let r (t : ℝ) : Completion.PositiveTime :=
        ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
      let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
        actualEndRankOneCoefficients E side (ν : ℝ) 1 T (p.2, r p.1)
      let Xend (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
          PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
        WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
      let B' := fun k p => η (b₀ k p)
      let A' := fun (A : ASDAdjoint.CovariantTensor E 1) k p => B' k p + Xend A p k
      let χ₀ := fun n z => ((π₀ n z).1, σ (π₀ n z).2)
      (∀ n, ∀ᵐ z ∂μ, z ∈ W →
        let p := χ₀ n z
        DifferentiableAt ℝ (g₁ n) p ∧
        (∀ k, fderiv ℝ (g₁ n) p (Fcols k (π₀ n z).2) + B' k (π₀ n z) * g₁ n p -
          g₁ n p * A' (A n) k (π₀ n z) + Xend (B n) (π₀ n z) k * g₁ n p = 0)) ∧
      (∀ᵐ z ∂μ, z ∈ W → ∀ n,
        let p := χ₀ n z
        DifferentiableAt ℝ (g₁ n) p ∧
        (∀ k, fderiv ℝ (g₁ n) p (Fcols k (π₀ n z).2) + B' k (π₀ n z) * g₁ n p -
          g₁ n p * A' (A n) k (π₀ n z) + Xend (B n) (π₀ n z) k * g₁ n p = 0)) := by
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
    side c hc θ₀ hθ Yend Fend σ Fcols χend R' C₀ v₀ b₀
    ρ₀ ψ₀ hρ hψ U t₀ ht s W Dland π₀ x g₁ A B hseq
  let _ : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  let _ : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  let _ : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  let _ : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  let _ : ∀ q : P, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  intro η r row Xend B' A' χ₀
  obtain ⟨_, hU, _, _, _, hshift⟩ :=
    every_actual_shift_uses_the_same_four_clock_differentials
      S (by exact_mod_cast hν) side c hc θ₀ hθ hg
  have hmul := multiplyPhysicalEntries ρ₀ hρ
  obtain ⟨_, _, htranslate⟩ :=
    the_actual_height_translation_returns_every_connection_on_a_neighborhood_of_the_full_closed_unit_slab_with_all_jets
      S hν hg hmeas
  have hmove := fun n => htranslate side (t₀ n) (ht n)
  let f : ℕ → OpenPartialHomeomorph P P := fun n => Classical.choose (hmove n)
  have hf := fun n => Classical.choose_spec (hmove n)
  have hregion := sameOpenRegion G side
  refine one_late_equation_is_read_simultaneously_on_every_smaller_band
    S hg hmeas hν horder side c hc θ₀ hθ ρ₀ ψ₀ hρ hψ hU hmul
    t₀ ht x g₁ A B hseq (fun n => (f n : P → P)) (fun n => (f n).target) ?_ ?_
  · intro n
    obtain ⟨_, _, _, _, _, _, _, hmp, _⟩ := hf n
    refine samePiecewisePush μ hregion (f n) ?_
    convert hmp.1 using 1
    funext q
    simp only [Set.piecewise]
    split_ifs <;> rfl
  · intro n p hp
    obtain ⟨hsrc, _, hforw, _, _, hpoint, hh, _, _⟩ := hf n
    have hs : (f n).source = U := hsrc.trans hregion.symm
    have hsmooth : ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n : P → P) U := by
      rw [← hs]
      exact hforw
    have hread := hshift (s n) (Nat.cast_nonneg _) (f n) hsmooth (by
      intro z hz
      apply Subtype.ext
      exact hpoint (z.1.val, z.2) hz
        (actual_boundary_cylinder_is_off_surface S.completion side z))
    obtain ⟨hmem, hcoord, _⟩ := hread.2.2 p hp.1
    have hpU : p ∈ U := hp.1
    have hpV := Eq.mp (congrArg (fun D : Set P => p ∈ D) hregion) hpU
    exact ⟨hmem, hh p hpV, hcoord⟩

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
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := Knot) side (1 : Circle)) y.val
    let Fcols : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := Knot) side) (ν : ℝ) 1 y k)))
    let χend := fun q : NativeP S => ((θ₀ q).1, σ (θ₀ q).2)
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
    let U := nativeEndRegion G side
    ∀ t₀ : ℕ → ℕ, (∀ n, 3 ≤ t₀ n) →
    let s := fun n => ((t₀ n - 3 : ℕ) : ℝ)
    let W := {u : P | u ∈ U ∧ 5/2 < actualCompletedHeight disk u.val ∧
      actualCompletedHeight disk u.val < 129/32}
    let Dland := fun n => {u : P | u ∈ U ∧
      (t₀ n : ℝ) - 1 < actualCompletedHeight disk u.val ∧
      actualCompletedHeight disk u.val < (t₀ n : ℝ) + 2}
    let π₀ := fun n (p : P) => ((θ₀ p).1 + s n, (θ₀ p).2)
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
        (∀ q ∈ Dland n, ∀ F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model,
          (∀ (δ : ASDAdjoint.Section E) v,
            ASDAdjoint.AdjointFiber.toEnd SU2Model (R' q (δ q)) (F v) =
              F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (δ q) v)) →
          ∀ v, op (ρ₀ (g₁ n (χend q))) (F v) = F (γ.map q v)) ∧
        (∀ p ∈ Dland n,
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
      letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
      letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
      letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
      letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
      letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
        fun q => ASDAdjoint.fiberFiniteDimensional E q
      letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
        fun q => ASDAdjoint.fiberCompleteSpace E q
      letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
        fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
      letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
        fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
      letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
        fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
      let η := ψ₀.comp SU2HilbertTrace.toMatrix
      let r (t : ℝ) : Completion.PositiveTime :=
        ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
      let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
        actualEndRankOneCoefficients E side (ν : ℝ) 1 T (p.2, r p.1)
      let Xend (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
          PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
        WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
      let B' := fun k p => η (b₀ k p)
      let A' := fun (A : ASDAdjoint.CovariantTensor E 1) k p => B' k p + Xend A p k
      let χ₀ := fun n z => ((π₀ n z).1, σ (π₀ n z).2)
      (∀ n, ∀ᵐ z ∂μ, z ∈ W →
        let p := χ₀ n z
        DifferentiableAt ℝ (g₁ n) p ∧
        (∀ k, fderiv ℝ (g₁ n) p (Fcols k (π₀ n z).2) + B' k (π₀ n z) * g₁ n p -
          g₁ n p * A' (A n) k (π₀ n z) + Xend (B n) (π₀ n z) k * g₁ n p = 0)) ∧
      (∀ᵐ z ∂μ, z ∈ W → ∀ n,
        let p := χ₀ n z
        DifferentiableAt ℝ (g₁ n) p ∧
        (∀ k, fderiv ℝ (g₁ n) p (Fcols k (π₀ n z).2) + B' k (π₀ n z) * g₁ n p -
          g₁ n p * A' (A n) k (π₀ n z) + Xend (B n) (π₀ n z) k * g₁ n p = 0)) := the_physical_equation_on_a_chosen_late_strip_needs_no_extra_translation.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalEquationOnAChosenLateStripNeedsNoExtraTranslation
