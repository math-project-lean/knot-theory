import KnotHolonomy.ProofExecution20261113.OriginalTheGenuineArrowHasTheFourShiftedResidualsForItsActualEndColumns
import KnotHolonomy.ProofExecution20261113.OriginalEveryShiftedEndColumnHasItsActualRankOneValue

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

private abbrev shiftedResidualOperatorGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] shiftedResidualOperatorGroup

open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization (StrongWithRowsAt)
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalTheUnshiftedPhysicalArrowNeedsOnlyTheSingleEndGaugeReading
open OriginalEachOrdinaryMatrixEquationGivesTheTranslatedFourResiduals
open CovariantSobolev CobordismPerturbations
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open OriginalASDRegularSourcePRO002NativeEndJointNorm
open Pro002Resume.OriginalEndJointRankOneCoefficients
local notation "E₄" => Model 4
local notation "F₃" => (ℝ × Model 3)
local notation "Q" => Quaternion ℝ

open OriginalTheGenuineArrowHasTheFourShiftedResidualsForItsActualEndColumns
open OriginalEveryShiftedEndColumnHasItsActualRankOneValue

namespace KnotHolonomy.ProofExecution20261113.OriginalARealArrowGivesTheShiftedResidualInTheActualEndCoordinates

universe u

private theorem decode_shifted_quaternion
    (ρ₀ : Q →L[ℝ] Matrix2) (ψ₀ : Matrix2 →L[ℝ] Q)
    (hρ : ∀ q : Q,
      ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0))
    (hψ : ∀ A : Matrix2, ψ₀ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Q)) :
    ∀ y, ψ₀ (ρ₀ y) = y := by
  intro y
  rw [hψ, (hρ y).1, (hρ y).2.1]
  cases y
  simp

private theorem transport_shifted_residual
    (D : F₃ →L[ℝ] Q) (g : Q) {v w : F₃} {b a z b' a' z' : Q}
    (hv : v = w) (hb : b = b') (ha : a = a') (hz : z = z')
    (h : D w + b' * g - g * a' + z' * g = 0) :
    D v + b * g - g * a + z * g = 0 := by
  rw [hv, hb, ha, hz]
  exact h

theorem a_real_arrow_gives_the_shifted_residual_in_the_actual_end_coordinates :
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
    IsOpen U →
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
      ∀ (f : ℕ → P → P) (T : ℕ → Set P) (π₀ : ℕ → E₄ → ℝ × Y),
      (∀ n,
        let push : P → P := by classical exact U.piecewise (f n) id
        MeasurePreserving push (μ.restrict U) (μ.restrict (T n))) →
      (∀ n, ∀ᵐ z ∂volume.restrict V₀,
        Q₀ z ∈ U ∧ f n (Q₀ z) ∈ U ∧ θ₀ (f n (Q₀ z)) = π₀ n z) →
      let χ₀ := fun n z => ((π₀ n z).1, σ (π₀ n z).2)
      (∀ n, ∀ᵐ z ∂volume.restrict V₀,
        let p := χ₀ n z
        DifferentiableAt ℝ (g₁ n) p ∧
        (∀ k, fderiv ℝ (g₁ n) p (Fcols k (π₀ n z).2) + B' k (π₀ n z) * g₁ n p -
          g₁ n p * A' (A n) k (π₀ n z) + Xend (B n) (π₀ n z) k * g₁ n p = 0)) ∧
      (∀ᵐ z ∂volume.restrict V₀, ∀ n,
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
    ρ₀ ψ₀ hρ hψ U hU hmul V₀ Q₀ hQ x g₁ A B hseq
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
  intro η r row Xend B' A' f T π₀ hMP hloc χ₀
  have hleft := decode_shifted_quaternion ρ₀ ψ₀ hρ hψ
  have hmove : ∀ n, ∀ᵐ z ∂volume.restrict V₀,
      Q₀ z ∈ U ∧ f n (Q₀ z) ∈ U ∧ χ₀ n z = χend (f n (Q₀ z)) := by
    intro n
    filter_upwards [hloc n] with z hz
    exact ⟨hz.1, hz.2.1, congrArg (fun p : ℝ × Yend => (p.1, σ p.2)) hz.2.2.symm⟩
  have hres := the_genuine_arrow_has_the_four_shifted_residuals_for_its_actual_end_columns
    S hg hmeas hν horder side c hc θ₀ hθ ρ₀ ψ₀ hρ hψ U hU Set.Subset.rfl
    hleft hmul V₀ Q₀ hQ x g₁ A B hseq f (fun _ => U) T χ₀ hMP hmove
  have hνreal : 0 < (ν : ℝ) := by exact_mod_cast hν
  have hcols := (every_shifted_end_column_has_its_actual_rank_one_value
    S hg hνreal side ψ₀ hψ c hc θ₀ hθ).2
  have hsingle : ∀ n, ∀ᵐ z ∂volume.restrict V₀,
      let p := χ₀ n z
      DifferentiableAt ℝ (g₁ n) p ∧
      (∀ k, fderiv ℝ (g₁ n) p (Fcols k (π₀ n z).2) + B' k (π₀ n z) * g₁ n p -
        g₁ n p * A' (A n) k (π₀ n z) + Xend (B n) (π₀ n z) k * g₁ n p = 0) := by
    intro n
    filter_upwards [hloc n, hres.1 n] with z hz hr
    let q := f n (Q₀ z)
    have hπ : π₀ n z = θ₀ q := hz.2.2.symm
    have hq := (hcols q hz.2.1).2
    refine ⟨hr.1, ?_⟩
    intro k
    have hdir := congrArg (fun p : ℝ × Yend => Fcols k p.2) hπ
    have hb := congrArg (B' k) hπ
    have ha := (congrArg (A' (A n) k) hπ).trans (((hq (A n) k).2 (θ₀ q) rfl).2)
    have hz' := (congrArg (fun p => Xend (B n) p k) hπ).trans (hq (B n) k).1
    exact transport_shifted_residual (fderiv ℝ (g₁ n) (χ₀ n z)) (g₁ n (χ₀ n z))
      hdir hb ha hz' (hr.2 k)
  exact ⟨hsingle, ae_all_iff.mpr hsingle⟩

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
    IsOpen U →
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
      ∀ (f : ℕ → P → P) (T : ℕ → Set P) (π₀ : ℕ → E₄ → ℝ × Y),
      (∀ n,
        let push : P → P := by classical exact U.piecewise (f n) id
        MeasurePreserving push (μ.restrict U) (μ.restrict (T n))) →
      (∀ n, ∀ᵐ z ∂volume.restrict V₀,
        Q₀ z ∈ U ∧ f n (Q₀ z) ∈ U ∧ θ₀ (f n (Q₀ z)) = π₀ n z) →
      let χ₀ := fun n z => ((π₀ n z).1, σ (π₀ n z).2)
      (∀ n, ∀ᵐ z ∂volume.restrict V₀,
        let p := χ₀ n z
        DifferentiableAt ℝ (g₁ n) p ∧
        (∀ k, fderiv ℝ (g₁ n) p (Fcols k (π₀ n z).2) + B' k (π₀ n z) * g₁ n p -
          g₁ n p * A' (A n) k (π₀ n z) + Xend (B n) (π₀ n z) k * g₁ n p = 0)) ∧
      (∀ᵐ z ∂volume.restrict V₀, ∀ n,
        let p := χ₀ n z
        DifferentiableAt ℝ (g₁ n) p ∧
        (∀ k, fderiv ℝ (g₁ n) p (Fcols k (π₀ n z).2) + B' k (π₀ n z) * g₁ n p -
          g₁ n p * A' (A n) k (π₀ n z) + Xend (B n) (π₀ n z) k * g₁ n p = 0)) := a_real_arrow_gives_the_shifted_residual_in_the_actual_end_coordinates.{u}

end KnotHolonomy.ProofExecution20261113.OriginalARealArrowGivesTheShiftedResidualInTheActualEndCoordinates
