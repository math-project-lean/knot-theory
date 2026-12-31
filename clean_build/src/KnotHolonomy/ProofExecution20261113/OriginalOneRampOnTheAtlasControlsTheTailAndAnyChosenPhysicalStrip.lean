import KnotHolonomy.ProofExecution20261113.OriginalTheSameHighReadIsTheNormalizedShiftedClockRamp
import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalEquationReadsTheNormalizedLateRamp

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
open OriginalASDEndHigherGraphAndPhysicalDecay
open OriginalTheSameHighReadIsTheNormalizedShiftedClockRamp
open OriginalTheSamePhysicalEquationReadsTheNormalizedLateRamp

namespace KnotHolonomy.ProofExecution20261113.OriginalOneRampOnTheAtlasControlsTheTailAndAnyChosenPhysicalStrip

universe u

theorem one_ramp_on_the_atlas_controls_the_tail_and_any_chosen_physical_strip :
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
    let gmet := S.metricData.metric
    let μ := S.measure
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let M := Completion.Ambient disk
    let proj := fun i : I => Sum.elim (fun a : P => fun y : X => ((χ a).symm y).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let Phys := fun (a : S.Configuration) (A : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E J S.atlas gmet μ S.reference.val.val S.nativeAdjoint
        1 (S.order - 1) (fun _ => 1) a A
    let h := fun p : P => actualCompletedHeight disk p.val
    let U := fun e => nativeEndRegion G e
    let R' := fun e => originalActualAdjointEndCoefficientLinear E e
    S.GeometryConditions → Measured S → 0 < ν → S.order = 4 →
    ∀ c : ∀ e, NativeEndCylinder Knot e ≃ₜ ↥(U e),
    (∀ e, ActualUncutEndRead S e (c e)) →
    ∀ θ : ∀ e, P → ℝ × EndBase Knot e,
    (∀ e x, θ e (c e x).val = endTimeProduct Knot e x) →
    let σ := fun (e : Bool) (y : EndBase Knot e) =>
      stereographic' 3 (ASDGeometry.endKnot (K := Knot) e (1 : Circle)) y.val
    let χend := fun (e : Bool) (p : P) => ((θ e p).1, σ e (θ e p).2)
    ∀ (aBase : ℕ) (N Φ : ℕ → ℕ), (∀ i, aBase ≤ Φ i) →
    (∀ n, n + (n+1) + 12 + (n+1)^6 ≤ N n) →
    ∀ (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p)
      (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
    ∀ (ε : Bool → ℝ) (g' : Bool → ℕ × ℕ → Model 4 → Quaternion ℝ)
      (J₀ : Model 4 ≃L[ℝ] (ℝ × Model 3)),
    let w := fun (e : Bool) (i : ℕ) (p : P) =>
      ε e • g' e (aBase, Φ i) (J₀.symm (χend e p))
    let L := fun n : ℕ => n + 1
    let j₀ := fun n => N n - L n - 3
    let θcut := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
    let q := fun n (t : ℝ) =>
      (∑ k ∈ Finset.range (L n), θcut (t - ((j₀ n : ℝ) + (k : ℝ)) + 3)) / (L n : ℝ)
    let Y := fun (e : Bool) (i : ℕ) (p : P) =>
      let t := q (Φ i) (χend e p).1
      let v := (1 - t) • w e i p + t • (1 : Quaternion ℝ)
      ‖v‖⁻¹ • v
    let Fits := fun (e : Bool) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (δ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (R' e p (δ p)) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (δ p) v)
    (∀ e i, ∀ p ∈ U e, (aBase : ℝ) + 1 ≤ h p →
      ∀ F, Fits e p F → ∀ s, op (ρ₀ (Y e i p)) (F s) = F (g i p s)) →
    ∀ ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ,
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    ∀ x : ℕ → S.Configuration,
      (∀ j, ∀ p₀ : M, ∃ (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V)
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
            ∀ s, op (Y z) (F s) = F (g j p s)) →
    (∀ j : ℕ, ∀ p : P, (aBase : ℝ) + 1 ≤ h p → (p ∈ U true ∨ p ∈ U false) →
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
                ∀ s, op (Y z) (F s) = F (g j q s)) ∧
            0 ∈ O) →
    (∀ e, ∀ p ∈ U e, ∃ F, Fits e p F ∧ ∀ s, F s = ASDReference.endCoefficient E e p s) ∧
      (∀ i : ℕ,
        let j₀ := N (Φ i) - L (Φ i) - 3
        let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
        let q := fun s : ℝ =>
          (∑ l ∈ Finset.range (L (Φ i)), θ (s - ((j₀ : ℝ) + (l : ℝ)) + 3)) / (L (Φ i) : ℝ)
        let h := fun p : P => actualCompletedHeight disk p.val
        let c := (N (Φ i) : ℝ) - 29 / 8
        ∀ p : P, c < h p →
          ∃ (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) (w : Quaternion ℝ) (Y : Matrix2),
            let v := (1 - q (h p)) • w + q (h p) • (1 : Quaternion ℝ)
            let y := ‖v‖⁻¹ • v
            (∀ s, F (g i p s) = op Y (F s)) ∧
            Y 0 0 = ⟨y.re, y.imI⟩ ∧ Y 0 1 = ⟨y.imJ, y.imK⟩ ∧
            Y 1 0 = -star (Y 0 1) ∧ Y 1 1 = star (Y 0 0)) ∧
      ∀ (side : Bool) (ι t₀ : ℕ → ℕ), (∀ n, aBase + 2 ≤ t₀ n) →
      (∀ n, 3 ≤ t₀ n) →
      ∀ (A Zcost : ℕ → ASDAdjoint.CovariantTensor E 1),
      (∀ n, ∃ u : S.Gauge, (∀ p, u.val.1.map p = g (ι n) p) ∧
      (∃ a b' : S.Configuration, weakArrow S u a b' ∧ Phys a (A (Φ (ι n))) ∧ Phys b' (Zcost n))) →
    let Y := EndBase Knot side
    let F := ℝ × Model 3
    let Fcols : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) (σ side) y
          (patchedConeFrame (ASDGeometry.endKnot (K := Knot) side) (ν : ℝ) 1 y k)))
    let C₀ := S.boundary side
    let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := Knot) side) (ν : ℝ) 1 y
    let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) C₀.val C₀.property.1 p.2 (v₀ p.2 j)))
    let s := fun n => ((t₀ n - 3 : ℕ) : ℝ)
    let W := {u : P | u ∈ U side ∧ 5/2 < actualCompletedHeight disk u.val ∧
      actualCompletedHeight disk u.val < 129/32}
    let π₀ := fun n (p : P) => ((θ side p).1 + s n, (θ side p).2)
    let g₁ := fun n => g' side (aBase, Φ (ι n))
    let Q₁ := fun n => q (Φ (ι n))
    let V₁ := fun n (p : F) =>
      (1 - Q₁ n p.1) • (ε side • g₁ n (J₀.symm p)) + Q₁ n p.1 • (1 : Quaternion ℝ)
    let G₁ := fun n p => ‖V₁ n p‖⁻¹ • V₁ n p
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
    let χ₀ := fun n z => ((π₀ n z).1, σ side (π₀ n z).2)
    (∀ n, ∀ᵐ z ∂μ, z ∈ W →
      let p := χ₀ n z
      DifferentiableAt ℝ (G₁ n) p ∧
      (∀ k, fderiv ℝ (G₁ n) p (Fcols k (π₀ n z).2) + B' k (π₀ n z) * G₁ n p -
        G₁ n p * A' (A (Φ (ι n))) k (π₀ n z) + Xend (Zcost n) (π₀ n z) k * G₁ n p = 0)) ∧
    (∀ᵐ z ∂μ, z ∈ W → ∀ n,
      let p := χ₀ n z
      DifferentiableAt ℝ (G₁ n) p ∧
      (∀ k, fderiv ℝ (G₁ n) p (Fcols k (π₀ n z).2) + B' k (π₀ n z) * G₁ n p -
        G₁ n p * A' (A (Φ (ι n))) k (π₀ n z) + Xend (Zcost n) (π₀ n z) k * G₁ n p = 0)) := by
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
  intro gmet μ ctr M proj valid₀ Phys h U R' hg hmeas hν horder
    c hc θ hθ σ χend aBase N Φ hΦ hN g ρ₀ hρ ε g' J₀ w L j₀ θcut q Y Fits hread
    ψ₀ hψ x hatlas hord
  have hreal : 0 < (ν : ℝ) := by exact_mod_cast hν
  obtain ⟨frames, tail, land⟩ :=
    the_same_high_read_is_the_normalized_shifted_clock_ramp
      S hg hreal c hc θ hθ aBase N Φ hΦ hN g ρ₀ hρ ε g' J₀ hread
  refine ⟨frames, tail, ?_⟩
  intro side ι t₀ ht ht₃ A Zcost hseq
  refine the_same_physical_equation_reads_the_normalized_late_ramp
    S hg hmeas hν horder side (c side) (hc side) (θ side) (hθ side)
    ρ₀ ψ₀ hρ hψ t₀ ht₃ x aBase (Φ ∘ ι) J₀ (g' side) q (ε side) A Zcost ?_
  intro n
  obtain ⟨u, hu, hw⟩ := hseq n
  refine ⟨u, ?_, hw, ?_, ?_⟩
  · intro p₀
    obtain ⟨i, R, rows, L₀, t, α, Z, O, B, hi, hk, he, hs, hr, ho, hb, ht', hα,
      hball, hstrong, hsu, hframe⟩ := hatlas (ι n) p₀
    refine ⟨i, R, rows, L₀, t, α, Z, O, B, hi, hk, he, hs, hr, ho, hb, ht', hα,
      hball, hstrong, hsu, ?_⟩
    intro z hz p hp F hF v
    rw [hu p]
    exact hframe z hz p hp F hF v
  · intro p hp F hF v
    obtain ⟨hU, hlo, hhi⟩ := hp
    rw [hu p]
    exact land side ι t₀ ht n p hU hlo hhi F hF v
  · intro p hp
    obtain ⟨hU, hlo, _⟩ := hp
    have hhigh : (aBase : ℝ) + 1 ≤ h p := by
      have ht' : (aBase : ℝ) + 2 ≤ (t₀ n : ℝ) := by exact_mod_cast ht n
      change (t₀ n : ℝ) - 1 < h p at hlo
      linarith only [ht', hlo]
    have he : p ∈ U true ∨ p ∈ U false := by
      cases side
      · exact Or.inr hU
      · exact Or.inl hU
    obtain ⟨R, rows, L₀, t, α, O, B, hr, ho, hb, ht', hα, hball, hstrong,
      hsu, hframe, hzero⟩ := hord (ι n) p hhigh he
    refine ⟨R, rows, L₀, t, α, O, B, hr, ho, hb, ht', hα, hball, hstrong,
      hsu, ?_, hzero⟩
    intro z hz a ha F hF v
    rw [hu a]
    exact hframe z hz a ha F hF v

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
    let gmet := S.metricData.metric
    let μ := S.measure
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let M := Completion.Ambient disk
    let proj := fun i : I => Sum.elim (fun a : P => fun y : X => ((χ a).symm y).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let Phys := fun (a : S.Configuration) (A : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E J S.atlas gmet μ S.reference.val.val S.nativeAdjoint
        1 (S.order - 1) (fun _ => 1) a A
    let h := fun p : P => actualCompletedHeight disk p.val
    let U := fun e => nativeEndRegion G e
    let R' := fun e => originalActualAdjointEndCoefficientLinear E e
    S.GeometryConditions → Measured S → 0 < ν → S.order = 4 →
    ∀ c : ∀ e, NativeEndCylinder Knot e ≃ₜ ↥(U e),
    (∀ e, ActualUncutEndRead S e (c e)) →
    ∀ θ : ∀ e, P → ℝ × EndBase Knot e,
    (∀ e x, θ e (c e x).val = endTimeProduct Knot e x) →
    let σ := fun (e : Bool) (y : EndBase Knot e) =>
      stereographic' 3 (ASDGeometry.endKnot (K := Knot) e (1 : Circle)) y.val
    let χend := fun (e : Bool) (p : P) => ((θ e p).1, σ e (θ e p).2)
    ∀ (aBase : ℕ) (N Φ : ℕ → ℕ), (∀ i, aBase ≤ Φ i) →
    (∀ n, n + (n+1) + 12 + (n+1)^6 ≤ N n) →
    ∀ (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p)
      (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
    ∀ (ε : Bool → ℝ) (g' : Bool → ℕ × ℕ → Model 4 → Quaternion ℝ)
      (J₀ : Model 4 ≃L[ℝ] (ℝ × Model 3)),
    let w := fun (e : Bool) (i : ℕ) (p : P) =>
      ε e • g' e (aBase, Φ i) (J₀.symm (χend e p))
    let L := fun n : ℕ => n + 1
    let j₀ := fun n => N n - L n - 3
    let θcut := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
    let q := fun n (t : ℝ) =>
      (∑ k ∈ Finset.range (L n), θcut (t - ((j₀ n : ℝ) + (k : ℝ)) + 3)) / (L n : ℝ)
    let Y := fun (e : Bool) (i : ℕ) (p : P) =>
      let t := q (Φ i) (χend e p).1
      let v := (1 - t) • w e i p + t • (1 : Quaternion ℝ)
      ‖v‖⁻¹ • v
    let Fits := fun (e : Bool) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (δ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (R' e p (δ p)) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (δ p) v)
    (∀ e i, ∀ p ∈ U e, (aBase : ℝ) + 1 ≤ h p →
      ∀ F, Fits e p F → ∀ s, op (ρ₀ (Y e i p)) (F s) = F (g i p s)) →
    ∀ ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ,
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    ∀ x : ℕ → S.Configuration,
      (∀ j, ∀ p₀ : M, ∃ (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V)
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
            ∀ s, op (Y z) (F s) = F (g j p s)) →
    (∀ j : ℕ, ∀ p : P, (aBase : ℝ) + 1 ≤ h p → (p ∈ U true ∨ p ∈ U false) →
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
                ∀ s, op (Y z) (F s) = F (g j q s)) ∧
            0 ∈ O) →
    (∀ e, ∀ p ∈ U e, ∃ F, Fits e p F ∧ ∀ s, F s = ASDReference.endCoefficient E e p s) ∧
      (∀ i : ℕ,
        let j₀ := N (Φ i) - L (Φ i) - 3
        let θ := fun s : ℝ => tailCutoff (25 / 2) (4 * s)
        let q := fun s : ℝ =>
          (∑ l ∈ Finset.range (L (Φ i)), θ (s - ((j₀ : ℝ) + (l : ℝ)) + 3)) / (L (Φ i) : ℝ)
        let h := fun p : P => actualCompletedHeight disk p.val
        let c := (N (Φ i) : ℝ) - 29 / 8
        ∀ p : P, c < h p →
          ∃ (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) (w : Quaternion ℝ) (Y : Matrix2),
            let v := (1 - q (h p)) • w + q (h p) • (1 : Quaternion ℝ)
            let y := ‖v‖⁻¹ • v
            (∀ s, F (g i p s) = op Y (F s)) ∧
            Y 0 0 = ⟨y.re, y.imI⟩ ∧ Y 0 1 = ⟨y.imJ, y.imK⟩ ∧
            Y 1 0 = -star (Y 0 1) ∧ Y 1 1 = star (Y 0 0)) ∧
      ∀ (side : Bool) (ι t₀ : ℕ → ℕ), (∀ n, aBase + 2 ≤ t₀ n) →
      (∀ n, 3 ≤ t₀ n) →
      ∀ (A Zcost : ℕ → ASDAdjoint.CovariantTensor E 1),
      (∀ n, ∃ u : S.Gauge, (∀ p, u.val.1.map p = g (ι n) p) ∧
      (∃ a b' : S.Configuration, weakArrow S u a b' ∧ Phys a (A (Φ (ι n))) ∧ Phys b' (Zcost n))) →
    let Y := EndBase Knot side
    let F := ℝ × Model 3
    let Fcols : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) (σ side) y
          (patchedConeFrame (ASDGeometry.endKnot (K := Knot) side) (ν : ℝ) 1 y k)))
    let C₀ := S.boundary side
    let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := Knot) side) (ν : ℝ) 1 y
    let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) C₀.val C₀.property.1 p.2 (v₀ p.2 j)))
    let s := fun n => ((t₀ n - 3 : ℕ) : ℝ)
    let W := {u : P | u ∈ U side ∧ 5/2 < actualCompletedHeight disk u.val ∧
      actualCompletedHeight disk u.val < 129/32}
    let π₀ := fun n (p : P) => ((θ side p).1 + s n, (θ side p).2)
    let g₁ := fun n => g' side (aBase, Φ (ι n))
    let Q₁ := fun n => q (Φ (ι n))
    let V₁ := fun n (p : F) =>
      (1 - Q₁ n p.1) • (ε side • g₁ n (J₀.symm p)) + Q₁ n p.1 • (1 : Quaternion ℝ)
    let G₁ := fun n p => ‖V₁ n p‖⁻¹ • V₁ n p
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
    let χ₀ := fun n z => ((π₀ n z).1, σ side (π₀ n z).2)
    (∀ n, ∀ᵐ z ∂μ, z ∈ W →
      let p := χ₀ n z
      DifferentiableAt ℝ (G₁ n) p ∧
      (∀ k, fderiv ℝ (G₁ n) p (Fcols k (π₀ n z).2) + B' k (π₀ n z) * G₁ n p -
        G₁ n p * A' (A (Φ (ι n))) k (π₀ n z) + Xend (Zcost n) (π₀ n z) k * G₁ n p = 0)) ∧
    (∀ᵐ z ∂μ, z ∈ W → ∀ n,
      let p := χ₀ n z
      DifferentiableAt ℝ (G₁ n) p ∧
      (∀ k, fderiv ℝ (G₁ n) p (Fcols k (π₀ n z).2) + B' k (π₀ n z) * G₁ n p -
        G₁ n p * A' (A (Φ (ι n))) k (π₀ n z) + Xend (Zcost n) (π₀ n z) k * G₁ n p = 0)) := one_ramp_on_the_atlas_controls_the_tail_and_any_chosen_physical_strip.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneRampOnTheAtlasControlsTheTailAndAnyChosenPhysicalStrip
