import KnotHolonomy.ProofExecution20261113.OriginalTheSameSectionExpansionsSupplyTheThreePhysicalReads
import KnotHolonomy.ProofExecution20261113.OriginalOneAffineTensorReadingIsTheVerySameEndColumn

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
open OriginalTheSameSectionExpansionsSupplyTheThreePhysicalReads
open OriginalOneAffineTensorReadingIsTheVerySameEndColumn

namespace KnotHolonomy.ProofExecution20261113.OriginalOneOrdinaryFrameTakesThePhysicalSectionsToTheThreeActualSums

universe u

private theorem single_column_sum
    {H : Type u} [AddCommGroup H] [Module ℝ H] [TopologicalSpace H]
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) H)
    (T : H →L[ℝ] ASDAdjoint.AdjointModel)
    (w : Model 4) (F : Fin 4 → Model 4) (c : Fin 4 → ℝ)
    (hw : w = ∑ k, c k • F k) :
    T (A ![w]) = ∑ k, c k • T (A ![F k]) := by
  let D := (ContinuousMultilinearMap.ofSubsingleton ℝ (Model 4) H (0 : Fin 1)).symm A
  have he (v : Model 4) : A ![v] = D v := by
    have htuple : ![v] = (fun _ : Fin 1 => v) := by
      funext i
      exact congrArg (![v] : Fin 1 → Model 4) (Subsingleton.elim i (0 : Fin 1))
    rw [htuple]
    rfl
  simp only [he, hw, map_sum, map_smul]

private theorem scaled_column
    (D : Model 4 →L[ℝ] Model 4) (t : ℝ) (v : Model 4) :
    D (t • v) =
      t • ∑ k : Fin 4, v.ofLp k • D (S4StereographicMetric.basis k) := by
  have hrep : (∑ k : Fin 4, v.ofLp k • S4StereographicMetric.basis k) = v := by
    have h := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h
    exact h
  have hD := congrArg D hrep
  simp only [map_sum, map_smul] at hD
  rw [map_smul, hD]

theorem one_ordinary_frame_takes_the_physical_sections_to_the_three_actual_sums :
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
          let d := fun y => (mfderiv 𝓘(ℝ, X) (𝓡 4) q₀ y).comp
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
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
            ∀ M : X → Matrix (Fin 4) (Fin 4) ℝ,
              (∀ z ∈ O, ∀ j, d (α z) (t • L (basis j)) = ∑ k, M z k j • Fₖ (Q₀ z) k) →
    ∀ s : ℝ,
    ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2) (ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
      let E := fun z k => ψ₀ (SU2HilbertTrace.toMatrix
        (b₀ k ((θ (Q₀ z)).1 + s, (θ (Q₀ z)).2)))
      let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
      ∀ (Y₀ : X → Matrix2) (g₁ : X → Quaternion ℝ) (γ₀ : ∀ z, W z →L[ℂ] W z),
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
          ContDiffOn ℝ ∞ (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) O ∧
          ∀ z ∈ O, (∀ᶠ w in 𝓝 z, Y₀ w = ρ₀ (frame w (g₁ w))) ∧
            (∀ x y, frame z (x * y) = frame z x * frame z y) ∧
            ∃ C₁ : Fin 4 → Quaternion ℝ,
              (∀ x j, fderiv ℝ (fun w => frame w x) z (basis j) =
                frame z x * C₁ j - C₁ j * frame z x) ∧
              ∀ A B : ASDAdjoint.CovariantTensor S.bundle 1, ∀ j : Fin 4,
                let v := t • L (basis j)
                let r₀ := ∑ l : Fin 4, v.ofLp l • r l (α z)
                let X₀ := (continuousMultilinearCurryFin1 ℝ X V).symm
                  (anchoredHomRead V p A (α z)) (fun _ => v)
                let Z₀ := (continuousMultilinearCurryFin1 ℝ X V).symm
                  (anchoredHomRead V p B (α z)) (fun _ => v)
                ρ₀ (C₁ j + ∑ k, M z k j • frame z (E z k)) = matrixRead r₀ ∧
                ρ₀ (C₁ j + ∑ k, M z k j • frame z (E z k + col A (Q₀ z) k)) =
                  matrixRead (X₀ + r₀) ∧
                ρ₀ (∑ k, M z k j • frame z (col B (Q₀ z) k)) = matrixRead Z₀ := by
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
  intro Bundle₀ coeff D₀ V I C χ ctr valid basis p R i q₀ Ω hvalid r hconn d triv
    t ht L O α Q₀ hΩ hO hmap obsA b W Z M hcols s ρ₀ ψ₀ hρ hψ E op
    Y₀ g₁ γ₀ hg hY readQ col
  have hdomain (z : X) (hz : z ∈ O) :
      α z ∈ AdjointTensorChartReadout.chartDomain Bundle₀ J p :=
    hvalid (Metric.ball_subset_closedBall (hΩ ⟨z, hz, rfl⟩))
  have htarget : α '' O ⊆ (χ p).target := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hdomain z hz).1
  let Pscale : X ≃L[ℝ] X :=
    L.trans (LinearEquiv.smulOfNeZero ℝ X t ht.ne').toContinuousLinearEquiv
  have hscale : ∀ a j, (Pscale (basis j)).ofLp a = t * (L (basis j)).ofLp a :=
    fun _ _ => rfl
  have hframe : ∀ z ∈ O, ∃ B : W z ≃ₗᵢ[ℂ] SU2Model,
      ∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b z γ) (B x) = B (Z z γ x) := by
    intro z hz
    let q := Q₀ z
    have hq : q ∈ (triv p).baseSet := (hdomain z hz).2
    let B := J.unitaryFrame p q hq
    refine ⟨B, ?_⟩
    intro γ v
    change ASDAdjoint.AdjointFiber.toEnd SU2Model
      ((triv p).continuousLinearMapAt ℝ q (γ q)) (B v) =
        B (ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) (γ q) v)
    have hact (w : SU2Model) :
        ASDAdjoint.AdjointFiber.toEnd SU2Model
          ((triv p).continuousLinearEquivAt ℝ q hq (γ q)) w =
        B (ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) (γ q) (B.symm w)) :=
      congrArg (fun T : SU2Model →L[ℂ] SU2Model => T w)
        (J.frame_conjugation p q hq (γ q))
    rw [(triv p).continuousLinearMapAt_apply_of_mem ℝ hq]
    have hv := hact (B v)
    rw [B.symm_apply_apply] at hv
    exact hv
  obtain ⟨frame, hsmooth, hpoint⟩ :=
    the_same_section_expansions_supply_the_three_physical_reads
      S hν e c hc θ hθ hGeom i R hvalid r hconn q₀ rfl Pscale O hΩ htarget hO
      M hmap hcols hframe s ρ₀ ψ₀ hρ hψ Y₀ g₁ γ₀ hg hY
  refine ⟨frame, hsmooth, ?_⟩
  intro z hz
  obtain ⟨hevent, hmul, C₁, hd, hrows⟩ := hpoint z hz
  refine ⟨hevent, hmul, C₁, hd, ?_⟩
  intro A B j v r₀ X₀ Z₀
  let w : Model 4 := d (α z) v
  have hw : w = t • ∑ k : Fin 4, (L (basis j)).ofLp k • d (α z) (basis k) :=
    scaled_column (d (α z)) t (L (basis j))
  have hwcols : w = ∑ k, M z k j • Fₖ (Q₀ z) k := hcols z hz j
  let sections := fun (H : ASDAdjoint.CovariantTensor S.bundle 1) (k : Fin 4) =>
    (fun q => H q ![Fₖ q k] : Γ)
  have hread (H : ASDAdjoint.CovariantTensor S.bundle 1) :
      (continuousMultilinearCurryFin1 ℝ X V).symm
        (anchoredHomRead V p H (α z)) (fun _ => v) =
        ∑ k, M z k j • b z (sections H k) := by
    let δ : Γ := fun q => H q ![w]
    have hphysical :
        (continuousMultilinearCurryFin1 ℝ X V).symm
          (anchoredHomRead V p H (α z)) (fun _ => v) = b z δ :=
      (one_affine_tensor_reading_is_the_very_same_end_column
        S i q₀ rfl Pscale L t hscale z (hdomain z hz) (hdomain z hz).1 j w hw).2 H δ rfl
    refine hphysical.trans ?_
    exact single_column_sum (H (Q₀ z))
      ((triv p).continuousLinearMapAt ℝ (Q₀ z)) w (Fₖ (Q₀ z)) (fun k => M z k j) hwcols
  have hA : X₀ = ∑ k, M z k j • b z (sections A k) := hread A
  have hB : Z₀ = ∑ k, M z k j • b z (sections B k) := hread B
  rw [hA, hB]
  exact hrows (sections A) (sections B) j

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
          let d := fun y => (mfderiv 𝓘(ℝ, X) (𝓡 4) q₀ y).comp
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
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
            ∀ M : X → Matrix (Fin 4) (Fin 4) ℝ,
              (∀ z ∈ O, ∀ j, d (α z) (t • L (basis j)) = ∑ k, M z k j • Fₖ (Q₀ z) k) →
    ∀ s : ℝ,
    ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2) (ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
      let E := fun z k => ψ₀ (SU2HilbertTrace.toMatrix
        (b₀ k ((θ (Q₀ z)).1 + s, (θ (Q₀ z)).2)))
      let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
      ∀ (Y₀ : X → Matrix2) (g₁ : X → Quaternion ℝ) (γ₀ : ∀ z, W z →L[ℂ] W z),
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
          ContDiffOn ℝ ∞ (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) O ∧
          ∀ z ∈ O, (∀ᶠ w in 𝓝 z, Y₀ w = ρ₀ (frame w (g₁ w))) ∧
            (∀ x y, frame z (x * y) = frame z x * frame z y) ∧
            ∃ C₁ : Fin 4 → Quaternion ℝ,
              (∀ x j, fderiv ℝ (fun w => frame w x) z (basis j) =
                frame z x * C₁ j - C₁ j * frame z x) ∧
              ∀ A B : ASDAdjoint.CovariantTensor S.bundle 1, ∀ j : Fin 4,
                let v := t • L (basis j)
                let r₀ := ∑ l : Fin 4, v.ofLp l • r l (α z)
                let X₀ := (continuousMultilinearCurryFin1 ℝ X V).symm
                  (anchoredHomRead V p A (α z)) (fun _ => v)
                let Z₀ := (continuousMultilinearCurryFin1 ℝ X V).symm
                  (anchoredHomRead V p B (α z)) (fun _ => v)
                ρ₀ (C₁ j + ∑ k, M z k j • frame z (E z k)) = matrixRead r₀ ∧
                ρ₀ (C₁ j + ∑ k, M z k j • frame z (E z k + col A (Q₀ z) k)) =
                  matrixRead (X₀ + r₀) ∧
                ρ₀ (∑ k, M z k j • frame z (col B (Q₀ z) k)) = matrixRead Z₀ := one_ordinary_frame_takes_the_physical_sections_to_the_three_actual_sums.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneOrdinaryFrameTakesThePhysicalSectionsToTheThreeActualSums
