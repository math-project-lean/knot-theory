import KnotHolonomy.ProofExecution20261113.OriginalTheSameAffineSectionGermReturnsTheActualFourMatrixCommutators
import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothEndSectionGivesTheFourActualDerivativeWitnesses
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
open TheOrderedQuaternionEntriesRecoverTheOriginalSpecialUnitaryGroupAndItsLieAlgebra
open OriginalTheSameAffineSectionGermReturnsTheActualFourMatrixCommutators
open OriginalOneSmoothEndSectionGivesTheFourActualDerivativeWitnesses

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameEndGermAndTheSameAffineGermGiveBothCommutators

universe u

/-- Both kinds of coefficients land in the Lie algebra.  The same inverse
on that algebra therefore recovers the reference matrices in both charts. -/
private theorem recover_reference_matrices
    (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2) (ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ)
    (hρ : ∀ q : Quaternion ℝ,
      ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0))
    (hψ : ∀ A : Matrix2, ψ₀ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) :
    (∀ h : SU2HilbertTrace.HilbertSU2,
      ρ₀ (ψ₀ (SU2HilbertTrace.toMatrix h)) = SU2HilbertTrace.toMatrix h) ∧
    (∀ v : ASDAdjoint.AdjointModel,
      ρ₀ (ψ₀ (matrixRead v)) = matrixRead v) := by
  let _ : LieRing Matrix2 := LieRing.ofAssociativeRing
  obtain ⟨_, _, _, _, _, _, _, lie, _⟩ :=
    the_ordered_quaternion_entries_are_faithful_multiplicative_and_recover_both_original_matrix_carriers
      ρ₀ ψ₀ hρ hψ
  constructor
  · intro h
    have hm : SU2HilbertTrace.toMatrix h ∈ su2 := (SU2HilbertTrace.toActual h).property
    exact (lie _ hm).1
  · intro v
    exact (lie (matrixRead v) (AdjointModelIdentification.modelMatrix_mem_su2 v)).1

/-- Transport the end sum term by term, keeping the column of the Jacobian
fixed while converting the Hilbert model to the actual matrix readout. -/
private theorem end_column
    (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2) (ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ)
    (recover : ∀ h : SU2HilbertTrace.HilbertSU2,
      ρ₀ (ψ₀ (SU2HilbertTrace.toMatrix h)) = SU2HilbertTrace.toMatrix h)
    (L : Fin 4 → ℝ) (H : Fin 4 → SU2HilbertTrace.HilbertSU2)
    (v w : ASDAdjoint.AdjointModel) :
    let m := fun a : ASDAdjoint.AdjointModel =>
      SU2HilbertTrace.toMatrix (AdjointModelIdentification.modelIdentification.val a)
    let A := fun k => SU2HilbertTrace.toMatrix (H k)
    m w = ∑ k, L k • (A k * m v - m v * A k) →
    matrixRead w = ∑ k, L k •
      (ρ₀ (ψ₀ (A k)) * matrixRead v - matrixRead v * ρ₀ (ψ₀ (A k))) := by
  intro m A hw
  have hm (x : ASDAdjoint.AdjointModel) : m x = matrixRead x :=
    AdjointModelIdentification.modelIdentification_full_value x
  calc
    matrixRead w = m w := (hm w).symm
    _ = ∑ k, L k • (A k * m v - m v * A k) := hw
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro k _
      have hA : ρ₀ (ψ₀ (A k)) = A k := recover (H k)
      rw [hm v, hA]

/-- On the affine side the direction has already been applied to the
derivative.  Recovery changes just the coefficient of the commutator. -/
private theorem affine_column
    (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2) (ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ)
    (recover : ∀ v : ASDAdjoint.AdjointModel,
      ρ₀ (ψ₀ (matrixRead v)) = matrixRead v)
    (r v w p : ASDAdjoint.AdjointModel)
    (h : matrixRead p = matrixRead w -
      (matrixRead r * matrixRead v - matrixRead v * matrixRead r)) :
    matrixRead p = matrixRead w -
      (ρ₀ (ψ₀ (matrixRead r)) * matrixRead v - matrixRead v * ρ₀ (ψ₀ (matrixRead r))) := by
  rw [recover r]
  exact h

theorem the_same_end_germ_and_the_same_affine_germ_give_both_commutators :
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
            α '' O ⊆ Ω → α '' O ⊆ D →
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
      (∀ z ∈ O, ∃ A B : W z ≃ₗᵢ[ℂ] SU2Model,
        (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a z γ) (A x) = A (Z z γ x)) ∧
        (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b z γ) (B x) = B (Z z γ x))) ∧
      (∀ z ∈ O, ∀ v : V, ∃ γ : Γ,
        (∀ᶠ y in 𝓝 z, a y γ = v) ∧
        ContDiffAt ℝ ∞ (fun y => b y γ) z ∧
        ∀ i : Fin 4, ∃ δ : Γ,
          matrixRead (a z δ) =
            ∑ k, M z k i • (ρ₀ (E z k) * matrixRead v - matrixRead v * ρ₀ (E z k)) ∧
          matrixRead (fderiv ℝ (fun y => b y γ) z (basis i)) =
            matrixRead (b z δ) -
              (ρ₀ (B z i) * matrixRead (b z γ) - matrixRead (b z γ) * ρ₀ (B z i))) := by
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
    Pscale O α hΩ hD Rc Q₀ a b W Z M hmap hcols hframe s ρ₀ ψ₀ hρ hψ B E
  -- Continuity on the actual image is needed before pulling back the
  -- constant germ from the end.  It follows from the affine chart law.
  have hAffine :=
    the_same_affine_section_germ_returns_the_actual_four_matrix_commutators
      S i R hvalid r hconn q₀ hq Pscale O hΩ hD
  have hQ : ∀ z ∈ O, ContinuousAt Q₀ z := fun z hz => (hAffine z hz).1
  let dir := fun (z : X) (j : Fin 4) => d (α z) (Pscale (basis j))
  have hEnd :=
    one_smooth_end_section_gives_the_four_actual_derivative_witnesses
      S hν e c hc θ hθ hGeom O Q₀ M dir hmap hQ hcols
  constructor
  · intro z hz
    obtain ⟨A, _, hA⟩ := (hEnd z hz).2.1
    obtain ⟨B', hB⟩ := hframe z hz
    exact ⟨A, B', hA, hB⟩
  · intro z hz v
    obtain ⟨γ, hγ, hgerm, hδ⟩ := (hEnd z hz).2.2 v
    obtain ⟨hsmooth, hdiff⟩ := (hAffine z hz).2 γ hγ
    refine ⟨γ, hgerm, hsmooth, ?_⟩
    intro j
    -- The derivative witness for the end chart is a section, so its
    -- prescribed value can also be used by the affine chart at Q₀ z.
    obtain ⟨δ, hvalue, hshift⟩ := hδ j
    have hrow := hdiff j δ hvalue
    obtain ⟨hend, haff⟩ := recover_reference_matrices ρ₀ ψ₀ hρ hψ
    refine ⟨δ, ?_, ?_⟩
    · let H := fun k => b₀ k ((θ (Q₀ z)).1 + s, (θ (Q₀ z)).2)
      exact end_column ρ₀ ψ₀ hend (fun k => M z k j) H v (a z δ) (hshift s)
    · exact affine_column ρ₀ ψ₀ haff (Rc j z) (b z γ) (b z δ)
        (fderiv ℝ (fun y => b y γ) z (basis j)) hrow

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
            α '' O ⊆ Ω → α '' O ⊆ D →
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
      (∀ z ∈ O, ∃ A B : W z ≃ₗᵢ[ℂ] SU2Model,
        (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a z γ) (A x) = A (Z z γ x)) ∧
        (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b z γ) (B x) = B (Z z γ x))) ∧
      (∀ z ∈ O, ∀ v : V, ∃ γ : Γ,
        (∀ᶠ y in 𝓝 z, a y γ = v) ∧
        ContDiffAt ℝ ∞ (fun y => b y γ) z ∧
        ∀ i : Fin 4, ∃ δ : Γ,
          matrixRead (a z δ) =
            ∑ k, M z k i • (ρ₀ (E z k) * matrixRead v - matrixRead v * ρ₀ (E z k)) ∧
          matrixRead (fderiv ℝ (fun y => b y γ) z (basis i)) =
            matrixRead (b z δ) -
              (ρ₀ (B z i) * matrixRead (b z γ) - matrixRead (b z γ) * ρ₀ (B z i))) := the_same_end_germ_and_the_same_affine_germ_give_both_commutators.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameEndGermAndTheSameAffineGermGiveBothCommutators
