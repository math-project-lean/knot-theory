import KnotHolonomy.ProofExecution20261113.OriginalOneEndAndAffineFrameGivesTheActualTwoConnectionLaws
import KnotHolonomy.ProofExecution20261113.OriginalTheActualQuaternionReadTakesTheSameWeakJetAndItsBracketToEveryInnerOpenSet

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

open OriginalOneEndAndAffineFrameGivesTheActualTwoConnectionLaws
open OriginalTheActualQuaternionReadTakesTheSameWeakJetAndItsBracketToEveryInnerOpenSet

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameMovingFrameReadsTheGaugeAndAllThreeAffineSums

universe u

-- The operator identity is tested on the entire second fibre, using exactly
-- the two fixed isometries in the transport law.
private theorem identify_gauge
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H ≃ₗᵢ[ℂ] SU2Model)
    (op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model))
    (T : Matrix2 →L[ℝ] Matrix2) (L Y : Matrix2) (γ : H →L[ℂ] H)
    (hA : ∀ x, op L (A x) = A (γ x))
    (hB : ∀ x, op Y (B x) = B (γ x))
    (hT : ∀ x, op (T L) (B x) = B (A.symm (op L (A x)))) :
    Y = T L := by
  apply op.injective
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := B.surjective v
  change op Y (B x) = op (T L) (B x)
  rw [hB x, hT x, hA x, A.symm_apply_apply]

-- Cancel the reference row before reading the difference in matrices.
private theorem cancel_reference
    (F : Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
    (m : Fin 4 → ℝ) (E Z : Fin 4 → Quaternion ℝ) (C B R : Quaternion ℝ)
    (hbase : C + (∑ k, m k • F (E k)) = B)
    (hshift : C + (∑ k, m k • F (E k + Z k)) = B + R) :
    (∑ k, m k • F (Z k)) = R := by
  have hsplit :
      (∑ k, m k • F (E k + Z k)) =
        (∑ k, m k • F (E k)) + (∑ k, m k • F (Z k)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_add, smul_add]
  rw [hsplit, ← add_assoc, hbase] at hshift
  exact add_left_cancel hshift

theorem the_same_moving_frame_reads_the_gauge_and_all_three_affine_sums :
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
      let E := fun z k => ψ₀ (SU2HilbertTrace.toMatrix
        (b₀ k ((θ (Q₀ z)).1 + s, (θ (Q₀ z)).2)))
      let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
      ∀ (Y₀ : X → Matrix2) (g₁ : X → Quaternion ℝ) (γ₀ : ∀ z, W z →L[ℂ] W z),
        (∀ z ∈ O, ∀ A : W z ≃ₗᵢ[ℂ] SU2Model,
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a z γ) (A x) = A (Z z γ x)) →
          ∀ x, op (ρ₀ (g₁ z)) (A x) = A (γ₀ z x)) →
        (∀ z ∈ O, ∀ A : W z ≃ₗᵢ[ℂ] SU2Model,
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b z γ) (A x) = A (Z z γ x)) →
          ∀ x, op (Y₀ z) (A x) = A (γ₀ z x)) →
        let readQ := fun v : V => ψ₀ (matrixRead v)
        ∃ (σ : X → V ≃ₗᵢ[ℝ] V) (frame : X → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ),
          (∀ z ∈ O, ∀ γ, b z γ = σ z (a z γ)) ∧
          ContDiffOn ℝ ∞ (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) O ∧
          ∀ z ∈ O, (∀ᶠ w in 𝓝 z, Y₀ w = ρ₀ (frame w (g₁ w))) ∧
            (∀ x y, frame z (x * y) = frame z x * frame z y) ∧
            ∃ C₁ : Fin 4 → Quaternion ℝ,
              (∀ x j, fderiv ℝ (fun w => frame w x) z (basis j) =
                frame z x * C₁ j - C₁ j * frame z x) ∧
              ∀ X₁ Z₁ : Fin 4 → V, ∀ j : Fin 4,
                let L := fun v : Fin 4 → V => ∑ k, M z k j • σ z (v k)
                ρ₀ (C₁ j + ∑ k, M z k j • frame z (E z k)) = matrixRead (Rc j z) ∧
                ρ₀ (C₁ j + ∑ k, M z k j • frame z (E z k + readQ (X₁ k))) =
                  matrixRead (L X₁ + Rc j z) ∧
                ρ₀ (∑ k, M z k j • frame z (readQ (Z₁ k))) = matrixRead (L Z₁) := by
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
  intro Bundle₀ coeff A₀ D₀ V I C χ ctr valid basis i R Ω hvalid r hconn q₀ hq D d triv obs
    Pscale O α hΩ hD hO Rc Q₀ a b W Z M hmap hcols hframe s ρ₀ ψ₀ hρ hψ E op
    Y₀ g₁ γ₀ hg hY readQ
  obtain ⟨σ, T, frame, _, _, hread, _, _, hsmooth, _, _, hpairs, hlaws⟩ :=
    one_end_and_affine_frame_gives_the_actual_two_connection_laws
      S hν e c hc θ hθ hGeom i R hvalid r hconn q₀ hq Pscale O hΩ hD hO
      M hmap hcols hframe s ρ₀ ψ₀ hρ hψ
  have hQ := the_actual_quaternion_read_takes_the_same_weak_jet_and_its_bracket_to_every_inner_open_set
    ρ₀ ψ₀ hρ hψ
  have hrecover (v : V) : ρ₀ (readQ v) = matrixRead v := (hQ.1 v).1
  have hadd (v w : V) : readQ (v + w) = readQ v + readQ w := (hQ.2.1 v w).2.1
  have hgauge (w : X) (hw : w ∈ O) : Y₀ w = ρ₀ (frame w (g₁ w)) := by
    obtain ⟨A, B', hA, hB, hT⟩ := hpairs w hw
    have htransport := (hlaws w hw).2.2.1 (g₁ w)
    exact (identify_gauge A B' op (T w) (ρ₀ (g₁ w)) (Y₀ w) (γ₀ w)
      (hg w hw A hA) (hY w hw B' hB) (hT (ρ₀ (g₁ w)))).trans htransport.symm
  refine ⟨σ, frame, hread, hsmooth, ?_⟩
  intro z hz
  obtain ⟨_, _, _, hmul, hrows⟩ := hlaws z hz
  let C₁ := fun j => readQ (Rc j z) - (∑ k, M z k j • frame z (E z k))
  have hbase (j : Fin 4) :
      C₁ j + (∑ k, M z k j • frame z (E z k)) = readQ (Rc j z) :=
    (hrows 0).2.1 j
  refine ⟨?_, hmul, C₁, ?_, ?_⟩
  · filter_upwards [hO.mem_nhds hz] with w hw
    exact hgauge w hw
  · intro x j
    exact (hrows 0).1 j x
  intro X₁ Z₁ j L
  have hshift (v : Fin 4 → V) :
      C₁ j + (∑ k, M z k j • frame z (E z k + readQ (v k))) =
        readQ (Rc j z) + readQ (L v) :=
    (hrows v).2.2 j
  have hdiff := cancel_reference (frame z) (fun k => M z k j) (E z)
    (fun k => readQ (Z₁ k)) (C₁ j) (readQ (Rc j z)) (readQ (L Z₁))
    (hbase j) (hshift Z₁)
  refine ⟨(congrArg ρ₀ (hbase j)).trans (hrecover _), ?_,
    (congrArg ρ₀ hdiff).trans (hrecover _)⟩
  calc
    _ = ρ₀ (readQ (Rc j z) + readQ (L X₁)) := congrArg ρ₀ (hshift X₁)
    _ = ρ₀ (readQ (L X₁ + Rc j z)) := by rw [hadd, add_comm (readQ (L X₁))]
    _ = matrixRead (L X₁ + Rc j z) := hrecover _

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
      let E := fun z k => ψ₀ (SU2HilbertTrace.toMatrix
        (b₀ k ((θ (Q₀ z)).1 + s, (θ (Q₀ z)).2)))
      let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
      ∀ (Y₀ : X → Matrix2) (g₁ : X → Quaternion ℝ) (γ₀ : ∀ z, W z →L[ℂ] W z),
        (∀ z ∈ O, ∀ A : W z ≃ₗᵢ[ℂ] SU2Model,
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a z γ) (A x) = A (Z z γ x)) →
          ∀ x, op (ρ₀ (g₁ z)) (A x) = A (γ₀ z x)) →
        (∀ z ∈ O, ∀ A : W z ≃ₗᵢ[ℂ] SU2Model,
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b z γ) (A x) = A (Z z γ x)) →
          ∀ x, op (Y₀ z) (A x) = A (γ₀ z x)) →
        let readQ := fun v : V => ψ₀ (matrixRead v)
        ∃ (σ : X → V ≃ₗᵢ[ℝ] V) (frame : X → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ),
          (∀ z ∈ O, ∀ γ, b z γ = σ z (a z γ)) ∧
          ContDiffOn ℝ ∞ (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) O ∧
          ∀ z ∈ O, (∀ᶠ w in 𝓝 z, Y₀ w = ρ₀ (frame w (g₁ w))) ∧
            (∀ x y, frame z (x * y) = frame z x * frame z y) ∧
            ∃ C₁ : Fin 4 → Quaternion ℝ,
              (∀ x j, fderiv ℝ (fun w => frame w x) z (basis j) =
                frame z x * C₁ j - C₁ j * frame z x) ∧
              ∀ X₁ Z₁ : Fin 4 → V, ∀ j : Fin 4,
                let L := fun v : Fin 4 → V => ∑ k, M z k j • σ z (v k)
                ρ₀ (C₁ j + ∑ k, M z k j • frame z (E z k)) = matrixRead (Rc j z) ∧
                ρ₀ (C₁ j + ∑ k, M z k j • frame z (E z k + readQ (X₁ k))) =
                  matrixRead (L X₁ + Rc j z) ∧
                ρ₀ (∑ k, M z k j • frame z (readQ (Z₁ k))) = matrixRead (L Z₁) := the_same_moving_frame_reads_the_gauge_and_all_three_affine_sums.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameMovingFrameReadsTheGaugeAndAllThreeAffineSums
