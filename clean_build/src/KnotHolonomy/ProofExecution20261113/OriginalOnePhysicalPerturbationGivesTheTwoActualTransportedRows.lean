import KnotHolonomy.ProofExecution20261113.OriginalOneEndAndAffineFrameGivesTheActualTwoConnectionLaws
import KnotHolonomy.ProofExecution20261113.OriginalOneAffineTensorReadingIsTheVerySameEndColumn
import KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalPerturbationUsesThisSameFrameAndColumn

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
open OriginalOneEndAndAffineFrameGivesTheActualTwoConnectionLaws
open OriginalOneAffineTensorReadingIsTheVerySameEndColumn
open OriginalEveryPhysicalPerturbationUsesThisSameFrameAndColumn

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalPerturbationGivesTheTwoActualTransportedRows

universe u

theorem one_physical_perturbation_gives_the_two_actual_transported_rows :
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
    let Cend := S.boundary e
    let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
    let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) Cend.val Cend.property.1 p.2 (v₀ p.2 j)))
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
          let H := ASDAdjoint.CovariantTensor Bundle₀ 1
          let read := fun (i : I) (h : H) (z : X) => Sum.elim
            (fun a : P => (continuousMultilinearCurryFin1 ℝ X V).symm (anchoredHomRead V a h z))
            (fun s => originalActualOffAxisCoverTensor Bundle₀ J (C s) 1 h z) i
          let above := fun (i : I) (z : X) (q : P) =>
            Sum.elim (fun a : P => (χ a).symm z = q)
              (fun s => ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
                ASDAdjoint.coverPoint ν (C s).chart ⟨z, hz⟩ = q) i
          let triv := fun a : P => trivializationAt V (ASDAdjoint.Fiber Bundle₀) a
          let obs := fun i : I => Sum.elim
            (fun (a : P) (v : ASDAdjoint.Section Bundle₀) (z : Model 4) =>
              (triv a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
            (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section Bundle₀) (z : Model 4) =>
              if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
                (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
          let Frame := fun (i : I) (y : Model 4) (p : P) (A : Bundle₀.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
            ∀ (γ : ASDAdjoint.Section Bundle₀) (v : Bundle₀.Fiber p),
              ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
                A (ASDAdjoint.AdjointFiber.toEnd (Bundle₀.Fiber p) (γ p) v)
          ∀ (Pscale : X ≃L[ℝ] X) (O : Set X),
            let α := actualAffineCoordinateEquiv (ctr i) Pscale
            α '' O ⊆ Ω → α '' O ⊆ D → IsOpen O →
            let Rc := fun (j : Fin 4) (z : X) =>
              ∑ k : Fin 4, (Pscale (basis j)).ofLp k • r k (α z)
            let Q₀ := q₀ ∘ α
            let _a := fun z (γ : Γ) => R' (Q₀ z) (γ (Q₀ z))
            let _b := fun z (γ : Γ) => obs i γ (α z)
            let W := fun z => S.bundle.Fiber (Q₀ z)
            let _Z := fun z (γ : Γ) =>
              ASDAdjoint.AdjointFiber.toEnd (W z) (γ (Q₀ z))
            ∀ M : X → Matrix (Fin 4) (Fin 4) ℝ,
              MapsTo Q₀ O U →
              ∀ (L : X ≃L[ℝ] X) (t : ℝ),
                (∀ k j, (Pscale (basis j)).ofLp k = t * (L (basis j)).ofLp k) →
                ∀ w : X → Fin 4 → X,
                  (∀ z ∈ O, ∀ j,
                    w z j = t • ∑ k : Fin 4, (L (basis j)).ofLp k • d (α z) (basis k) ∧
                    w z j = ∑ k, M z k j • Fₖ (Q₀ z) k) →
                  (∀ z ∈ O, ∀ p : P, above i (α z) p →
                    ∃ A : Bundle₀.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p A) →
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
      let C₀ := fun (frame : X → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ) j z =>
        B z j - ∑ k, M z k j • frame z (E z k)
      ∃ frame : X → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ,
        ContDiffOn ℝ ∞ (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) O ∧
        (∀ x, ContDiffOn ℝ 1 (fun z => frame z x) O) ∧
        (∀ z ∈ O, ∀ x y, frame z (x * y) = frame z x * frame z y) ∧
        (∀ z ∈ O, ∀ x j, fderiv ℝ (fun w => frame w x) z (basis j) =
          frame z x * C₀ frame j z - C₀ frame j z * frame z x) ∧
        ∀ z ∈ O, ∀ j,
          C₀ frame j z + (∑ k, M z k j • frame z (E z k)) = B z j ∧
          ∀ (h : H) (X' : Fin 4 → V),
            R' (Q₀ z) (h (Q₀ z) ![w z j]) = ∑ k, M z k j • X' k →
            C₀ frame j z + (∑ k, M z k j • frame z (E z k + ψ₀ (matrixRead (X' k)))) =
              B z j + ψ₀ (matrixRead (read i h (α z) (fun _ => Pscale (basis j)))) := by
  intro K disk ν omega S hν e c hc θ hθ hGeom G
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro Y F Iend proj Fcols U χend dχend Fₖ J
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle

  intro R' Cend v₀ b₀ X Γ P
  letI : MeasurableSpace P := borel _
  intro Bundle₀ coeff A₀ D₀ V I C χ ctr valid basis i R Ω hvalid r hconn q₀ hq
    D d H read above triv obs Frame Pscale O α hΩ hD hO Rc Q₀ a b W Z
    M hMaps L t hscale w hw hframe s ρ₀ ψ₀ hρ hψ B E C₀

  -- The two parts of the affine chart domain have different roles.
  -- Validity comes from the closed ball, whereas the cover point needs
  -- the actual off-axis membership supplied by the smaller open set.
  have validAt : ∀ z ∈ O, α z ∈ valid i := by
    intro z hz
    have hball : α z ∈ Ω := hΩ ⟨z, hz, rfl⟩
    exact hvalid (Metric.ball_subset_closedBall hball)
  have domainAt : ∀ z ∈ O, α z ∈ D := by
    intro z hz
    exact hD ⟨z, hz, rfl⟩

  -- Do the case split before fixing the index of the moving affine map.
  -- In the second chart q₀ is prescribed only on the off-axis source.
  have graph :
      ∀ l : I,
        Sum.elim (fun a : P => q₀ = (χ a).symm)
          (fun s => ∀ y : ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
            q₀ y.val = ASDAdjoint.coverPoint ν (C s).chart y) l →
        ∀ y : X, y ∈ Sum.elim (fun a : P => (χ a).target)
          (fun s => ASDAdjoint.OffAxisSource (G := G) ν (C s).chart) l →
          above l y (q₀ y) := by
    intro l hchart y hy
    cases l with
    | inl p =>
      change q₀ = (χ p).symm at hchart
      exact (congrFun hchart y).symm
    | inr p =>
      change y ∈ ASDAdjoint.OffAxisSource (G := G) ν (C p).chart at hy
      change ∀ v : ASDAdjoint.OffAxisSource (G := G) ν (C p).chart,
        q₀ v.val = ASDAdjoint.coverPoint ν (C p).chart v at hchart
      change ∃ h : y ∈ ASDAdjoint.OffAxisSource (G := G) ν (C p).chart,
        ASDAdjoint.coverPoint ν (C p).chart ⟨y, h⟩ = q₀ y
      exact ⟨hy, (hchart ⟨y, hy⟩).symm⟩
  have actualFrame :
      ∀ z ∈ O, ∃ A : W z ≃ₗᵢ[ℂ] SU2Model,
        ∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b z γ) (A x) = A (Z z γ x) := by
    intro z hz
    have hp : above i (α z) (Q₀ z) :=
      graph i hq (α z) (domainAt z hz)
    exact hframe z hz (Q₀ z) hp

  -- Obtain the column identity before choosing the transport on the
  -- adjoint fibers. This step uses only the first component of hw.
  have actualCols : ∀ z ∈ O, ∀ j,
      d (α z) (Pscale (basis j)) = ∑ k, M z k j • Fₖ (Q₀ z) k := by
    intro z hz j
    obtain ⟨hscaleCol, hendCol⟩ := hw z hz j
    have hcol : w z j = d (α z) (Pscale (basis j)) :=
      (one_affine_tensor_reading_is_the_very_same_end_column
        S i q₀ hq Pscale L t hscale z (validAt z hz) (domainAt z hz)
        j (w z j) hscaleCol).1
    exact hcol.symm.trans hendCol

  -- Neither the tensor nor its four coefficients have been chosen yet.
  obtain ⟨σ, T, frame, _hσ, _honto, compareRead, _hT, _hmatrix,
      hsmooth, heval, _hact, _hframes, laws⟩ :=
    one_end_and_affine_frame_gives_the_actual_two_connection_laws
      S hν e c hc θ hθ hGeom i R hvalid r hconn q₀ hq Pscale O hΩ hD hO
      M hMaps actualCols actualFrame s ρ₀ ψ₀ hρ hψ
  have transportedRead : ∀ z ∈ O, ∀ j (h : H) (X' : Fin 4 → V),
      R' (Q₀ z) (h (Q₀ z) ![w z j]) = ∑ k, M z k j • X' k →
      read i h (α z) (fun _ => Pscale (basis j)) =
        ∑ k, M z k j • σ z (X' k) := by
    intro z hz j h X' hr
    have compareAt : ∀ γ : Γ, b z γ = σ z (a z γ) := compareRead z hz
    have pair := every_physical_perturbation_uses_this_same_frame_and_column
      S i q₀ hq Pscale L t hscale e z (validAt z hz) (domainAt z hz)
      (σ z) compareAt j (w z j) (hw z hz j).1
    exact (pair.2 h).2 (fun k => M z k j) X' hr

  refine ⟨frame, hsmooth, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (heval x).of_le (by simp)
  · intro z hz
    exact (laws z hz).2.2.2.1
  · intro z hz x j
    have hrows := (laws z hz).2.2.2.2 (0 : Fin 4 → V)
    exact hrows.1 j x
  · intro z hz j
    have hrows := (laws z hz).2.2.2.2
    refine ⟨(hrows (0 : Fin 4 → V)).2.1 j, ?_⟩
    intro h X' hr
    have hread := transportedRead z hz j h X' hr
    calc
      C₀ frame j z + (∑ k, M z k j • frame z (E z k + ψ₀ (matrixRead (X' k)))) =
          B z j + ψ₀ (matrixRead (∑ k, M z k j • σ z (X' k))) :=
        (hrows X').2.2 j
      _ = B z j + ψ₀ (matrixRead (read i h (α z) (fun _ => Pscale (basis j)))) :=
        congrArg (fun v : V => B z j + ψ₀ (matrixRead v)) hread.symm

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
    let Cend := S.boundary e
    let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
    let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) Cend.val Cend.property.1 p.2 (v₀ p.2 j)))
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
          let H := ASDAdjoint.CovariantTensor Bundle₀ 1
          let read := fun (i : I) (h : H) (z : X) => Sum.elim
            (fun a : P => (continuousMultilinearCurryFin1 ℝ X V).symm (anchoredHomRead V a h z))
            (fun s => originalActualOffAxisCoverTensor Bundle₀ J (C s) 1 h z) i
          let above := fun (i : I) (z : X) (q : P) =>
            Sum.elim (fun a : P => (χ a).symm z = q)
              (fun s => ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
                ASDAdjoint.coverPoint ν (C s).chart ⟨z, hz⟩ = q) i
          let triv := fun a : P => trivializationAt V (ASDAdjoint.Fiber Bundle₀) a
          let obs := fun i : I => Sum.elim
            (fun (a : P) (v : ASDAdjoint.Section Bundle₀) (z : Model 4) =>
              (triv a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
            (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section Bundle₀) (z : Model 4) =>
              if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
                (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
          let Frame := fun (i : I) (y : Model 4) (p : P) (A : Bundle₀.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
            ∀ (γ : ASDAdjoint.Section Bundle₀) (v : Bundle₀.Fiber p),
              ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
                A (ASDAdjoint.AdjointFiber.toEnd (Bundle₀.Fiber p) (γ p) v)
          ∀ (Pscale : X ≃L[ℝ] X) (O : Set X),
            let α := actualAffineCoordinateEquiv (ctr i) Pscale
            α '' O ⊆ Ω → α '' O ⊆ D → IsOpen O →
            let Rc := fun (j : Fin 4) (z : X) =>
              ∑ k : Fin 4, (Pscale (basis j)).ofLp k • r k (α z)
            let Q₀ := q₀ ∘ α
            let _a := fun z (γ : Γ) => R' (Q₀ z) (γ (Q₀ z))
            let _b := fun z (γ : Γ) => obs i γ (α z)
            let W := fun z => S.bundle.Fiber (Q₀ z)
            let _Z := fun z (γ : Γ) =>
              ASDAdjoint.AdjointFiber.toEnd (W z) (γ (Q₀ z))
            ∀ M : X → Matrix (Fin 4) (Fin 4) ℝ,
              MapsTo Q₀ O U →
              ∀ (L : X ≃L[ℝ] X) (t : ℝ),
                (∀ k j, (Pscale (basis j)).ofLp k = t * (L (basis j)).ofLp k) →
                ∀ w : X → Fin 4 → X,
                  (∀ z ∈ O, ∀ j,
                    w z j = t • ∑ k : Fin 4, (L (basis j)).ofLp k • d (α z) (basis k) ∧
                    w z j = ∑ k, M z k j • Fₖ (Q₀ z) k) →
                  (∀ z ∈ O, ∀ p : P, above i (α z) p →
                    ∃ A : Bundle₀.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p A) →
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
      let C₀ := fun (frame : X → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ) j z =>
        B z j - ∑ k, M z k j • frame z (E z k)
      ∃ frame : X → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ,
        ContDiffOn ℝ ∞ (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) O ∧
        (∀ x, ContDiffOn ℝ 1 (fun z => frame z x) O) ∧
        (∀ z ∈ O, ∀ x y, frame z (x * y) = frame z x * frame z y) ∧
        (∀ z ∈ O, ∀ x j, fderiv ℝ (fun w => frame w x) z (basis j) =
          frame z x * C₀ frame j z - C₀ frame j z * frame z x) ∧
        ∀ z ∈ O, ∀ j,
          C₀ frame j z + (∑ k, M z k j • frame z (E z k)) = B z j ∧
          ∀ (h : H) (X' : Fin 4 → V),
            R' (Q₀ z) (h (Q₀ z) ![w z j]) = ∑ k, M z k j • X' k →
            C₀ frame j z + (∑ k, M z k j • frame z (E z k + ψ₀ (matrixRead (X' k)))) =
              B z j + ψ₀ (matrixRead (read i h (α z) (fun _ => Pscale (basis j)))) := one_physical_perturbation_gives_the_two_actual_transported_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalPerturbationGivesTheTwoActualTransportedRows
