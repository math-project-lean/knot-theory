import KnotHolonomy.ProofExecution20261113.OriginalOneFixedPhysicalSequenceWorksInAllTheFlatWindowEquations
import KnotHolonomy.ProofExecution20261113.OriginalEveryShiftedEndColumnHasItsActualRankOneValue
import KnotHolonomy.ProofExecution20261113.OriginalTheEndReadingIsOntoInTheSameUnitaryFrameAndEveryActualDirection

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
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open OriginalOneEndAndAffineFrameGivesTheActualTwoConnectionLaws
open OriginalOneAffineTensorReadingIsTheVerySameEndColumn
open OriginalEveryPhysicalPerturbationUsesThisSameFrameAndColumn
open OriginalTheSameNativeReferenceReadsEverySectionInOnePhysicalFrame
open CovariantSobolev CobordismPerturbations
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open OriginalASDRegularSourcePRO002NativeEndJointNorm
open Pro002Resume.OriginalEndJointRankOneCoefficients
open OriginalTheEndReadingIsOntoInTheSameUnitaryFrameAndEveryActualDirection
open OriginalEveryShiftedEndColumnHasItsActualRankOneValue
open private mem_nativeEndRegion from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open private same_physical_tensor from
  KnotHolonomy.ProofExecution20261113.OriginalOneFixedPhysicalSequenceWorksInAllTheFlatWindowEquations

namespace KnotHolonomy.ProofExecution20261113.OriginalOneUnshiftedFrameActsOnEveryPhysicalSample

universe u

private theorem curry_one_row.{v}
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (h : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) Y)
    (q : Fin 4 → ℝ) (w : Fin 4 → Model 4) :
    h ![∑ k, q k • w k] = ∑ k, q k • h ![w k] := by
  let L := continuousMultilinearCurryFin1 ℝ (Model 4) Y h
  have ev (x : Model 4) : h ![x] = L x := by
    have eq₁ := (continuousMultilinearCurryFin1 ℝ (Model 4) Y).symm_apply_apply h
    have eq₂ := congrArg
      (fun f : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) Y => f ![x]) eq₁
    rw [continuousMultilinearCurryFin1_symm_apply] at eq₂
    exact eq₂.symm
  rw [ev, map_sum]
  exact Finset.sum_congr rfl (fun k _ => by rw [ev, map_smul])

private theorem end_action_frame
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions) (e : Bool) :
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    let R := originalActualAdjointEndCoefficientLinear E e
    ∀ p ∈ nativeEndRegion G e, ∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model,
      (∀ v, A v = ASDReference.endCoefficient E e p v) ∧
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd _ (R p (γ p)) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd _ (γ p) v) := by
  intro G E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro R p hp
  obtain ⟨q, hq, ht, he⟩ := (mem_nativeEndRegion G e p).mp hp
  subst p
  exact (the_end_reading_is_onto_in_the_same_unitary_frame_and_every_actual_direction
    S hG e q ht hq).2.2

/-- A single actual quaternion frame simultaneously identifies the values
in every ordinary or branched chart frame and both coefficients used in the
weak test.  The sequence x may already include a constant reindexing. -/
theorem one_unshifted_frame_acts_on_every_physical_sample :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let Bundle₀ := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let g := S.metricData.metric
    let _b := ASDDomains.coefficientBasis
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    let k := S.order - 1
    let V := ASDAdjoint.AdjointModel
    let X := Model 4
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let _valid := fun i : I => Sum.elim (fun a => AdjointTensorChartReadout.chartDomain Bundle₀ J a)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let basis := S4StereographicMetric.basis
    let H := ASDAdjoint.CovariantTensor Bundle₀ 1
    let Phys := fun (x : S.Configuration) (h : H) =>
      ASDDomains.PhysicalRealization Bundle₀ J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) x h
    let _read := fun (i : I) (h : H) (z : X) => Sum.elim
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
    S.GeometryConditions → S.BoundaryIsFlat → 0 < ν →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V),
      let center := ctr i
      let W := Metric.ball center R
      SameOriginalChartRows S x i R A →
      ∀ (T : Set X) (L Pscale : X ≃L[ℝ] X) (t : ℝ),
        let α := actualAffineCoordinateEquiv center Pscale
        IsOpen T → α '' T ⊆ W →
        (∀ a j : Fin 4, (Pscale (basis j)).ofLp a = t * (L (basis j)).ofLp a) →
        (∀ z ∈ T, ∀ q : P, above i (α z) q →
          ∃ (side : Bool) (p : UnitS3 × Completion.PositiveTime),
            1 < p.2.val ∧ ASDGeometry.openEndMap (d := disk) side p = q.val) →
        ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Quaternion ℝ),
          (∀ q : Quaternion ℝ,
            ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
            ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
            ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) →
          (∀ A : Matrix2, φ A =
            (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
        ∀ F₀ : ℕ → Fin 4 → X → V,
          (∀ n, ∀ᵐ z ∂(volume.restrict T), ∀ j,
            F₀ n j z = t • ∑ k : Fin 4, (L (basis j)).ofLp k • A n k (α z)) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    ActualUncutEndRead S e c →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c x).val = endTimeProduct K e x) →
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
    let _R' := originalActualAdjointEndCoefficientLinear S.bundle e
    let Cend := S.boundary e
    let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
    let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) Cend.val Cend.property.1 p.2 (v₀ p.2 j)))
    ∀ q₀ : X → P,
      Sum.elim (fun a : P => q₀ = (χ a).symm)
        (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
          q₀ z.val = ASDAdjoint.coverPoint ν (C s).chart z) i →
      let D := Sum.elim (fun a : P => (χ a).target)
        (fun s => ASDAdjoint.OffAxisSource (G := G) ν (C s).chart) i
      let d := fun y => (mfderiv 𝓘(ℝ, X) (𝓡 4) q₀ y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
      ∀ O : Set X, O ⊆ T → IsOpen O → α '' O ⊆ D →
        let Q₀ := q₀ ∘ α
        ∀ (M : X → Matrix (Fin 4) (Fin 4) ℝ),
          MapsTo Q₀ O U →
          ∀ w : X → Fin 4 → X,
            (∀ z ∈ O, ∀ j,
              w z j = t • ∑ k : Fin 4, (L (basis j)).ofLp k • d (α z) (basis k) ∧
              w z j = ∑ k, M z k j • Fₖ (Q₀ z) k) →
            let dir := fun (j : Fin 4) (f : X → Quaternion ℝ) z => fderiv ℝ f z (basis j)
            ∀ Q : X → P, Measure.QuasiMeasurePreserving Q (volume.restrict O) S.measure →
              Set.EqOn Q Q₀ O →
              ∀ B : ℕ → H, (∀ n, Phys (x n) (B n)) →
                let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
                let Ptime := fun t : ℝ =>
                  (⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩ : Completion.PositiveTime)
                let col := fun (A : H) (y : ℝ × Y) (k : Fin 4) =>
                  φ (SU2HilbertTrace.toMatrix
                    (actualEndRankOneCoefficients Bundle₀ e (ν : ℝ) 1 A (y.2, Ptime y.1) k))
                let E := fun z k => φ (SU2HilbertTrace.toMatrix (b₀ k (θ (Q z))))
                ∃ (Bc : Fin 4 → X → Quaternion ℝ)
                  (frame : X → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ) (C₀ : Fin 4 → X → Quaternion ℝ),
                  (∀ j, ContDiffOn ℝ ∞ (Bc j) T ∧ ∀ z, (Bc j z).re = 0) ∧
                  (∀ z ∈ T, ∀ j k,
                    dir j (Bc k) z - dir k (Bc j) z + Bc j z * Bc k z - Bc k z * Bc j z = 0) ∧
                  ContDiffOn ℝ ∞ (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) O ∧
                  (∀ x, ContDiffOn ℝ 1 (fun z => frame z x) O) ∧
                  (∀ z ∈ O, ∀ x y, frame z (x * y) = frame z x * frame z y) ∧
                  (∀ z ∈ O, ∀ x j, fderiv ℝ (fun w => frame w x) z (basis j) =
                    frame z x * C₀ j z - C₀ j z * frame z x) ∧
                  (∀ z ∈ O, above i (α z) (Q₀ z) ∧
                    ∀ A : Bundle₀.Fiber (Q₀ z) ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) (Q₀ z) A →
                      ∀ q s, ASDReference.endCoefficient Bundle₀ e (Q₀ z)
                        (A.symm (op (ρ (frame z q)) (A s))) =
                          op (ρ q) (ASDReference.endCoefficient Bundle₀ e (Q₀ z) s)) ∧
                  ∀ n, ∀ᵐ z ∂volume.restrict O, ∀ j,
                    C₀ j z + (∑ k, M z k j • frame z (E z k)) = Bc j z ∧
                    C₀ j z + (∑ k, M z k j • frame z (E z k + col (B n) (θ (Q z)) k)) =
                      φ (matrixRead (F₀ n j z)) := by
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ : MeasurableSpace P := borel _
  intro Bundle₀ J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ g _b A₀ D₀ k V X I C χ ctr valid basis H Phys read above triv obs Frame
    hG hflat hνnat x i R A center W hrows T L Pscale t α hT hα hscale hend
    ρ φ hρ hφ F₀ hF e c hc θ hθ Y F Iend proj Fcols U χend dχend Fₖ R' Cend v₀ b₀
    q₀ hq D d O hOT hO hD Q₀ M hMaps w hw dir Q hQ hQ₀ B hB op Ptime col E
  obtain ⟨hframeT, _hR, hvalid, r, _hr, hconn, rest⟩ :=
    the_same_native_reference_reads_every_section_in_one_physical_frame
      S hG hflat hνnat x i R A hrows T L Pscale t hT hα hscale hend ρ φ hρ hφ F₀ hF
  obtain ⟨hreg, hcurv, hphysical⟩ := rest
  have hν : 0 < (ν : ℝ) := by exact_mod_cast hνnat
  have hΩ : α '' O ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    exact hα ⟨z, hOT hz, rfl⟩
  have hframeO : ∀ z ∈ O, ∀ p : P, above i (α z) p →
      ∃ A : Bundle₀.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p A := by
    intro z hz
    exact hframeT z (hOT hz)
  have validAt : ∀ z ∈ O, α z ∈ valid i := by
    intro z hz
    have hball : α z ∈ W := hΩ ⟨z, hz, rfl⟩
    exact hvalid (Metric.ball_subset_closedBall hball)
  have domainAt : ∀ z ∈ O, α z ∈ D := by
    intro z hz
    exact hD ⟨z, hz, rfl⟩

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
  let Γ := ASDAdjoint.Section Bundle₀
  let a := fun z (γ : Γ) => R' (Q₀ z) (γ (Q₀ z))
  let b₁ := fun z (γ : Γ) => obs i γ (α z)
  let Z := fun z (γ : Γ) => ASDAdjoint.AdjointFiber.toEnd (Bundle₀.Fiber (Q₀ z)) (γ (Q₀ z))
  have actualFrame : ∀ z ∈ O, ∃ A : Bundle₀.Fiber (Q₀ z) ≃ₗᵢ[ℂ] SU2Model,
      ∀ γ s, ASDAdjoint.AdjointFiber.toEnd SU2Model (b₁ z γ) (A s) = A (Z z γ s) := by
    intro z hz
    exact hframeO z hz (Q₀ z) (graph i hq (α z) (domainAt z hz))
  have actualCols : ∀ z ∈ O, ∀ j,
      d (α z) (Pscale (basis j)) = ∑ k, M z k j • Fₖ (Q₀ z) k := by
    intro z hz j
    obtain ⟨hscaleCol, hendCol⟩ := hw z hz j
    have hcol : w z j = d (α z) (Pscale (basis j)) :=
      (one_affine_tensor_reading_is_the_very_same_end_column
        S i q₀ hq Pscale L t hscale z (validAt z hz) (domainAt z hz)
        j (w z j) hscaleCol).1
    exact hcol.symm.trans hendCol

  obtain ⟨σ, Tmat, frame, _, honto, compareRead, _, _, hsmooth, heval, hact, _, laws⟩ :=
    one_end_and_affine_frame_gives_the_actual_two_connection_laws
      S hν e c hc θ hθ hG i R hvalid r hconn q₀ hq Pscale O hΩ hD hO
      M hMaps actualCols actualFrame 0 ρ φ hρ hφ
  have transportedRead : ∀ z ∈ O, ∀ j (h : H) (X' : Fin 4 → V),
      R' (Q₀ z) (h (Q₀ z) ![w z j]) = ∑ k, M z k j • X' k →
      read i h (α z) (fun _ => Pscale (basis j)) =
        ∑ k, M z k j • σ z (X' k) := by
    intro z hz j h X' hr
    have compareAt : ∀ γ : Γ, b₁ z γ = σ z (a z γ) := compareRead z hz
    have pair := every_physical_perturbation_uses_this_same_frame_and_column
      S i q₀ hq Pscale L t hscale e z (validAt z hz) (domainAt z hz)
      (σ z) compareAt j (w z j) (hw z hz j).1
    exact (pair.2 h).2 (fun k => M z k j) X' hr
  let Rc := fun (j : Fin 4) (z : X) =>
    ∑ k : Fin 4, (Pscale (basis j)).ofLp k • r k (α z)
  let Bc := fun j z => φ (matrixRead (Rc j z))
  let E₀ := fun z k => φ (SU2HilbertTrace.toMatrix
    (b₀ k ((θ (Q₀ z)).1 + (0 : ℝ), (θ (Q₀ z)).2)))
  let C₀ := fun j z => Bc j z - ∑ k, M z k j • frame z (E₀ z k)
  refine ⟨Bc, frame, C₀, ?_, hcurv, hsmooth,
    (fun q => (heval q).of_le (by simp)), (fun z hz => (laws z hz).2.2.2.1), ?_, ?_, ?_⟩
  · intro j
    exact ⟨(hreg j).2.1, fun z => ((hreg j).2.2 z).1⟩
  · intro z hz q j
    exact ((laws z hz).2.2.2.2 (0 : Fin 4 → V)).1 j q
  · intro z hz
    refine ⟨graph i hq (α z) (domainAt z hz), ?_⟩
    intro D hD q s
    obtain ⟨A₁, he₁, hA₁⟩ := end_action_frame S hG e (Q₀ z) (hMaps hz)
    have hrel := hact z hz A₁ D (a z) (b₁ z) (Z z) (honto z hz) (compareRead z hz) hA₁ hD
    rw [← he₁, ← he₁, (laws z hz).2.2.1 q, hrel (ρ q) s,
      D.symm_apply_apply, A₁.apply_symm_apply]
  · intro n
    obtain ⟨h, hphys, _, hae⟩ := hphysical n
    have hs : ∀ᵐ p ∂μ, h p = B n p := same_physical_tensor S (x n) h (B n) hphys (hB n)
    have hvalue : ∀ᵐ z ∂volume.restrict O, ∀ j,
        φ (matrixRead (F₀ n j z)) =
          Bc j z + φ (matrixRead (read i h (α z) (fun _ => Pscale (basis j)))) :=
      ae_mono (Measure.restrict_mono hOT le_rfl) (hae.mono (fun _ hz j => (hz j).2))
    have hrank :=
      (every_shifted_end_column_has_its_actual_rank_one_value S hG hν e φ hφ c hc θ hθ).2
    filter_upwards [ae_restrict_mem hO.measurableSet, hQ.ae hs, hvalue] with z hz heq hrow
    intro j
    change h (Q z) = B n (Q z) at heq
    rw [hQ₀ hz] at heq
    let X' := fun k => R' (Q₀ z) (B n (Q₀ z) ![Fₖ (Q₀ z) k])
    have hX : R' (Q₀ z) (h (Q₀ z) ![w z j]) = ∑ k, M z k j • X' k := by
      rw [heq, (hw z hz j).2]
      have hsum := curry_one_row (B n (Q₀ z)) (fun k => M z k j) (Fₖ (Q₀ z))
      refine (congrArg (fun v => R' (Q₀ z) v) hsum).trans ?_
      rw [map_sum]
      exact Finset.sum_congr rfl (fun k _ =>
        map_smul (R' (Q₀ z)) (M z k j) (B n (Q₀ z) ![Fₖ (Q₀ z) k]))
    have hread := transportedRead z hz j h X' hX
    have he : ∀ k, E z k = E₀ z k := by
      intro k
      dsimp only [E, E₀]
      rw [hQ₀ hz, add_zero]
    have hc₁ : ∀ k, col (B n) (θ (Q z)) k = φ (matrixRead (X' k)) := by
      intro k
      rw [hQ₀ hz]
      exact ((hrank (Q₀ z) (hMaps hz)).2 (B n) k).1
    have hrows := (laws z hz).2.2.2.2 X'
    constructor
    · simp only [he]
      exact hrows.2.1 j
    · rw [hrow j, hread]
      simp only [he, hc₁]
      exact hrows.2.2 j

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let Bundle₀ := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let g := S.metricData.metric
    let _b := ASDDomains.coefficientBasis
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    let k := S.order - 1
    let V := ASDAdjoint.AdjointModel
    let X := Model 4
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let _valid := fun i : I => Sum.elim (fun a => AdjointTensorChartReadout.chartDomain Bundle₀ J a)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let basis := S4StereographicMetric.basis
    let H := ASDAdjoint.CovariantTensor Bundle₀ 1
    let Phys := fun (x : S.Configuration) (h : H) =>
      ASDDomains.PhysicalRealization Bundle₀ J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) x h
    let _read := fun (i : I) (h : H) (z : X) => Sum.elim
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
    S.GeometryConditions → S.BoundaryIsFlat → 0 < ν →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V),
      let center := ctr i
      let W := Metric.ball center R
      SameOriginalChartRows S x i R A →
      ∀ (T : Set X) (L Pscale : X ≃L[ℝ] X) (t : ℝ),
        let α := actualAffineCoordinateEquiv center Pscale
        IsOpen T → α '' T ⊆ W →
        (∀ a j : Fin 4, (Pscale (basis j)).ofLp a = t * (L (basis j)).ofLp a) →
        (∀ z ∈ T, ∀ q : P, above i (α z) q →
          ∃ (side : Bool) (p : UnitS3 × Completion.PositiveTime),
            1 < p.2.val ∧ ASDGeometry.openEndMap (d := disk) side p = q.val) →
        ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Quaternion ℝ),
          (∀ q : Quaternion ℝ,
            ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
            ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
            ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) →
          (∀ A : Matrix2, φ A =
            (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
        ∀ F₀ : ℕ → Fin 4 → X → V,
          (∀ n, ∀ᵐ z ∂(volume.restrict T), ∀ j,
            F₀ n j z = t • ∑ k : Fin 4, (L (basis j)).ofLp k • A n k (α z)) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    ActualUncutEndRead S e c →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c x).val = endTimeProduct K e x) →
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
    let _R' := originalActualAdjointEndCoefficientLinear S.bundle e
    let Cend := S.boundary e
    let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
    let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) Cend.val Cend.property.1 p.2 (v₀ p.2 j)))
    ∀ q₀ : X → P,
      Sum.elim (fun a : P => q₀ = (χ a).symm)
        (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
          q₀ z.val = ASDAdjoint.coverPoint ν (C s).chart z) i →
      let D := Sum.elim (fun a : P => (χ a).target)
        (fun s => ASDAdjoint.OffAxisSource (G := G) ν (C s).chart) i
      let d := fun y => (mfderiv 𝓘(ℝ, X) (𝓡 4) q₀ y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
      ∀ O : Set X, O ⊆ T → IsOpen O → α '' O ⊆ D →
        let Q₀ := q₀ ∘ α
        ∀ (M : X → Matrix (Fin 4) (Fin 4) ℝ),
          MapsTo Q₀ O U →
          ∀ w : X → Fin 4 → X,
            (∀ z ∈ O, ∀ j,
              w z j = t • ∑ k : Fin 4, (L (basis j)).ofLp k • d (α z) (basis k) ∧
              w z j = ∑ k, M z k j • Fₖ (Q₀ z) k) →
            let dir := fun (j : Fin 4) (f : X → Quaternion ℝ) z => fderiv ℝ f z (basis j)
            ∀ Q : X → P, Measure.QuasiMeasurePreserving Q (volume.restrict O) S.measure →
              Set.EqOn Q Q₀ O →
              ∀ B : ℕ → H, (∀ n, Phys (x n) (B n)) →
                let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
                let Ptime := fun t : ℝ =>
                  (⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩ : Completion.PositiveTime)
                let col := fun (A : H) (y : ℝ × Y) (k : Fin 4) =>
                  φ (SU2HilbertTrace.toMatrix
                    (actualEndRankOneCoefficients Bundle₀ e (ν : ℝ) 1 A (y.2, Ptime y.1) k))
                let E := fun z k => φ (SU2HilbertTrace.toMatrix (b₀ k (θ (Q z))))
                ∃ (Bc : Fin 4 → X → Quaternion ℝ)
                  (frame : X → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ) (C₀ : Fin 4 → X → Quaternion ℝ),
                  (∀ j, ContDiffOn ℝ ∞ (Bc j) T ∧ ∀ z, (Bc j z).re = 0) ∧
                  (∀ z ∈ T, ∀ j k,
                    dir j (Bc k) z - dir k (Bc j) z + Bc j z * Bc k z - Bc k z * Bc j z = 0) ∧
                  ContDiffOn ℝ ∞ (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) O ∧
                  (∀ x, ContDiffOn ℝ 1 (fun z => frame z x) O) ∧
                  (∀ z ∈ O, ∀ x y, frame z (x * y) = frame z x * frame z y) ∧
                  (∀ z ∈ O, ∀ x j, fderiv ℝ (fun w => frame w x) z (basis j) =
                    frame z x * C₀ j z - C₀ j z * frame z x) ∧
                  (∀ z ∈ O, above i (α z) (Q₀ z) ∧
                    ∀ A : Bundle₀.Fiber (Q₀ z) ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) (Q₀ z) A →
                      ∀ q s, ASDReference.endCoefficient Bundle₀ e (Q₀ z)
                        (A.symm (op (ρ (frame z q)) (A s))) =
                          op (ρ q) (ASDReference.endCoefficient Bundle₀ e (Q₀ z) s)) ∧
                  ∀ n, ∀ᵐ z ∂volume.restrict O, ∀ j,
                    C₀ j z + (∑ k, M z k j • frame z (E z k)) = Bc j z ∧
                    C₀ j z + (∑ k, M z k j • frame z (E z k + col (B n) (θ (Q z)) k)) =
                      φ (matrixRead (F₀ n j z)) := one_unshifted_frame_acts_on_every_physical_sample.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneUnshiftedFrameActsOnEveryPhysicalSample
