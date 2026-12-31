import KnotHolonomy.ProofExecution20261113.OriginalTheFourMixedQuaternionCurvaturesCostAtMostTwiceTheSameDensity
import KnotHolonomy.ProofExecution20261113.OriginalTheTwoMixedGermsUseOnlyOneReadInEveryActualFrame
import KnotHolonomy.ProofExecution20261113.OriginalEveryActualEndFrameReadsTheSameBoundaryAndTheSameIncrement

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

open Set Function Bundle Manifold
open scoped Manifold BigOperators ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 CovariantSobolev ASDSectors CobordismPerturbations
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open OriginalASDRegularSourcePRO002NativeEndJointNorm
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndJointRankOneCoefficients
open scoped _root_.Topology EuclideanSpace
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open Filter
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalTheFourMixedQuaternionCurvaturesCostAtMostTwiceTheSameDensity
open OriginalTheTwoMixedGermsUseOnlyOneReadInEveryActualFrame
open OriginalEveryActualEndFrameReadsTheSameBoundaryAndTheSameIncrement

namespace KnotHolonomy.ProofExecution20261113.OriginalAllFourMixedCostsUseOneActualChartAndOneCurvature

universe u


private def fourToProduct : Model 4 ≃L[ℝ] (ℝ × Model 3) :=
  (LinearEquiv.ofFinrankEq (Model 4) (ℝ × Model 3)
    (show Module.finrank ℝ (Model 4) = Module.finrank ℝ (ℝ × Model 3) by
      simp [Model, Module.finrank_prod])).toContinuousLinearEquiv

private theorem cylinder_value
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool)
    (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (hc : ActualUncutEndRead S e c)
    (p : ℝ × EndBase K e) (ht : 1 < p.1) :
    let r (t : ℝ) : Completion.PositiveTime :=
      ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
    (c (endTimeCylinder K e p)).val = actualEndMap S.completion e (p.2, r p.1) := by
  intro r
  apply Subtype.ext
  simpa only [canonicalEndPoint, endTimeCylinder, dite_eq_left ht,
    r, max_eq_right ht.le, actualEndMap, ASDGeometry.endPoint] using
      hc.1 (endTimeCylinder K e p)

/-- Evaluation of the time-independent boundary row commutes with inserting
the zero time component. The index is variable in the line germ. -/
private theorem boundary_at_time
    {Y : Type} (b : Fin 3 → Y → SU2HilbertTrace.HilbertSU2)
    (η : SU2HilbertTrace.HilbertSU2 →L[ℝ] Quaternion ℝ)
    (i : Fin 4) (t : ℝ) (y : Y) :
    let spatial : Fin 4 → Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) b
    let timed : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => b j p.2)
    η (spatial i y) = η (timed i (t, y)) := by
  intro spatial timed
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

theorem all_four_mixed_costs_use_one_actual_chart_and_one_curvature :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions)
      (_hν : 0 < (ν : ℝ)) (e : Bool) (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
      (_hψ : ∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)),
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement G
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
    let η := ψ.comp SU2HilbertTrace.toMatrix
    let Y := EndBase K e
    let r (t : ℝ) : Completion.PositiveTime :=
      ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
    let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
      actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, r p.1)
    let X (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
        PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
      WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
    ∀ c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e),
    ActualUncutEndRead S e c →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c x).val = endTimeProduct K e x) →
    ∀ (α : CobordismPerturbations.ConnectionCore S)
      (A : ASDConfiguration.SmoothSU2Connection E) (F₀ : ASDClosedGraph.TwoForm E),
    A.val.val = CobordismPerturbations.coreConnection S α →
    ASDClosedGraph.CurvatureRepresents E A.val.val F₀ →
    let U := α.val.val
    let F := ℝ × Model 3
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let C := S.boundary e
    let v := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
    let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) C.val C.property.1 p.2 (v p.2 j)))
    let B' := fun i p => η (b₀ i p)
    let D₀ : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    ∀ L : Fin 4 → F → Quaternion ℝ,
    (∀ t y j, L j (t, σ y) = X U (t, y) j) →
    ∀ ρ : Quaternion ℝ →L[ℝ] Matrix2,
    (∀ q, ψ (ρ q) = q) →
    (∀ h, ρ (η h) = SU2HilbertTrace.toMatrix h) →
    ∀ t : ℝ, 1 < t → ∀ y : Y,
    ∀ R : PiLp 2 (fun _ : Fin 4 => Quaternion ℝ),
    (∀ D₄ : Model 4 ≃L[ℝ] F,
      let p := (t, σ y)
      let z := D₄.symm p
      let u := fun j => D₄.symm (D₀ j y)
      ∀ A₁ : Model 4 → Model 4 →L[ℝ] Matrix2,
      DifferentiableAt ℝ A₁ z →
      (∀ᶠ s in 𝓝 z, A₁ s (u 0) = ρ (L 0 (D₄ s))) →
      (∀ j, ∀ᶠ h : ℝ in 𝓝 0,
        A₁ (z + h • u 0) (u j) = ρ (B' j (t, y) + L j (p + h • D₀ 0 y))) →
      ∀ j, ρ (R j) = GaugeGeometry.matrixFormCurvature A₁ z (u 0) (u j)) →
    ‖R‖ ^ 2 ≤ 2 * (‖readOriginalFullCurvature S F₀ (c (endTimeCylinder K e (t, y))).val‖ ^ 2 / 2) := by
  intro K disk ν omega S hGeom hν e ψ hψ G E
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement G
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
  let η := ψ.comp SU2HilbertTrace.toMatrix
  let Y := EndBase K e
  let r (t : ℝ) : Completion.PositiveTime :=
    ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
  refine fun c hc θ hθ α A F₀ hA hF => ?_
  intro _U F σ Γ v _b₀ B' D₀ L hL ρ hleft hη t ht y R hR
  let D₄ : Model 4 ≃L[ℝ] F := fourToProduct
  let p : F := (t, σ y)
  let z := D₄.symm p
  let u := fun j => D₄.symm (D₀ j y)

  -- Both the end evaluation and the local Cartan formula use C A.
  obtain ⟨_, C, hIncrement, hCartan⟩ :=
    the_four_mixed_quaternion_curvatures_cost_at_most_twice_the_same_density
      S e hGeom hν ψ hψ
  obtain ⟨hzero, hrows⟩ :=
    every_actual_end_frame_reads_the_same_boundary_and_the_same_increment
      S hGeom hν e ψ hψ α ρ hη
  let spatial := fun (j : Fin 3) (x : Y) => SU2HilbertTrace.toActual.symm
    (GaugeGeometry.tangentFormToSU2 (𝓡 3) Γ.val Γ.property.1 x (v x j))
  let b : Fin 4 → Y → SU2HilbertTrace.HilbertSU2 :=
    Fin.cons (fun _ => 0) spatial
  let B₀ := fun i x => η (b i x)
  have hboundary (i : Fin 4) : B₀ i y = B' i (t, y) :=
    boundary_at_time spatial η i t y
  have hread (s : ℝ) (hs : 1 < s) (x : Y) (i : Fin 4) :
      C A (actualEndMap G e (x, r s))
        (actualEndMetricFrame S e (x.val, r s)
          (actual_boundary_cylinder_is_off_surface G e (x, r s)) 1 i) =
          ρ (B₀ i x + L i (s, σ x)) := by
    let hp := actual_boundary_cylinder_is_off_surface G e (x, r s)
    have hr : 1 < (r s).val := hs.trans_le (le_max_right 1 s)
    have hvalue := hIncrement α A hA (x.val, r s) hp hr
    have hi := (hrows s hs x i).2 (C A) hvalue
    rw [hL s x i]
    exact hi

  -- Only the values of L on the image of σ entered hread.
  obtain ⟨τ, _, hchart⟩ :=
    the_two_mixed_germs_use_only_one_read_in_every_actual_frame S hν e c hc θ hθ
  let κ := fun w : F => (τ w.2, r w.1)
  let Φ := actualEndMap G e ∘ κ
  let φ := Φ ∘ D₄
  let O := D₄ ⁻¹' (Ioi (1 : ℝ) ×ˢ range σ)
  obtain ⟨hO, hsmooth, hinto, hinv, hframe, hgerm⟩ := hchart D₄
  obtain ⟨hz, hpoint, hdir⟩ := hframe t ht y
  have hpoint' : φ z = actualEndMap G e (y, r t) := hpoint
  have hcyl : φ z = (c (endTimeCylinder K e (t, y))).val :=
    hpoint'.trans (cylinder_value S e c hc (t, y) ht).symm

  -- Choose the matrix form once, at the point where the four directions
  -- and the physical frame have already been identified.
  obtain ⟨A₁, hregular, hnear, _, hbound⟩ :=
    hCartan A F₀ hF φ O hO hsmooth hinto hinv z hz
  have hdiff : DifferentiableAt ℝ A₁ z :=
    hregular.differentiableAt (by simp)
  obtain ⟨hfirst, hsecond⟩ :=
    hgerm (C A) ρ B₀ L hzero hread t ht y A₁ hnear
  have hline (i : Fin 4) :
      ∀ᶠ h : ℝ in 𝓝 0,
        A₁ (z + h • u 0) (u i) =
          ρ (B' i (t, y) + L i (p + h • D₀ 0 y)) := by
    rw [← hboundary i]
    exact hsecond i
  have hmixed : ∀ i : Fin 4,
      ρ (R i) = GaugeGeometry.matrixFormCurvature A₁ z (u 0) (u i) :=
    hR D₄ A₁ hdiff hfirst hline

  let hp := actual_boundary_cylinder_is_off_surface G e (y, r t)
  have hr : 1 < (r t).val := ht.trans_le (le_max_right 1 t)
  have hphysical : φ z = ASDGeometry.endPoint G e (y.val, r t) hp := hpoint'
  have hcost : ‖R‖ ^ 2 ≤ 2 * (‖readOriginalFullCurvature S F₀ (φ z)‖ ^ 2 / 2) :=
    hbound (y.val, r t) hr hp hphysical u hdir ρ hleft R hmixed
  rw [hcyl] at hcost
  exact hcost

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions)
      (_hν : 0 < (ν : ℝ)) (e : Bool) (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
      (_hψ : ∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)),
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement G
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
    let η := ψ.comp SU2HilbertTrace.toMatrix
    let Y := EndBase K e
    let r (t : ℝ) : Completion.PositiveTime :=
      ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
    let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
      actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, r p.1)
    let X (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
        PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
      WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
    ∀ c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e),
    ActualUncutEndRead S e c →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c x).val = endTimeProduct K e x) →
    ∀ (α : CobordismPerturbations.ConnectionCore S)
      (A : ASDConfiguration.SmoothSU2Connection E) (F₀ : ASDClosedGraph.TwoForm E),
    A.val.val = CobordismPerturbations.coreConnection S α →
    ASDClosedGraph.CurvatureRepresents E A.val.val F₀ →
    let U := α.val.val
    let F := ℝ × Model 3
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let C := S.boundary e
    let v := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
    let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) C.val C.property.1 p.2 (v p.2 j)))
    let B' := fun i p => η (b₀ i p)
    let D₀ : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    ∀ L : Fin 4 → F → Quaternion ℝ,
    (∀ t y j, L j (t, σ y) = X U (t, y) j) →
    ∀ ρ : Quaternion ℝ →L[ℝ] Matrix2,
    (∀ q, ψ (ρ q) = q) →
    (∀ h, ρ (η h) = SU2HilbertTrace.toMatrix h) →
    ∀ t : ℝ, 1 < t → ∀ y : Y,
    ∀ R : PiLp 2 (fun _ : Fin 4 => Quaternion ℝ),
    (∀ D₄ : Model 4 ≃L[ℝ] F,
      let p := (t, σ y)
      let z := D₄.symm p
      let u := fun j => D₄.symm (D₀ j y)
      ∀ A₁ : Model 4 → Model 4 →L[ℝ] Matrix2,
      DifferentiableAt ℝ A₁ z →
      (∀ᶠ s in 𝓝 z, A₁ s (u 0) = ρ (L 0 (D₄ s))) →
      (∀ j, ∀ᶠ h : ℝ in 𝓝 0,
        A₁ (z + h • u 0) (u j) = ρ (B' j (t, y) + L j (p + h • D₀ 0 y))) →
      ∀ j, ρ (R j) = GaugeGeometry.matrixFormCurvature A₁ z (u 0) (u j)) →
    ‖R‖ ^ 2 ≤ 2 * (‖readOriginalFullCurvature S F₀ (c (endTimeCylinder K e (t, y))).val‖ ^ 2 / 2) := all_four_mixed_costs_use_one_actual_chart_and_one_curvature.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAllFourMixedCostsUseOneActualChartAndOneCurvature
