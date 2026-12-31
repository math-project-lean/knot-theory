import KnotHolonomy.ProofExecution20261113.OriginalOneTimeLineAndOneConstantColumnReadAllTheMixedCurvature
import KnotHolonomy.ProofExecution20261113.OriginalTheSmoothSampleSuppliesItsTwoRowsAndTheEntireOpenLineWitness
import KnotHolonomy.ProofExecution20261113.OriginalTheSameUncutClockGivesTheActualSmoothInverseOnBothEnds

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
open OriginalOneTimeLineAndOneConstantColumnReadAllTheMixedCurvature
open OriginalTheSmoothSampleSuppliesItsTwoRowsAndTheEntireOpenLineWitness
open OriginalTheSameUncutClockGivesTheActualSmoothInverseOnBothEnds

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOneSmoothEndSampleReadsTheWholeNativeMixedRow

universe u

theorem the_one_smooth_end_sample_reads_the_whole_native_mixed_row :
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
    ∀ U : ASDAdjoint.CovariantTensor E 1,
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U →
    ∀ a b : ℝ, 2 < a → a < b →
    ∀ h : Y → SU2, ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun x => (h x).val) →
    let T := ↥Completion.PositiveTime
    let F := ℝ × Model 3
    let I := 𝓘(ℝ, F)
    let B := Y × T
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let Λ := fun p : B => (p.2.val, σ p.1)
    let D := Ioi (1 : ℝ) ×ˢ range σ
    ∃ τ : Model 3 → Y,
      LeftInverse τ σ ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ τ (range σ) ∧
      let κ := fun z : F =>
        (τ z.2, (⟨max 1 z.1, by
          change 0 < max (1 : ℝ) z.1
          exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩ : T))
      ContMDiffOn I Completion.ambientEndModel ∞ κ D ∧
      (∀ z ∈ D, Λ (κ z) = z) ∧
      let β := fun z => actualEndRankOneCoefficients E e (ν : ℝ) 1 U (κ z)
      let L := fun (j : Fin 4) (z : F) => η (β z j)
      let φ := fun z => SU2HilbertTrace.toMatrix (β z 0)
      (∀ j : Fin 4, ContDiffOn ℝ ∞ (L j) D) ∧
      (∀ t y j, L j (t, σ y) = X U (t, y) j) ∧
      ContDiffOn ℝ ∞ φ D ∧
      (∀ z ∈ D, φ z ∈ su2) ∧
      let D' := Ioo 2 (b + 1) ×ˢ range σ
      ∃ g : F → SU2,
        let G' := fun z => ψ (g z).val
        ContDiffOn ℝ ∞ (fun z => (g z).val) D' ∧
        ContDiffOn ℝ ∞ G' D' ∧
        (∀ z, ‖G' z‖ = 1) ∧
        (∀ y, g (b, σ y) = h y) ∧
        (∀ z ∈ D', fderiv ℝ G' z (1, 0) = G' z * L 0 z) ∧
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
        let ξ := fun p : ℝ × Y => (p.1, σ p.2)
        let R (p : ℝ × Y) : PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
          WithLp.toLp 2 (fun j =>
            fderiv ℝ G' (ξ p) (D₀ j p.2) + B' j p * G' (ξ p) -
              G' (ξ p) * (B' j p + L j (ξ p)))
        let curv (p : ℝ × Y) : PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
          WithLp.toLp 2 (fun j =>
            fderiv ℝ (L j) (ξ p) (1, 0) - fderiv ℝ (L 0) (ξ p) (D₀ j p.2) +
              L 0 (ξ p) * (B' j p + L j (ξ p)) - (B' j p + L j (ξ p)) * L 0 (ξ p))
        ContinuousOn R (Icc a b ×ˢ univ) ∧ ContinuousOn curv (Icc a b ×ˢ univ) ∧
        Continuous (fun y => R (b, y)) ∧
          (∀ x : Y, ∃ (A₁ B₁ : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
            (w : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
            (U : Set (EuclideanSpace ℝ (Fin 4))),
            IsOpen U ∧
            (∀ z ∈ U, ∀ j, ContDiffAt ℝ 1 (A₁ j) z) ∧
            (∀ z ∈ U, ∀ j, ContDiffAt ℝ 1 (B₁ j) z) ∧
            (∀ z ∈ U, ContDiffAt ℝ 2 w z) ∧
            let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
            let d := fun (i : Fin 4) (φ : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
              (y : EuclideanSpace ℝ (Fin 4)) => fderiv ℝ φ y (e i)
            let r := fun j y => d j w y + B₁ j y * w y - w y * A₁ j y
            (∀ y ∈ U, ‖w y‖ = 1) ∧
            (∀ y ∈ U, B₁ 0 y = 0) ∧
            (∀ y ∈ U, ∀ j, d 0 (B₁ j) y = 0) ∧
            (∀ y ∈ U, r 0 y = 0) ∧
            let cost := fun (Z : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
              (y : EuclideanSpace ℝ (Fin 4)) i j =>
              d i (Z j) y - d j (Z i) y + Z i y * Z j y - Z j y * Z i y
            let ℓ := fun t : ℝ => t • e 0
            ∀ t ∈ Icc a b, ℓ t ∈ U ∧ ∀ j : Fin 4,
              R (t, x) j = r j (ℓ t) ∧ curv (t, x) j = cost A₁ (ℓ t) 0 j) ∧
        ∃ ρ : Quaternion ℝ →L[ℝ] Matrix2,
          (∀ q, ψ (ρ q) = q) ∧
          (∀ M ∈ su2, ρ (ψ M) = M) ∧
          (∀ k : SU2HilbertTrace.HilbertSU2,
            ρ (η k) = SU2HilbertTrace.toMatrix k ∧ ‖η k‖ = ‖k‖) ∧
          ∀ (D₄ : Model 4 ≃L[ℝ] F) (t : ℝ), t ∈ Icc a b → ∀ y : Y,
          let p := (t, σ y)
          let z := D₄.symm p
          let u := fun j => D₄.symm (D₀ j y)
          ∀ A : Model 4 → Model 4 →L[ℝ] Matrix2,
          DifferentiableAt ℝ A z →
          (∀ᶠ s in 𝓝 z, A s (u 0) = ρ (L 0 (D₄ s))) →
          (∀ j, ∀ᶠ h : ℝ in 𝓝 0,
            A (z + h • u 0) (u j) = ρ (B' j (t, y) + L j (p + h • D₀ 0 y))) →
          ∀ j, ρ (curv (t, y) j) = GaugeGeometry.matrixFormCurvature A z (u 0) (u j) ∧
            (∀ k : SU2HilbertTrace.HilbertSU2,
              GaugeGeometry.matrixFormCurvature A z (u 0) (u j) = SU2HilbertTrace.toMatrix k →
              curv (t, y) j = η k ∧ ‖curv (t, y) j‖ = ‖k‖) := by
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
  refine fun c hc θ hθ U hU a b ha hab h hh => ?_
  intro T F I B σ Λ D
  obtain ⟨τ, hleft, hτ, hκ, hD, hL, hX, hφ, hsu, g, hg, hG, hn, hinit, ht,
      hR, hcurv, hend, hlines⟩ :=
    the_smooth_sample_supplies_its_two_rows_and_the_entire_open_line_witness
      S hGeom hν e ψ hψ c hc θ hθ U hU a b ha hab h hh
  refine ⟨τ, hleft, hτ, ?_⟩
  intro κ
  refine ⟨hκ, hD, ?_⟩
  intro β L φ
  refine ⟨hL, hX, hφ, hsu, ?_⟩
  intro D'
  refine ⟨g, ?_⟩
  intro G'
  refine ⟨hg, hG, hn, hinit, ht, ?_⟩
  intro C v b₀ B' D₀ ξ R curv
  refine ⟨hR, hcurv, hend, hlines, ?_⟩
  obtain ⟨ρ, hread, hlie, hcolour, hmixed⟩ :=
    one_time_line_and_one_constant_column_read_all_the_mixed_curvature ψ hψ
  refine ⟨ρ, hread, hlie, hcolour, ?_⟩
  obtain ⟨_, ho, _⟩ :=
    the_same_uncut_clock_gives_the_actual_smooth_inverse_on_both_ends S e c hc θ hθ
  have hopen : IsOpen D := isOpen_Ioi.prod ho
  intro D₄ t htab y p z u A hA hlocal hline
  have hp : p ∈ D := by
    have ht1 : (1 : ℝ) < t :=
      lt_of_lt_of_le (lt_trans (by norm_num : (1 : ℝ) < 2) ha) htab.1
    exact ⟨ht1, ⟨y, rfl⟩⟩
  have hdiff : ∀ j, DifferentiableAt ℝ (L j) p := by
    intro j
    have hs : ContDiffAt ℝ ∞ (L j) p := (hL j).contDiffAt (hopen.mem_nhds hp)
    exact hs.differentiableAt (by simp)
  have htime : D₀ 0 y = (1, 0) := by simp [D₀]
  have hzero : B' 0 (t, y) = 0 := map_zero (ψ.comp SU2HilbertTrace.toMatrix)
  exact hmixed D₄ p (fun j => D₀ j y) (fun j => B' j (t, y)) L A
    htime hzero hdiff hA hlocal hline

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
    ∀ U : ASDAdjoint.CovariantTensor E 1,
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U →
    ∀ a b : ℝ, 2 < a → a < b →
    ∀ h : Y → SU2, ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun x => (h x).val) →
    let T := ↥Completion.PositiveTime
    let F := ℝ × Model 3
    let I := 𝓘(ℝ, F)
    let B := Y × T
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let Λ := fun p : B => (p.2.val, σ p.1)
    let D := Ioi (1 : ℝ) ×ˢ range σ
    ∃ τ : Model 3 → Y,
      LeftInverse τ σ ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ τ (range σ) ∧
      let κ := fun z : F =>
        (τ z.2, (⟨max 1 z.1, by
          change 0 < max (1 : ℝ) z.1
          exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩ : T))
      ContMDiffOn I Completion.ambientEndModel ∞ κ D ∧
      (∀ z ∈ D, Λ (κ z) = z) ∧
      let β := fun z => actualEndRankOneCoefficients E e (ν : ℝ) 1 U (κ z)
      let L := fun (j : Fin 4) (z : F) => η (β z j)
      let φ := fun z => SU2HilbertTrace.toMatrix (β z 0)
      (∀ j : Fin 4, ContDiffOn ℝ ∞ (L j) D) ∧
      (∀ t y j, L j (t, σ y) = X U (t, y) j) ∧
      ContDiffOn ℝ ∞ φ D ∧
      (∀ z ∈ D, φ z ∈ su2) ∧
      let D' := Ioo 2 (b + 1) ×ˢ range σ
      ∃ g : F → SU2,
        let G' := fun z => ψ (g z).val
        ContDiffOn ℝ ∞ (fun z => (g z).val) D' ∧
        ContDiffOn ℝ ∞ G' D' ∧
        (∀ z, ‖G' z‖ = 1) ∧
        (∀ y, g (b, σ y) = h y) ∧
        (∀ z ∈ D', fderiv ℝ G' z (1, 0) = G' z * L 0 z) ∧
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
        let ξ := fun p : ℝ × Y => (p.1, σ p.2)
        let R (p : ℝ × Y) : PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
          WithLp.toLp 2 (fun j =>
            fderiv ℝ G' (ξ p) (D₀ j p.2) + B' j p * G' (ξ p) -
              G' (ξ p) * (B' j p + L j (ξ p)))
        let curv (p : ℝ × Y) : PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
          WithLp.toLp 2 (fun j =>
            fderiv ℝ (L j) (ξ p) (1, 0) - fderiv ℝ (L 0) (ξ p) (D₀ j p.2) +
              L 0 (ξ p) * (B' j p + L j (ξ p)) - (B' j p + L j (ξ p)) * L 0 (ξ p))
        ContinuousOn R (Icc a b ×ˢ univ) ∧ ContinuousOn curv (Icc a b ×ˢ univ) ∧
        Continuous (fun y => R (b, y)) ∧
          (∀ x : Y, ∃ (A₁ B₁ : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
            (w : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
            (U : Set (EuclideanSpace ℝ (Fin 4))),
            IsOpen U ∧
            (∀ z ∈ U, ∀ j, ContDiffAt ℝ 1 (A₁ j) z) ∧
            (∀ z ∈ U, ∀ j, ContDiffAt ℝ 1 (B₁ j) z) ∧
            (∀ z ∈ U, ContDiffAt ℝ 2 w z) ∧
            let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
            let d := fun (i : Fin 4) (φ : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
              (y : EuclideanSpace ℝ (Fin 4)) => fderiv ℝ φ y (e i)
            let r := fun j y => d j w y + B₁ j y * w y - w y * A₁ j y
            (∀ y ∈ U, ‖w y‖ = 1) ∧
            (∀ y ∈ U, B₁ 0 y = 0) ∧
            (∀ y ∈ U, ∀ j, d 0 (B₁ j) y = 0) ∧
            (∀ y ∈ U, r 0 y = 0) ∧
            let cost := fun (Z : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
              (y : EuclideanSpace ℝ (Fin 4)) i j =>
              d i (Z j) y - d j (Z i) y + Z i y * Z j y - Z j y * Z i y
            let ℓ := fun t : ℝ => t • e 0
            ∀ t ∈ Icc a b, ℓ t ∈ U ∧ ∀ j : Fin 4,
              R (t, x) j = r j (ℓ t) ∧ curv (t, x) j = cost A₁ (ℓ t) 0 j) ∧
        ∃ ρ : Quaternion ℝ →L[ℝ] Matrix2,
          (∀ q, ψ (ρ q) = q) ∧
          (∀ M ∈ su2, ρ (ψ M) = M) ∧
          (∀ k : SU2HilbertTrace.HilbertSU2,
            ρ (η k) = SU2HilbertTrace.toMatrix k ∧ ‖η k‖ = ‖k‖) ∧
          ∀ (D₄ : Model 4 ≃L[ℝ] F) (t : ℝ), t ∈ Icc a b → ∀ y : Y,
          let p := (t, σ y)
          let z := D₄.symm p
          let u := fun j => D₄.symm (D₀ j y)
          ∀ A : Model 4 → Model 4 →L[ℝ] Matrix2,
          DifferentiableAt ℝ A z →
          (∀ᶠ s in 𝓝 z, A s (u 0) = ρ (L 0 (D₄ s))) →
          (∀ j, ∀ᶠ h : ℝ in 𝓝 0,
            A (z + h • u 0) (u j) = ρ (B' j (t, y) + L j (p + h • D₀ 0 y))) →
          ∀ j, ρ (curv (t, y) j) = GaugeGeometry.matrixFormCurvature A z (u 0) (u j) ∧
            (∀ k : SU2HilbertTrace.HilbertSU2,
              GaugeGeometry.matrixFormCurvature A z (u 0) (u j) = SU2HilbertTrace.toMatrix k →
              curv (t, y) j = η k ∧ ‖curv (t, y) j‖ = ‖k‖) := the_one_smooth_end_sample_reads_the_whole_native_mixed_row.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheOneSmoothEndSampleReadsTheWholeNativeMixedRow
