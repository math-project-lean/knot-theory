import KnotHolonomy.ProofExecution20261113.OriginalTheOneMatrixTransportGivesItsWholeQuaternionTimeRow
import KnotHolonomy.ProofExecution20261113.OriginalTheSameUncutClockGivesTheActualSmoothInverseOnBothEnds
import Pro002Resume.OriginalEndJointRankOneCoefficients

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 380000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

open Set Function Bundle Manifold
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise EuclideanSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalTheSameUncutClockGivesTheActualSmoothInverseOnBothEnds
open OriginalTheOneMatrixTransportGivesItsWholeQuaternionTimeRow
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndJointRankOneCoefficients

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualRankOneRowsTransportOnTheOneOpenEndChart

universe u

theorem the_actual_rank_one_rows_transport_on_the_one_open_end_chart :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega)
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
    ∀ b : ℝ, 2 < b →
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
        (∀ z ∈ D', fderiv ℝ G' z (1, 0) = G' z * L 0 z) := by
  intro K disk ν omega S hν e ψ hψ G E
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
  refine fun c hc θ hθ U hU b hb h hh => ?_
  intro T F I B σ Λ D
  obtain ⟨_, ho, _, _, τ, hleft, hτ, hκ, _, hD, _⟩ :=
    the_same_uncut_clock_gives_the_actual_smooth_inverse_on_both_ends S e c hc θ hθ
  refine ⟨τ, hleft, hτ, ?_⟩
  intro κ
  refine ⟨hκ, hD, ?_⟩
  intro β L φ
  have hcoeff := original_rank_one_end_coefficients_are_jointly_smooth
    E S.adjoint e hν.ne' 1 U hU
  have hβ : ContDiffOn ℝ ∞ β D :=
    contMDiffOn_iff_contDiffOn.mp (hcoeff.comp_contMDiffOn hκ)
  have hj (j : Fin 4) : ContDiffOn ℝ ∞ (fun z => β z j) D := by
    let projRow : SU2OneForm.RealForm →L[ℝ] SU2HilbertTrace.HilbertSU2 :=
      PiLp.proj 2 (fun _ : Fin 4 => SU2HilbertTrace.HilbertSU2) j
    exact projRow.contDiff.comp_contDiffOn hβ
  have hL (j : Fin 4) : ContDiffOn ℝ ∞ (L j) D :=
    η.contDiff.comp_contDiffOn (hj j)
  have hφ : ContDiffOn ℝ ∞ φ D :=
    SU2HilbertTrace.toMatrix.contDiff.comp_contDiffOn (hj 0)
  have hLie (z : F) (_hz : z ∈ D) : φ z ∈ su2 :=
    (SU2HilbertTrace.toActual (β z 0)).property
  refine ⟨hL, ?_, hφ, hLie, ?_⟩
  · intro t y j
    change η (actualEndRankOneCoefficients E e (ν : ℝ) 1 U (τ (σ y), r t) j) =
      η (actualEndRankOneCoefficients E e (ν : ℝ) 1 U (y, r t) j)
    rw [hleft y]
  · intro D'
    have hhτ : ContDiffOn ℝ ∞ (fun x => (h (τ x)).val) (range σ) :=
      contMDiffOn_iff_contDiffOn.mp (hh.comp_contMDiffOn hτ)
    obtain ⟨g, hg, hG, hnorm, hinit, hrow, _⟩ :=
      the_one_matrix_transport_gives_its_whole_quaternion_time_row
        (Model 3) (range σ) b φ ψ hψ ho hb hφ hLie (h ∘ τ) hhτ
    refine ⟨g, hg, hG, hnorm, ?_, hrow⟩
    intro y
    exact (hinit (σ y) ⟨y, rfl⟩).trans (congrArg h (hleft y))

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega)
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
    ∀ b : ℝ, 2 < b →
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
        (∀ z ∈ D', fderiv ℝ G' z (1, 0) = G' z * L 0 z) := the_actual_rank_one_rows_transport_on_the_one_open_end_chart.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualRankOneRowsTransportOnTheOneOpenEndChart
