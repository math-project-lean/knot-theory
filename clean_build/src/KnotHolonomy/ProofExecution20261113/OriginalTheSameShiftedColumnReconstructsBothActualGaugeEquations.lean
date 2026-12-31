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
open CovariantSobolev CobordismPerturbations
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open OriginalASDRegularSourcePRO002NativeEndJointNorm
open Pro002Resume.OriginalEndJointRankOneCoefficients
open OriginalEveryShiftedEndColumnHasItsActualRankOneValue

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameShiftedColumnReconstructsBothActualGaugeEquations

universe u

theorem the_same_shifted_column_reconstructs_both_actual_gauge_equations :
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
    ∀ (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    ActualUncutEndRead S e c →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c x).val = endTimeProduct K e x) →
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
    let R' := originalActualAdjointEndCoefficientLinear S.bundle e
    let Cend := S.boundary e
    let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
    let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) Cend.val Cend.property.1 p.2 (v₀ p.2 j)))
    let B' := fun k p => η (b₀ k p)
    let A' := fun (A : ASDAdjoint.CovariantTensor E 1) k p => B' k p + X A p k
    let H := ASDAdjoint.CovariantTensor E 1
    ∀ (O : Set (Model 4)) (Q₀ : Model 4 → P) (f : P → P)
      (π₀ : Model 4 → ℝ × Y) (w : Model 4 → Fin 4 → Model 4)
      (M : Model 4 → Matrix (Fin 4) (Fin 4) ℝ) (A h : H)
      (Bc C₀ : Fin 4 → Model 4 → Quaternion ℝ)
      (frame : Model 4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
      (F₀ : Fin 4 → Model 4 → ASDAdjoint.AdjointModel),
      IsOpen O →
      (∀ z ∈ O,
        let p := Q₀ z
        f p ∈ U ∧ θ (f p) = π₀ z ∧ (π₀ z).2 = (θ p).2 ∧
        ∀ j, R' p (originalActualAdjointTensorPullback S.bundle S.adjoint e f A p ![w z j]) =
          ∑ k, M z k j • R' (f p) (A (f p) ![Fₖ (f p) k])) →
      (∀ᵐ z ∂volume.restrict O,
        h (Q₀ z) = originalActualAdjointTensorPullback S.bundle S.adjoint e f A (Q₀ z)) →
      (∀ᵐ z ∂volume.restrict O, ∀ j,
        C₀ j z + (∑ k, M z k j • frame z (B' k (θ (Q₀ z)))) = Bc j z ∧
        ∀ X' : Fin 4 → ASDAdjoint.AdjointModel,
          R' (Q₀ z) (h (Q₀ z) ![w z j]) = ∑ k, M z k j • X' k →
          C₀ j z + (∑ k, M z k j • frame z
            (B' k (θ (Q₀ z)) + ψ (ASDAdjoint.modelMatrix (X' k)))) =
              ψ (ASDAdjoint.modelMatrix (F₀ j z))) →
      ∀ᵐ z ∂volume.restrict O, ∀ j,
        C₀ j z + (∑ k, M z k j • frame z (B' k (π₀ z))) = Bc j z ∧
        C₀ j z + (∑ k, M z k j • frame z (A' A k (π₀ z))) =
          ψ (ASDAdjoint.modelMatrix (F₀ j z)) := by
  intro K disk ν omega S hGeom hν e ψ hψ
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
  intro _G _E _P _eta _Y _r _row _X c hc θ hθ F Iend σ Fcols U χend dχend Fₖ R' Cend v₀ b₀ B' A' H
    O Q₀ f π₀ w M A h Bc C₀ frame F₀ hO hpoint hpull hgauge
  have hcolumns := (every_shifted_end_column_has_its_actual_rank_one_value
    S hGeom hν e ψ hψ c hc θ hθ).2
  filter_upwards [ae_restrict_mem hO.measurableSet, hpull, hgauge] with z hz hh hg
  let p := Q₀ z
  obtain ⟨hu, hπ, hbase, hM⟩ := hpoint z hz
  let D : Fin 4 → ASDAdjoint.AdjointModel :=
    fun k => R' (f p) (A (f p) ![Fₖ (f p) k])
  have hsame : (θ p).2 = (θ (f p)).2 :=
    hbase.symm.trans (congrArg Prod.snd hπ.symm)
  have hpair (k : Fin 4) :
      B' k (π₀ z) = B' k (θ p) ∧
      A' A k (π₀ z) = B' k (θ p) + ψ (ASDAdjoint.modelMatrix (D k)) := by
    obtain ⟨hb, ha⟩ := ((hcolumns (f p) hu).2 A k).2 (θ p) hsame
    exact ⟨(congrArg (B' k) hπ.symm).trans hb.symm,
      (congrArg (A' A k) hπ.symm).trans ha⟩
  intro j
  have hd : R' p (h p ![w z j]) = ∑ k, M z k j • D k := by
    change R' (Q₀ z) (h (Q₀ z) ![w z j]) = _
    rw [hh]
    exact hM j
  constructor
  · refine Eq.trans ?_ (hg j).1
    apply congrArg (fun x => C₀ j z + x)
    refine Finset.sum_congr rfl ?_
    intro k _
    exact congrArg (fun x => M z k j • frame z x) (hpair k).1
  · refine Eq.trans ?_ ((hg j).2 D hd)
    apply congrArg (fun x => C₀ j z + x)
    refine Finset.sum_congr rfl ?_
    intro k _
    exact congrArg (fun x => M z k j • frame z x) (hpair k).2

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
    ∀ (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    ActualUncutEndRead S e c →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c x).val = endTimeProduct K e x) →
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
    let R' := originalActualAdjointEndCoefficientLinear S.bundle e
    let Cend := S.boundary e
    let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
    let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) Cend.val Cend.property.1 p.2 (v₀ p.2 j)))
    let B' := fun k p => η (b₀ k p)
    let A' := fun (A : ASDAdjoint.CovariantTensor E 1) k p => B' k p + X A p k
    let H := ASDAdjoint.CovariantTensor E 1
    ∀ (O : Set (Model 4)) (Q₀ : Model 4 → P) (f : P → P)
      (π₀ : Model 4 → ℝ × Y) (w : Model 4 → Fin 4 → Model 4)
      (M : Model 4 → Matrix (Fin 4) (Fin 4) ℝ) (A h : H)
      (Bc C₀ : Fin 4 → Model 4 → Quaternion ℝ)
      (frame : Model 4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
      (F₀ : Fin 4 → Model 4 → ASDAdjoint.AdjointModel),
      IsOpen O →
      (∀ z ∈ O,
        let p := Q₀ z
        f p ∈ U ∧ θ (f p) = π₀ z ∧ (π₀ z).2 = (θ p).2 ∧
        ∀ j, R' p (originalActualAdjointTensorPullback S.bundle S.adjoint e f A p ![w z j]) =
          ∑ k, M z k j • R' (f p) (A (f p) ![Fₖ (f p) k])) →
      (∀ᵐ z ∂volume.restrict O,
        h (Q₀ z) = originalActualAdjointTensorPullback S.bundle S.adjoint e f A (Q₀ z)) →
      (∀ᵐ z ∂volume.restrict O, ∀ j,
        C₀ j z + (∑ k, M z k j • frame z (B' k (θ (Q₀ z)))) = Bc j z ∧
        ∀ X' : Fin 4 → ASDAdjoint.AdjointModel,
          R' (Q₀ z) (h (Q₀ z) ![w z j]) = ∑ k, M z k j • X' k →
          C₀ j z + (∑ k, M z k j • frame z
            (B' k (θ (Q₀ z)) + ψ (ASDAdjoint.modelMatrix (X' k)))) =
              ψ (ASDAdjoint.modelMatrix (F₀ j z))) →
      ∀ᵐ z ∂volume.restrict O, ∀ j,
        C₀ j z + (∑ k, M z k j • frame z (B' k (π₀ z))) = Bc j z ∧
        C₀ j z + (∑ k, M z k j • frame z (A' A k (π₀ z))) =
          ψ (ASDAdjoint.modelMatrix (F₀ j z)) := the_same_shifted_column_reconstructs_both_actual_gauge_equations.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameShiftedColumnReconstructsBothActualGaugeEquations
