import KnotHolonomy.ProofExecution20261113.OriginalEveryActualEndFrameReadsTheSameBoundaryAndTheSameIncrement
import KnotHolonomy.ProofExecution20261113.OriginalOneColourReadsBothTheEndColumnAndItsLiteralCartanCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions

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
open OriginalEveryActualEndFrameReadsTheSameBoundaryAndTheSameIncrement
open OriginalOneColourReadsBothTheEndColumnAndItsLiteralCartanCurvature
open OriginalASDPerturbedCoreHasItsActualEndRestrictions

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSelectedEndRestrictionHasExactlyThoseThreeSpatialRows

universe u

theorem the_selected_end_restriction_has_exactly_those_three_spatial_rows :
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
    ∀ α : CobordismPerturbations.ConnectionCore S,
    let U := α.val.val
    let Γ := S.boundary e
    let v := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
    let b₀ : Fin 4 → Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j y => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) Γ.val Γ.property.1 y (v y j)))
    let B₀ := fun i y => η (b₀ i y)
    ∀ ρ : Quaternion ℝ →L[ℝ] Matrix2,
    (∀ h, ρ (η h) = SU2HilbertTrace.toMatrix h) →
    ∀ R₁ : CobordismPerturbations.EndRestrictionOutput S
      (CobordismPerturbations.coreConnection S α),
    ∀ (t : ℝ) (ht : 1 < t),
      let hr : 1 < (r t).val := ht.trans_le (le_max_right 1 t)
      let Z := R₁.connection e (r t) hr
      ∀ (y : Y) (i : Fin 3),
        ρ (B₀ i.succ y + X U (t, y) i.succ) = Z.val y (v y i) ∧
        B₀ i.succ y + X U (t, y) i.succ = ψ (Z.val y (v y i)) := by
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
  refine fun α => ?_
  let U := α.val.val
  let Γ := S.boundary e
  let v := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
  let b₀ : Fin 4 → Y → SU2HilbertTrace.HilbertSU2 :=
    Fin.cons (fun _ => 0) (fun j y => SU2HilbertTrace.toActual.symm
      (GaugeGeometry.tangentFormToSU2 (𝓡 3) Γ.val Γ.property.1 y (v y j)))
  let B₀ := fun i y => η (b₀ i y)
  let Yq := fun (q : NativeP S) (a : ASDAdjoint.Fiber E q) =>
    AdjointModelIdentification.modelIdentification.val
      (originalActualAdjointEndCoefficientLinear E e q a)
  refine fun ρ hρ R₁ t ht => ?_
  intro hr Z y i
  obtain ⟨R₀, h₀⟩ :=
    the_original_perturbed_core_has_its_actual_end_restrictions S hGeom α
  have heq : R₀.connection e (r t) hr = Z :=
    R₁.unique e (r t) hr _ (R₀.equation e (r t) hr)
  let p := (y.val, r t)
  let hp := actual_boundary_cylinder_is_off_surface G e (y, r t)
  let q := ASDGeometry.endPoint G e p hp
  let u : TangentSpace Completion.ambientEndModel p := (v y i, 0)
  let w := ASDGeometry.endVector G e p hp u
  let a := U q ![w]
  have hy : ASDGeometry.endBoundaryPoint G e p hp = y := Subtype.ext rfl
  have hu : ASDGeometry.endSpatialVector G e p hp u = v y i :=
    OriginalASDRegularSourcePRO002NativeEndSpatialTangent.same_original_end_spatial_tangent_is_the_actual_product_projection
      G e p hp u
  have hw : actualEndMetricFrame S e p hp 1 i.succ = w := by
    simp only [actualEndMetricFrame, Fin.cons_succ, w, u, v]
    rfl
  let D := Z.val y (v y i) - Γ.val y (v y i)
  let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
  have hact (s : E.Fiber q) :
      op D (ASDReference.endCoefficient E e q s) =
        ASDReference.endCoefficient E e q (ASDAdjoint.AdjointFiber.toEnd _ a s) := by
    have hs := h₀ e (r t) hr p rfl hp u rfl s
    dsimp only at hs
    rw [hu, hy, heq] at hs
    exact hs
  have hcolour :=
    one_colour_reads_both_the_end_column_and_its_literal_cartan_curvature S e hGeom ψ hψ
  have hd : D = SU2HilbertTrace.toMatrix (Yq q a) :=
    (hcolour.1 q ⟨r t, y, rfl⟩ a).2.2 D hact
  have hrows :=
    every_actual_end_frame_reads_the_same_boundary_and_the_same_increment
      S hGeom hν e ψ hψ α ρ hρ
  have hx : X U (t, y) i.succ = η (Yq q a) := by
    have hx' : X U (t, y) i.succ =
        η (Yq q (U q ![actualEndMetricFrame S e p hp 1 i.succ])) :=
      (hrows.2 t ht y i.succ).1
    rw [hw] at hx'
    exact hx'
  have hb : SU2HilbertTrace.toMatrix (b₀ i.succ y) = Γ.val y (v y i) := by
    simp only [b₀, Fin.cons_succ, SU2HilbertTrace.toMatrix_symm,
      GaugeGeometry.tangentFormToSU2_coe]
  have hsum : SU2HilbertTrace.toMatrix (b₀ i.succ y) +
      SU2HilbertTrace.toMatrix (Yq q a) = Z.val y (v y i) := by
    rw [hb, ← hd, add_comm]
    exact sub_add_cancel _ _
  rw [hx]
  constructor
  · change ρ (η (b₀ i.succ y) + η (Yq q a)) = _
    rw [map_add, hρ, hρ]
    exact hsum
  · exact (map_add ψ _ _).symm.trans (congrArg ψ hsum)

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
    ∀ α : CobordismPerturbations.ConnectionCore S,
    let U := α.val.val
    let Γ := S.boundary e
    let v := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
    let b₀ : Fin 4 → Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j y => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) Γ.val Γ.property.1 y (v y j)))
    let B₀ := fun i y => η (b₀ i y)
    ∀ ρ : Quaternion ℝ →L[ℝ] Matrix2,
    (∀ h, ρ (η h) = SU2HilbertTrace.toMatrix h) →
    ∀ R₁ : CobordismPerturbations.EndRestrictionOutput S
      (CobordismPerturbations.coreConnection S α),
    ∀ (t : ℝ) (ht : 1 < t),
      let hr : 1 < (r t).val := ht.trans_le (le_max_right 1 t)
      let Z := R₁.connection e (r t) hr
      ∀ (y : Y) (i : Fin 3),
        ρ (B₀ i.succ y + X U (t, y) i.succ) = Z.val y (v y i) ∧
        B₀ i.succ y + X U (t, y) i.succ = ψ (Z.val y (v y i)) := the_selected_end_restriction_has_exactly_those_three_spatial_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSelectedEndRestrictionHasExactlyThoseThreeSpatialRows
