import KnotHolonomy.ProofExecution20261113.OriginalOneFixedQuaternionReadIsIsometricOnAllFourActualEndRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndSpatialTangent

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
open OriginalOneFixedQuaternionReadIsIsometricOnAllFourActualEndRows
open OriginalASDRegularSourcePRO002NativeEndSpatialTangent

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryActualEndFrameReadsTheSameBoundaryAndTheSameIncrement

universe u

/-- The temporal direction reads zero in the pullback of the boundary form. -/
private theorem temporal_boundary_value
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := disk) e p ∉ range (Completion.surfaceMap disk)) :
    let G := S.completion
    let x := ASDGeometry.endBoundaryPoint G e p hp
    let u : TangentSpace Completion.ambientEndModel p := (0, 1)
    (S.boundary e).val x (ASDGeometry.endSpatialVector G e p hp u) =
      SU2HilbertTrace.toMatrix 0 := by
  intro G x u
  have hproj : ASDGeometry.endSpatialVector G e p hp u = 0 :=
    same_original_end_spatial_tangent_is_the_actual_product_projection G e p hp u
  rw [hproj, map_zero, map_zero]

/-- Here the spatial slot is evaluated at the original boundary point, before
any transport or choice of a local chart. -/
private theorem spatial_boundary_value
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool)
    (y : EndBase K e) (s : Completion.PositiveTime)
    (d : TangentSpace (𝓡 3) y) :
    let G := S.completion
    let Γ := S.boundary e
    let p := (y.val, s)
    let hp := actual_boundary_cylinder_is_off_surface G e (y, s)
    let u : TangentSpace Completion.ambientEndModel p := (d, 0)
    Γ.val (ASDGeometry.endBoundaryPoint G e p hp)
      (ASDGeometry.endSpatialVector G e p hp u) =
      SU2HilbertTrace.toMatrix (SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) Γ.val Γ.property.1 y d)) := by
  intro G Γ p hp u
  have hproj : ASDGeometry.endSpatialVector G e p hp u = d :=
    same_original_end_spatial_tangent_is_the_actual_product_projection G e p hp u
  have hbase : ASDGeometry.endBoundaryPoint G e p hp = y := Subtype.ext rfl
  rw [hproj, hbase, SU2HilbertTrace.toMatrix_symm, GaugeGeometry.tangentFormToSU2_coe]

/-- A lift simultaneously matches the physical direction and its boundary
value. This lets us use the equation for C without assuming linearity of C. -/
private theorem lift_metric_row
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool)
    (y : EndBase K e) (s : Completion.PositiveTime) (i : Fin 4) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Y := EndBase K e
    let Γ := S.boundary e
    let v := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
    let b₀ : Fin 4 → Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j y => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) Γ.val Γ.property.1 y (v y j)))
    let p := (y.val, s)
    let hp := actual_boundary_cylinder_is_off_surface G e (y, s)
    ∃ u : TangentSpace Completion.ambientEndModel p,
      ASDGeometry.endVector G e p hp u = actualEndMetricFrame S e p hp 1 i ∧
      Γ.val (ASDGeometry.endBoundaryPoint G e p hp)
        (ASDGeometry.endSpatialVector G e p hp u) = SU2HilbertTrace.toMatrix (b₀ i y) := by
  intro G Y Γ v b₀ p hp
  cases i using Fin.cases with
  | zero =>
    refine ⟨(0, 1), ?_, ?_⟩
    · rfl
    · exact temporal_boundary_value S e p hp
  | succ j =>
    refine ⟨(v y j, 0), ?_, ?_⟩
    · simp only [actualEndMetricFrame, Fin.cons_succ]
      rfl
    · simp only [b₀, Fin.cons_succ]
      exact spatial_boundary_value S e y s (v y j)

/-- The one-slot notation in the matrix law uses the same input as the
constant function on Fin 1 in the four-row isometry. -/
private theorem single_input
    {V : Type*} (w : V) : (fun _ : Fin 1 => w) = ![w] := by
  funext j
  fin_cases j
  rfl

theorem every_actual_end_frame_reads_the_same_boundary_and_the_same_increment :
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
    let Yq := fun (q : NativeP S) (a : ASDAdjoint.Fiber E q) =>
      AdjointModelIdentification.modelIdentification.val
        (originalActualAdjointEndCoefficientLinear E e q a)
    ∀ ρ : Quaternion ℝ →L[ℝ] Matrix2,
    (∀ h, ρ (η h) = SU2HilbertTrace.toMatrix h) →
    (∀ y : Y, B₀ 0 y = 0) ∧
    ∀ t : ℝ, 1 < t → ∀ y : Y,
      let p := (y.val, r t)
      let hp := actual_boundary_cylinder_is_off_surface G e (y, r t)
      let q := ASDGeometry.endPoint G e p hp
      ∀ i : Fin 4,
        let w := actualEndMetricFrame S e p hp 1 i
        let a := U q ![w]
        X U (t, y) i = η (Yq q a) ∧
        ∀ C : ∀ q : NativeP S, TangentSpace (𝓡 4) q → Matrix2,
          (∀ u : TangentSpace Completion.ambientEndModel p,
            let V := ASDGeometry.endVector G e p hp u
            C q V =
              Γ.val (ASDGeometry.endBoundaryPoint G e p hp)
                (ASDGeometry.endSpatialVector G e p hp u) +
              SU2HilbertTrace.toMatrix (Yq q (U q ![V]))) →
          C q w = ρ (B₀ i y + X U (t, y) i) := by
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
  refine fun ρ hρ => ?_
  constructor
  · intro y
    exact map_zero η
  intro t ht y p hp q i w a
  have hread :=
    one_fixed_quaternion_read_is_isometric_on_all_four_actual_end_rows S hGeom hν e ψ hψ
  have hrow : X U (t, y) i = η (Yq q (U q (fun _ : Fin 1 => w))) :=
    (((hread.2 U).2 (t, y) ht).2 i).1
  have hX : X U (t, y) i = η (Yq q a) := by
    rw [single_input w] at hrow
    exact hrow
  refine ⟨hX, ?_⟩
  intro C hC
  obtain ⟨u, hu, hb⟩ := lift_metric_row S e y (r t) i
  have hw : ASDGeometry.endVector G e p hp u = w := hu
  have hboundary :
      Γ.val (ASDGeometry.endBoundaryPoint G e p hp)
        (ASDGeometry.endSpatialVector G e p hp u) = SU2HilbertTrace.toMatrix (b₀ i y) := hb
  have hpoint :
      C q (ASDGeometry.endVector G e p hp u) =
        Γ.val (ASDGeometry.endBoundaryPoint G e p hp)
          (ASDGeometry.endSpatialVector G e p hp u) +
        SU2HilbertTrace.toMatrix (Yq q (U q ![ASDGeometry.endVector G e p hp u])) :=
    hC u
  rw [hw, hboundary] at hpoint
  calc
    C q w = SU2HilbertTrace.toMatrix (b₀ i y) + SU2HilbertTrace.toMatrix (Yq q a) :=
      hpoint
    _ = ρ (η (b₀ i y)) + ρ (η (Yq q a)) :=
      congrArg₂ (· + ·) (hρ (b₀ i y)).symm (hρ (Yq q a)).symm
    _ = ρ (B₀ i y + X U (t, y) i) := by
      rw [map_add, hX]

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
    let Yq := fun (q : NativeP S) (a : ASDAdjoint.Fiber E q) =>
      AdjointModelIdentification.modelIdentification.val
        (originalActualAdjointEndCoefficientLinear E e q a)
    ∀ ρ : Quaternion ℝ →L[ℝ] Matrix2,
    (∀ h, ρ (η h) = SU2HilbertTrace.toMatrix h) →
    (∀ y : Y, B₀ 0 y = 0) ∧
    ∀ t : ℝ, 1 < t → ∀ y : Y,
      let p := (y.val, r t)
      let hp := actual_boundary_cylinder_is_off_surface G e (y, r t)
      let q := ASDGeometry.endPoint G e p hp
      ∀ i : Fin 4,
        let w := actualEndMetricFrame S e p hp 1 i
        let a := U q ![w]
        X U (t, y) i = η (Yq q a) ∧
        ∀ C : ∀ q : NativeP S, TangentSpace (𝓡 4) q → Matrix2,
          (∀ u : TangentSpace Completion.ambientEndModel p,
            let V := ASDGeometry.endVector G e p hp u
            C q V =
              Γ.val (ASDGeometry.endBoundaryPoint G e p hp)
                (ASDGeometry.endSpatialVector G e p hp u) +
              SU2HilbertTrace.toMatrix (Yq q (U q ![V]))) →
          C q w = ρ (B₀ i y + X U (t, y) i) := every_actual_end_frame_reads_the_same_boundary_and_the_same_increment.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryActualEndFrameReadsTheSameBoundaryAndTheSameIncrement
