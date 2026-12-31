import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndRankOneRead
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeHilbert
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection

noncomputable section
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndBoundaryRankOneRead
universe u


/-- Exact continuous linear split of a full first tensor into its temporal
color and spatial one-form. -/
def timeSpatialEquiv (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    ((E × ℝ) →L[ℝ] F) ≃L[ℝ] F × (E →L[ℝ] F) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun f => (f (0,1), f.comp (ContinuousLinearMap.inl ℝ E ℝ))
      invFun := fun c => c.2.coprod (ContinuousLinearMap.toSpanSingleton ℝ c.1)
      left_inv := by
        intro f
        apply ContinuousLinearMap.ext
        intro u
        change f (u.1,0) + u.2 • f (0,1) = f u
        rw [← map_smul, ← map_add]
        congr 1
        apply Prod.ext <;> simp
      right_inv := by
        intro c
        apply Prod.ext
        · simp
        · apply ContinuousLinearMap.ext
          intro v
          simp
      map_add' := by
        intro f g
        apply Prod.ext
        · rfl
        · apply ContinuousLinearMap.ext
          intro v
          rfl
      map_smul' := by
        intro c f
        apply Prod.ext
        · rfl
        · apply ContinuousLinearMap.ext
          intro v
          rfl }

/-- The actual full native end tensor has the same boundary extended fiber
read and inverse, and hence the literal original boundary-coordinate norm.
This is a pointwise read: no H1 graph or native inverse admission is asserted. -/
theorem same_original_full_end_tensor_has_its_boundary_extended_fiber_read
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hν : 0 < (ν : ℝ)) (side : Bool)
    (p : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (K := K) (d := disk) side p ∉
      Set.range (Completion.surfaceMap disk)) :
    let P := ASDGeometry.Complement S.completion
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let q := ASDGeometry.endPoint S.completion side p hp
    let I := AdjointModelIdentification.modelIdentification.val
    let L := originalActualAdjointEndCoefficientLinear S.bundle side q
    let V := EuclideanSpace ℝ (Fin 4)
    let W := TangentSpace Completion.ambientEndModel p
    let F := ASDAdjoint.Fiber S.bundle q
    let A1 := ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V) F
    let Kb := ASDGeometry.endKnot (K := K) side
    let b := ASDGeometry.endBoundaryPoint S.completion side p hp
    ∃ R : A1 ≃L[ℝ] FixedCone.ExtendedFiber Kb b,
      (∀ a, (R a).1 = I (L (a (fun _ =>
        ASDGeometry.endVector S.completion side p hp (0,1))))) ∧
      (∀ a v, (R a).2 v = I (L (a (fun _ =>
        ASDGeometry.endVector S.completion side p hp (v,0))))) ∧
      (∀ c u, I (L ((R.symm c) (fun _ =>
        ASDGeometry.endVector S.completion side p hp u))) = u.2 • c.1 + c.2 u.1) ∧
      (∀ a z₀, ‖FixedCone.fiberCoordinates Kb (ν : ℝ) z₀ b (R a)‖ ^ 2 =
        FixedCone.extendedInner Kb (ν : ℝ) z₀ b (R a) (R a)) ∧
      (∀ a z₀ z₁, ‖FixedCone.fiberCoordinates Kb (ν : ℝ) z₀ b (R a)‖ =
        ‖FixedCone.fiberCoordinates Kb (ν : ℝ) z₁ b (R a)‖) := by
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let q := ASDGeometry.endPoint S.completion side p hp
  let I := AdjointModelIdentification.modelIdentification.val
  let L := originalActualAdjointEndCoefficientLinear S.bundle side q
  let V := EuclideanSpace ℝ (Fin 4)
  let W := EuclideanSpace ℝ (Fin 3) × ℝ
  let F := ASDAdjoint.Fiber S.bundle q
  let A1 := ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V) F
  let Kb := ASDGeometry.endKnot (K := K) side
  let b := ASDGeometry.endBoundaryPoint S.completion side p hp
  obtain ⟨D, hD, hInv, hSplit⟩ :=
    OriginalASDRegularSourcePRO002NativeEndRankOneRead.same_original_end_rank_one_tensor_has_its_exact_temporal_spatial_read_and_inverse
      S side p hp
  let R : A1 ≃L[ℝ] FixedCone.ExtendedFiber Kb b :=
    D.trans (timeSpatialEquiv (EuclideanSpace ℝ (Fin 3)) SU2HilbertTrace.HilbertSU2)
  refine ⟨R, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    exact hD a (0,1)
  · intro a v
    exact hD a (v,0)
  · intro c u
    change I (L ((D.symm ((timeSpatialEquiv (EuclideanSpace ℝ (Fin 3))
      SU2HilbertTrace.HilbertSU2).symm c)) (fun _ =>
        ASDGeometry.endVector S.completion side p hp u))) = _
    calc
      _ = ((timeSpatialEquiv (EuclideanSpace ℝ (Fin 3))
          SU2HilbertTrace.HilbertSU2).symm c) u := hInv _ u
      _ = _ := by
        change c.2 u.1 + u.2 • c.1 = u.2 • c.1 + c.2 u.1
        exact add_comm _ _
  · intro a z₀
    exact FixedCone.fiberCoordinates_norm_sq Kb hν.ne' z₀ b (R a)
  · intro a z₀ z₁
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [FixedCone.fiberCoordinates_norm_sq Kb hν.ne',
      FixedCone.fiberCoordinates_norm_sq Kb hν.ne']
    exact FixedCone.extendedInner_anchor_independent Kb hν.ne' z₀ z₁ b (R a) (R a)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndBoundaryRankOneRead
