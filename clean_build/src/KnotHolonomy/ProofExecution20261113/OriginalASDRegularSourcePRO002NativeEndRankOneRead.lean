import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndFiberRead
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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndRankOneRead
universe u

/-- Pull back the entire original rank-one tensor by its actual endVector and
read its original endpoint color. The same continuous linear equivalence has
an exact inverse and the literal temporal/tangential decomposition. This
fiberwise assertion does not identify an H1 graph or assume native return. -/
theorem same_original_end_rank_one_tensor_has_its_exact_temporal_spatial_read_and_inverse
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool)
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
    ∃ D : A1 ≃L[ℝ] (W →L[ℝ] SU2HilbertTrace.HilbertSU2),
      (∀ a u, D a u = I (L (a (fun _ => ASDGeometry.endVector S.completion side p hp u)))) ∧
      (∀ f u, I (L ((D.symm f) (fun _ => ASDGeometry.endVector S.completion side p hp u))) = f u) ∧
      (∀ a u, D a u = u.2 • D a (0,1) + D a (u.1,0)) := by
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
  change ∃ D : A1 ≃L[ℝ] (W →L[ℝ] SU2HilbertTrace.HilbertSU2),
    (∀ a u, D a u = I (L (a (fun _ => ASDGeometry.endVector S.completion side p hp u)))) ∧
    (∀ f u, I (L ((D.symm f) (fun _ => ASDGeometry.endVector S.completion side p hp u))) = f u) ∧
    (∀ a u, D a u = u.2 • D a (0,1) + D a (u.1,0))
  obtain ⟨e, he⟩ := original_actual_endVector_is_continuous_linear_equivalence
    S.completion side p hp
  obtain ⟨R, hR, _, _⟩ :=
    OriginalASDRegularSourcePRO002NativeEndFiberRead.same_original_end_fiber_coefficient_has_its_actual_isometric_inverse
      S side p hp
  let D : A1 ≃L[ℝ] (W →L[ℝ] SU2HilbertTrace.HilbertSU2) :=
    (continuousMultilinearCurryFin1 ℝ V F).toContinuousLinearEquiv.trans
      (e.symm.arrowCongr R.toContinuousLinearEquiv)
  have hRead (a : A1) (u : W) :
      D a u = I (L (a (fun _ => ASDGeometry.endVector S.completion side p hp u))) := by
    change R (a (Fin.snoc 0 (e u))) = _
    have hv : Fin.snoc (0 : Fin 0 → V) (e u) =
        (fun _ : Fin 1 => ASDGeometry.endVector S.completion side p hp u) :=
      (Fin.snoc_zero _ _).trans
        (congrArg (fun z : V => fun _ : Fin 1 => z) (he u))
    exact (congrArg (fun v : Fin 1 → V => R (a v)) hv).trans (hR _)
  refine ⟨D, hRead, ?_, ?_⟩
  · intro f u
    rw [← hRead (D.symm f) u]
    exact congrArg (fun g : W →L[ℝ] SU2HilbertTrace.HilbertSU2 => g u)
      (D.apply_symm_apply f)
  · intro a u
    have hu : u = u.2 • (0,1) + (u.1,0) := by
      apply Prod.ext
      · change u.1 = u.2 • (0 : EuclideanSpace ℝ (Fin 3)) + u.1
        simp
      · change u.2 = u.2 • (1 : ℝ) + 0
        simp
    calc
      D a u = D a (u.2 • (0,1) + (u.1,0)) := congrArg (D a) hu
      _ = u.2 • D a (0,1) + D a (u.1,0) := by rw [map_add, map_smul]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndRankOneRead
