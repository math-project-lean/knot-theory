import Pro002Resume.OriginalEndColorSmoothRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndFiberRead
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
open Set Function Bundle Manifold Filter
open scoped Manifold ContDiff Topology
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndColorSmoothRead
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalEndColorSmoothInverse
universe u

/-- The literal original end color inverse is smooth as a map into the same
native adjoint bundle. Local fixed-trivialization coordinates use the inverse
of the already published smooth end transition. Its inverse is the same
pointwise unitary inverse; no arbitrary measurable frame is substituted. -/
theorem same_original_end_color_inverse_is_native_smooth
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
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
    let B := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)
    let N := B × ↥Completion.PositiveTime
    let q := actualEndMap S.completion side
    let I := AdjointModelIdentification.modelIdentification.val
    let color := fun p : N => I.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (originalActualAdjointEndCoefficientLinear S.bundle side (q p))
    let inv := fun p : N => ContinuousLinearMap.inverse (color p)
    (∀ (h : N → SU2HilbertTrace.HilbertSU2),
      ContMDiff Completion.ambientEndModel 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞ h →
      ContMDiff Completion.ambientEndModel ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
        (fun p => (⟨q p,inv p (h p)⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle)))) ∧
    (∀ p v, color p (inv p v) = v) ∧
    (∀ p v, inv p (color p v) = v) ∧
    (∀ p v, ‖inv p v‖ = ‖v‖) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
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
  intro _P B N q I color inv
  have hColor (p : N) : ∃ C : ASDAdjoint.Fiber S.bundle (q p) ≃ₗᵢ[ℝ]
      SU2HilbertTrace.HilbertSU2,
      color p = C.toContinuousLinearEquiv.toContinuousLinearMap := by
    let pe : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime := (p.1.val,p.2)
    let hp := actual_boundary_cylinder_is_off_surface S.completion side p
    obtain ⟨C,hC,_hInv,_hRead⟩ :=
      OriginalASDRegularSourcePRO002NativeEndFiberRead.same_original_end_fiber_coefficient_has_its_actual_isometric_inverse
        S side pe hp
    refine ⟨C,?_⟩
    ext v
    exact (hC v).symm
  choose C hC using hColor
  have hInv (p : N) : inv p = (C p).symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    change ContinuousLinearMap.inverse (color p) = _
    rw [hC]
    exact ContinuousLinearMap.inverse_equiv (C p).toContinuousLinearEquiv
  refine ⟨?_,?_,?_,?_⟩
  · intro h hh x
    let a := q x
    let tr := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
    have ha : a ∈ tr.baseSet := mem_baseSet_trivializationAt _ _ a
    let A : N → ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel :=
      fun p => originalActualAdjointEndTransition S.bundle S.adjoint side a (q p)
    have hAeq (p : N) (hp : q p ∈ tr.baseSet) : A p =
        (((tr.continuousLinearEquivAt ℝ (q p) hp).symm.trans
          ((C p).toContinuousLinearEquiv.trans I.symm.toContinuousLinearEquiv)) :
            ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel) := by
      apply ContinuousLinearMap.ext
      intro v
      rw [original_actual_adjoint_end_transition_full_value]
      change originalActualAdjointEndCoefficient S.bundle side (q p) (tr.symmL ℝ (q p) v) =
        I.symm (C p ((tr.continuousLinearEquivAt ℝ (q p) hp).symm v))
      rw [tr.symm_continuousLinearEquivAt_eq hp]
      apply I.injective
      rw [I.apply_symm_apply]
      exact congrArg (fun L : ASDAdjoint.Fiber S.bundle (q p) →L[ℝ]
        SU2HilbertTrace.HilbertSU2 => L (tr.symmL ℝ (q p) v)) (hC p)
    have hq : ContMDiff Completion.ambientEndModel (𝓡 4) ∞ q :=
      actualEndMap_smooth S.completion side
    have hend : a.val ∈ (if side = true then S.bundle.outer else S.bundle.inner).baseSet :=
      actualEndMap_lies_in_original_end_framing S.bundle side x
    have hA : ContMDiffAt Completion.ambientEndModel
        𝓘(ℝ,ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel) ∞ A x :=
      (original_actual_adjoint_end_transition_smooth S.bundle S.adjoint side a a ha hend).comp x
        (hq x)
    have hInvertible : (A x).IsInvertible :=
      ⟨(tr.continuousLinearEquivAt ℝ a ha).symm.trans
        ((C x).toContinuousLinearEquiv.trans I.symm.toContinuousLinearEquiv),
          (hAeq x ha).symm⟩
    have hInverse : ContMDiffAt Completion.ambientEndModel
        𝓘(ℝ,ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel) ∞
        (fun p => (A p).inverse) x :=
      (hInvertible.contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞)).contMDiffAt.comp x hA
    have hInput : ContMDiffAt Completion.ambientEndModel 𝓘(ℝ,ASDAdjoint.AdjointModel) ∞
        (fun p => I.symm (h p)) x :=
      I.symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt.comp x (hh x)
    apply (Bundle.contMDiffAt_totalSpace (IB := 𝓡 4)
      (F := ASDAdjoint.AdjointModel) (E := ASDAdjoint.Fiber S.bundle)).mpr
    refine ⟨hq x,?_⟩
    apply (hInverse.clm_apply hInput).congr_of_eventuallyEq
    have hNear : ∀ᶠ p in 𝓝 x, q p ∈ tr.baseSet :=
      (hq x).continuousAt (tr.open_baseSet.mem_nhds ha)
    filter_upwards [hNear] with p hp
    change (tr (⟨q p,inv p (h p)⟩ :
      TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))).2 =
        (A p).inverse (I.symm (h p))
    rw [hAeq p hp,ContinuousLinearMap.inverse_equiv,hInv p]
    change (tr (⟨q p,(C p).symm (h p)⟩ :
      TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))).2 =
        (tr.continuousLinearEquivAt ℝ (q p) hp)
          ((C p).symm (I (I.symm (h p))))
    rw [I.apply_symm_apply]
    rfl
  · intro p v
    rw [hInv,hC]
    exact (C p).apply_symm_apply v
  · intro p v
    rw [hInv,hC]
    exact (C p).symm_apply_apply v
  · intro p v
    rw [hInv]
    exact (C p).symm.norm_map v

end Pro002V004.OriginalEndColorSmoothInverse
