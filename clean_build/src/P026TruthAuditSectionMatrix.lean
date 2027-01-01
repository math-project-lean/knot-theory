import P026OrdinarySectionFrame

/-! Actual section-induced frame matrices in original bundle charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Function Manifold Bundle
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261026
open NativeActualSectionUnitaryFrame NativeActualSectionUnitaryFrameRegularity
open KnotHolonomy.ContractRevision20261020.NativeProductEndAdjointFrame

universe u
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] (B : NativeSU2Bundle.{u} M)
  (σ : ∀ q, B.Fiber q)
  (hσ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
    (fun q => (⟨q, σ q⟩ : TotalSpace SU2Model B.Fiber)))
  (e : Trivialization SU2Model (Bundle.TotalSpace.proj : TotalSpace SU2Model B.Fiber → M))
  [e.IsLinear ℂ] [MemTrivializationAtlas e]

local instance (q : M) : FiniteDimensional ℂ (B.Fiber q) :=
  FiniteDimensional.of_injective
    ((trivializationAt SU2Model B.Fiber q).continuousLinearEquivAt ℂ q
      (mem_baseSet_trivializationAt SU2Model B.Fiber q)).toLinearMap
    ((trivializationAt SU2Model B.Fiber q).continuousLinearEquivAt ℂ q
      (mem_baseSet_trivializationAt SU2Model B.Fiber q)).injective

local instance (q : M) : CompleteSpace (B.Fiber q) := FiniteDimensional.complete ℂ (B.Fiber q)

def sectionCoordinateEquiv (q : sectionNonzeroOpen B σ hσ) (hq : q.val ∈ e.baseSet) :
    SU2Model ≃L[ℝ] SU2Model :=
  ((e.continuousLinearEquivAt ℂ q.val hq).symm.trans
    (sectionUnitaryFrame B σ hσ q).symm.toContinuousLinearEquiv).restrictScalars ℝ

theorem sectionMatrix_equiv (q : sectionNonzeroOpen B σ hσ) (hq : q.val ∈ e.baseSet) :
    actualNativeSectionMatrix B σ (sectionNonzeroOpen B σ hσ) e q =
      (sectionCoordinateEquiv B σ hσ e q hq).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro v
  change actualNativeDeterminantCoordinates B q.val _ (e.symmL ℂ q.val v) = _
  rw [e.symmL_apply hq]
  rfl

theorem sectionMatrix_isInvertible (q : sectionNonzeroOpen B σ hσ) (hq : q.val ∈ e.baseSet) :
    (actualNativeSectionMatrix B σ (sectionNonzeroOpen B σ hσ) e q).IsInvertible :=
  ⟨sectionCoordinateEquiv B σ hσ e q hq, (sectionMatrix_equiv B σ hσ e q hq).symm⟩

theorem sectionMatrix_inverse_apply
    (q : sectionNonzeroOpen B σ hσ) (hq : q.val ∈ e.baseSet) (v : SU2Model) :
    (actualNativeSectionMatrix B σ (sectionNonzeroOpen B σ hσ) e q).inverse v =
      (e.continuousLinearEquivAt ℂ q.val hq) (sectionUnitaryFrame B σ hσ q v) := by
  rw [sectionMatrix_equiv B σ hσ e q hq, ContinuousLinearMap.inverse_equiv]
  rfl

theorem sectionMatrix_end_conjugate_read
    (q : sectionNonzeroOpen B σ hσ) (hq : q.val ∈ e.baseSet)
    (T : AdjointModel) (v : SU2Model) :
    (e.continuousLinearEquivAt ℂ q.val hq)
      (AdjointFiber.toEnd _ (nativeUnitaryAdjointIsometry (sectionUnitaryFrame B σ hσ q) T)
        ((e.continuousLinearEquivAt ℂ q.val hq).symm v)) =
      (actualNativeSectionMatrix B σ (sectionNonzeroOpen B σ hσ) e q).inverse
        (AdjointFiber.toEnd SU2Model T
          (actualNativeSectionMatrix B σ (sectionNonzeroOpen B σ hσ) e q v)) := by
  rw [sectionMatrix_inverse_apply B σ hσ e q hq, sectionMatrix_equiv B σ hσ e q hq]
  rfl

variable [T2Space M] [NormalSpace M] [SigmaCompactSpace M]

theorem sectionMatrix_smooth (q : sectionNonzeroOpen B σ hσ) (hq : q.val ∈ e.baseSet) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model →L[ℝ] SU2Model) ∞
      (actualNativeSectionMatrix B σ (sectionNonzeroOpen B σ hσ) e) q :=
  actualNativeSectionMatrix_contMDiffAt B σ hσ (sectionNonzeroOpen B σ hσ)
    (sectionNonzeroOpen_nonzero B σ hσ) e q hq

theorem sectionMatrix_inverse_smooth (q : sectionNonzeroOpen B σ hσ) (hq : q.val ∈ e.baseSet) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model →L[ℝ] SU2Model) ∞
      (fun r => (actualNativeSectionMatrix B σ (sectionNonzeroOpen B σ hσ) e r).inverse) q := by
  exact ContDiffAt.comp_contMDiffAt
    (f := actualNativeSectionMatrix B σ (sectionNonzeroOpen B σ hσ) e)
    (sectionMatrix_isInvertible B σ hσ e q hq).contDiffAt_map_inverse
    (sectionMatrix_smooth B σ hσ e q hq)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary
