import KnotHolonomy.ContractRevision20261029.ActualMaximalNormalFullCoverH1
import KnotHolonomy.ContractRevision20261029.ActualFourierWeakDerivatives

/-! Genuine real weak partials of every literal coefficient of the SAME
normal pullback of an ORIGINAL maximal boundary pair. The smaller full
normal neighborhood is chosen before all pairs/cutoffs. Both its value
L2 and weak derivative witnesses are theorem outputs. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualMaximalNormalWeakPartials
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeEndParameterGeometry NativeFredholm
open ActualSupportedEndSuspension ActualMaximalNormalFullCoverH1 ActualFourierWeakDerivatives

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

theorem actualMaximalNormalFullCover_weak_partials
    (s : Completion.Surface disk) (z0 : Model 4)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUcover : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hz0 : z0 ∈ U) :
    ∃ V : Set (Model 4), IsOpen V ∧ z0 ∈ V ∧ V ⊆ U ∧
      ∀ (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
        (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
        (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        tsupport chi ⊆ Ioi (1 : ℝ) →
        let T := nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
          circle0 side anchor u chi)
        ∃ G : Fin 4 → Fin ASDDomains.coefficientDimension → Fin 4 → Model 4 → ℝ,
          (∀ (j : Fin 4) (out : Fin ASDDomains.coefficientDimension),
            LocallyL2 V (fun z => ASDDomains.coefficientBasis.repr
              (T z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ j)) out)) ∧
          (∀ j out d, MemLp (G j out d) 2 volume) ∧
          ∀ (j : Fin 4) (out : Fin ASDDomains.coefficientDimension) (d : Fin 4)
            (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ V →
              (∫ z, G j out d z*test z) =
                -(∫ z, ASDDomains.coefficientBasis.repr
                  (T z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ j)) out *
                    fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ d)) := by
  obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ := actualMaximalNormalFullCover_tensor_readouts_H1 S hS circle0 side anchor
    s z0 U hU hUcover hz0
  obtain ⟨V,hV,hzV,hVQ,hpartial⟩ := actualLocalH1_exists_weak_partial_patch Q hQ z0 hzQ
  refine ⟨V,hV,hzV,hVQ.trans hQU,?_⟩
  intro u w chi chiTime hchi hchiTime hcompact huw hschi
  dsimp only
  let T := nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
    circle0 side anchor u chi)
  let L (j : Fin 4) (out : Fin ASDDomains.coefficientDimension) :=
    (ASDDomains.coefficientBasis.coord out).toContinuousLinearMap.comp
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Model 4) AdjointModel
        (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ j))
  have hT (j : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
      nativeLocalFourierSobolev Q (fun z => L j out (T z)) 1 :=
    hgain u w chi chiTime hchi hchiTime hcompact huw hschi (L j out)
  have hp (j : Fin 4) (out : Fin ASDDomains.coefficientDimension) :=
    hpartial (fun z => L j out (T z)) (hT j out)
  choose G hG hweak using hp
  refine ⟨G,?_,hG,hweak⟩
  intro j out C hC hCV
  exact (hT j out).1 C hC (hCV.trans hVQ)

#print axioms actualMaximalNormalFullCover_weak_partials
end KnotHolonomy.ContractRevision20261029.ActualMaximalNormalWeakPartials
end
