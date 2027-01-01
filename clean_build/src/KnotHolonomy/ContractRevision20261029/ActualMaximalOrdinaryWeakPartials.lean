import KnotHolonomy.ContractRevision20261029.ActualMaximalOrdinaryTensorH1
import KnotHolonomy.ContractRevision20261029.ActualFourierWeakDerivatives

/-! Genuine L2 weak partials of the SAME original ordinary tensor
coefficients. The common patch precedes all original maximal pairs and
cutoffs; the derivatives are outputs of the actual Fourier H1 gain. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualMaximalOrdinaryWeakPartials
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFredholm NativeEndParameterGeometry NativeFourierRegularity
open KnotHolonomy.ContractRevision20261029
open ActualMaximalOrdinaryTensorH1 ActualFourierWeakDerivatives ActualSupportedEndSuspension

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

theorem actualMaximalOrdinaryTail_weak_partials
    (q : ASDGeometry.Complement S.completion) (hqtail : q ∈ actualPhysicalTailSet S side) :
    ∃ V : Set (Model 4), IsOpen V ∧ extChartAt (𝓡 4) q q ∈ V ∧
      V ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q ∧
      (∀ z ∈ V, (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side) ∧
      ∀ (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
        (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
        (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        tsupport chi ⊆ Ioi (1 : ℝ) →
        let T := actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi
        ∃ G : Fin 4 → Fin ASDDomains.coefficientDimension → Fin 4 → Model 4 → ℝ,
          (∀ j out, LocallyL2 V (tensorCoefficient AdjointModel ASDDomains.coefficientBasis T q (fun _ => j) out)) ∧
          (∀ j out d, MemLp (G j out d) 2 volume) ∧
          ∀ (j : Fin 4) (out : Fin ASDDomains.coefficientDimension) (d : Fin 4)
            (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ V →
              (∫ z, G j out d z * test z) =
                -(∫ z, tensorCoefficient AdjointModel ASDDomains.coefficientBasis T q (fun _ => j) out z *
                  fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ d)) := by
  obtain ⟨Q,hQ,hqQ,hQQ,hQtail,hgain⟩ :=
    actualMaximalOrdinaryTail_original_coordinates_H1 S hS circle0 side anchor q hqtail
  obtain ⟨V,hV,hqV,hVQ,hpartial⟩ := actualLocalH1_exists_weak_partial_patch Q hQ
    (extChartAt (𝓡 4) q q) hqQ
  refine ⟨V,hV,hqV,hVQ.trans hQQ,(fun z hz => hQtail z (hVQ hz)),?_⟩
  intro u w chi chiTime hchi hchiTime hcompact huw hs
  dsimp only
  let T := actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi
  have hT (j : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
      nativeLocalFourierSobolev Q (tensorCoefficient AdjointModel ASDDomains.coefficientBasis T q (fun _ => j) out) 1 :=
    hgain u w chi chiTime hchi hchiTime hcompact huw hs (fun _ => j) out
  have hp (j : Fin 4) (out : Fin ASDDomains.coefficientDimension) :=
    hpartial (tensorCoefficient AdjointModel ASDDomains.coefficientBasis T q (fun _ => j) out) (hT j out)
  choose G hG hweak using hp
  refine ⟨G,?_,hG,hweak⟩
  intro j out C hC hCV
  exact (hT j out).1 C hC (hCV.trans hVQ)

#print axioms actualMaximalOrdinaryTail_weak_partials
end KnotHolonomy.ContractRevision20261029.ActualMaximalOrdinaryWeakPartials
end
