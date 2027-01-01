import OriginalBeta809C0Finite
import OriginalWeight809OutgoingV2
import OriginalFrame809Reframe
import Retained987BaseSign
import Deck986ConjugatedV5
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalFrame809
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
variable {n:ℕ} {M:Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
 [IsManifold (𝓡 n) ∞ M] [T2Space M]

theorem native949_ordinary_density
 (O:SmoothOrientation (n:=n) M)
 (P:PartialDiffeomorph (𝓡 n) (𝓡 n) (Model n) M ∞) :
 ContDiffOn ℝ ∞ (nativeOrientationParameterCoefficient O P) P.source ∧
 ∀z∈P.source,nativeOrientationParameterCoefficient O P z ≠ 0 := by
 refine ⟨nativeOrientationParameterCoefficient_contDiffOn O P P.source P.open_source P.contMDiffOn_toFun,?_⟩
 intro z hz
 apply nativeOrientationParameterCoefficient_ne_zero
 let h := P.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ hz
 let L := h.mfderivToContinuousLinearEquiv (by simp)
 have he : L.toContinuousLinearMap = mfderiv (𝓡 n) (𝓡 n) P z :=
  h.mfderivToContinuousLinearEquiv_coe (by simp)
 have surj:Surjective (mfderiv (𝓡 n) (𝓡 n) P z) := by
  rw [←he]
  exact L.surjective
 exact surj.comp (NormedSpace.fromTangentSpace (𝕜:=ℝ) z).symm.surjective
#print axioms native949_ordinary_density
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalFrame809
