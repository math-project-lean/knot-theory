import RawResidual036
import MeridianMetric036
import TraceAtAxis036
import AxisIntertwine036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


open NativeFiniteJets
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def colourPull (T : E ≃ₗᵢ[ℝ] RGB) (L : E ≃L[ℝ] E) : ColOp :=
  T.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (L.symm.toContinuousLinearMap.comp T.symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem pull_read (T : E ≃ₗᵢ[ℝ] RGB) (L : E ≃L[ℝ] E)
    (h : ℝ) (s t : NativeOrdered 4 1 E) (δ : TangentMat)
    (hs : ∀ v : Plane, t (fun _ => δ v) = L (s (fun _ => v))) (v : Plane) :
    (h • tensorRead T s) v = colourPull T L ((h • tensorRead T t) (δ v)) := by
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,map_smul,
    tensorRead_apply,tensorRead_apply,hs]
  change h • T (s _) = h • T (L.symm (T.symm (T (L (s _)))))
  rw [LinearIsometryEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]

universe u v

variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
    (V : A.Chart → Type v) [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    (B : NativeAdjointData A V)

theorem pull_slots (i : A.Chart) (k : ZMod (A.order i)) (y : A.Model)
    (hy : y ∈ A.domain i) (s t : NativeOrdered A.dimension 1 (V i))
    (hf : t = (GG29Construction.orderedData A V B 1).deck i k y s)
    (δ : A.Model →L[ℝ] A.Model) (hd : (A.deckDerivative i k y).toContinuousLinearMap = δ) :
    ∀ v : A.Model, t (fun _ => δ v) = B.deck i k (s (fun _ => v)) := by
  intro v
  rw [hf, ← hd, (GG29Construction.orderedData A V B 1).deck_apply i k y hy]
  simp only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply]

#print axioms colourPull
#print axioms pull_read
#print axioms pull_slots
end Knot036.Chart
end
