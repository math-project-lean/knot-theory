import OriginalProductInstances
import P037MetricSelfDualTransport
/-! Recover the physical self-duality equation from any compatible chart. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 9100
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace Knot036.Return
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus
open Geometry.GG41Product
open P037ActualNative
open P037ProductCalibration
open P037BandFields
open P037OrientedCharts
open P037OrientedMetric
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers

variable {X Y E V : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
  [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem exists_alt (T : X [×2]→L[ℝ] Y)
    (h : ∀ v : Fin 2 → X, v 0 = v 1 → T v = 0) :
    ∃ B : X [⋀^Fin 2]→L[ℝ] Y, T = B.toContinuousMultilinearMap := by
  let B : X [⋀^Fin 2]→L[ℝ] Y :=
    { toContinuousMultilinearMap := T
      map_eq_zero_of_eq' := by
        intro v i j he hn
        apply h
        fin_cases i <;> fin_cases j
        · exact False.elim (hn rfl)
        · exact he
        · exact he.symm
        · exact False.elim (hn rfl) }
  exact ⟨B,rfl⟩

theorem diagonal_zero (A : E [⋀^Fin 2]→L[ℝ] V)
    (D : X → E) (v : Fin 2 → X) (hv : v 0 = v 1) : A (fun i => D (v i)) = 0 :=
  A.map_eq_zero_of_eq _ (congrArg D hv) (by decide : (0 : Fin 2) ≠ 1)

variable {K : Representative} {d : ImmersedDisk K}

theorem zero_star (G : Completion.Geometry d) (g : ASDGeometry.Metric G)
    (p : Complement G) :
    hodgeAt G g p (0 : TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] V) = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp [hodgeAt,raisedCoefficient]

theorem zero_sd (G : Completion.Geometry d) (g : ASDGeometry.Metric G)
    (p : Complement G) (T : TangentSpace (𝓡 4) p [×2]→L[ℝ] V) (hT : T = 0) :
    ∃ B : TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] V,
      T = B.toContinuousMultilinearMap ∧ hodgeAt G g p B = B :=
  ⟨0,hT,zero_star G g p⟩

#print axioms exists_alt
#print axioms diagonal_zero
#print axioms zero_star
#print axioms zero_sd
end Knot036.Return
end
