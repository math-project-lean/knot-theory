import KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeChristoffelCovariance
import KnotHolonomy.ContractRevision20261125.P003.BoundaryLeviCivitaOriginal

/-! Exact readback of the constructed regular-chart Christoffel field as
the original CovariantSobolev coefficient formula for patchedConeInner. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryRegularChristoffel
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open BoundaryI01Atlas BoundaryNativeChristoffel BoundaryLeviCivitaOriginal

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
abbrev E3 := BoundaryI01Atlas.E3

theorem gram_regular (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (p : Complement (ASDGeometry.endKnot (K := K) side)) :
    gram (BoundaryActualAtlas.atlas S hS side) (BoundaryActualMetric.metric S hS side)
        (.inr p) =
      CovariantSobolev.chartMetric
        (BoundaryOriginalMetric.originalMetric (ASDGeometry.endKnot (K := K) side)
          (Nat.cast_ne_zero.mpr hS.metric.1.ne')) p := by
  rfl

theorem coefficient_regular (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool)
    (p : Complement (ASDGeometry.endKnot (K := K) side)) (x : E3) (out j k : Fin 3) :
    coefficient (BoundaryActualAtlas.atlas S hS side)
        (BoundaryActualMetric.metric S hS side) (.inr p) x out j k =
      CovariantSobolev.christoffel
        (BoundaryOriginalMetric.originalMetric (ASDGeometry.endKnot (K := K) side)
          (Nat.cast_ne_zero.mpr hS.metric.1.ne')) p x out j k := by
  apply coefficient_eq_original
  exact Filter.Eventually.of_forall (fun y => congrFun (gram_regular S hS side p) y)

theorem coordinate_apply {N : Type*} [TopologicalSpace N] (A : NativeAtlasData N)
    (j : Fin A.dimension) (v : A.Model) : coordinate A j v = v j := by
  simp [coordinate,Module.Basis.coord_apply]

theorem christoffel_regular (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool)
    (p : Complement (ASDGeometry.endKnot (K := K) side)) (x v w : E3) :
    christoffel (BoundaryActualAtlas.atlas S hS side)
        (BoundaryActualMetric.metric S hS side) (.inr p) x v w =
      originalChristoffelVector
        (BoundaryOriginalMetric.originalMetric (ASDGeometry.endKnot (K := K) side)
          (Nat.cast_ne_zero.mpr hS.metric.1.ne')) p x v w := by
  rw [christoffel_apply]
  simp only [coefficient_regular,coordinate_apply,originalChristoffelVector]
  simp only [Finset.sum_smul]
  rfl

#print axioms gram_regular
#print axioms christoffel_regular

end KnotHolonomy.ContractRevision20261125.P003.BoundaryRegularChristoffel
