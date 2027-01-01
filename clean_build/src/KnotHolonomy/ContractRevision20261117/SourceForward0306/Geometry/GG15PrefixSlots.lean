import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15PrefixCoefficients

/- Actual GG15 production starting point, not GG15 completion. This constructs
the native sequential candidate and consumes its actual original-B stage ODE.
Zero curvature, commuting the remaining derivatives, and all-direction
parallelism are NOT assumed or asserted here. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.GaugeGeometry
open ASDAdjoint
local instance prefixSlotEndGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance prefixSlotEndSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (p : Completion.Surface d) (z : Model 4)


theorem nativeClock_basis_entry (i j : Fin 4) :
    nativeClockCLE (EuclideanSpace.basisFun (Fin 4) ℝ i) j =
      if i = j then 1 else 0 := by
  change ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.repr
    ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i)) j = _
  simp [eq_comm]

theorem nativePrefixLinear_basis (m : ℕ) (i : Fin 4) :
    nativePrefixLinear m (EuclideanSpace.basisFun (Fin 4) ℝ i) =
      if i.val < m then EuclideanSpace.basisFun (Fin 4) ℝ i else 0 := by
  apply nativeClockCLE.injective
  change nativeClockCLE (nativeClockCLE.symm
    (prefixClockLinear m (nativeClockCLE (EuclideanSpace.basisFun (Fin 4) ℝ i)))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply,prefixClockLinear_apply]
  by_cases hi : i.val < m
  · rw [if_pos hi]
    ext j
    simp only [prefixClock_apply,nativeClock_basis_entry]
    by_cases hij : i = j
    · subst j; simp [hi]
    · simp [hij]
  · rw [if_neg hi,map_zero]
    ext j
    simp only [prefixClock_apply,nativeClock_basis_entry,Pi.zero_apply]
    by_cases hij : i = j
    · subst j; simp [hi]
    · simp [hij]

theorem nativePrefixMap_vertex (a : Fin 4 → ℝ) (m : ℕ) :
    affineNativeMap z (nativePrefixLinear m) (nativeClockHomeomorph z a) =
      coordinateVertex z a m := by
  rw [nativePrefixMap_readback,Homeomorph.symm_apply_apply,
    ← coordinateVertex_eq_nativeClockMap]
  unfold coordinateVertex
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Fin.isLt,if_true,prefixClock_apply]
  split_ifs <;> simp

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.nativePrefixLinear_basis
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.nativePrefixMap_vertex
