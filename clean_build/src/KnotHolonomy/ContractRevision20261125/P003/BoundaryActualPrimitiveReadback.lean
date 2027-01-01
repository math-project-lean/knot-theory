import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualConnectionReadback
import KnotHolonomy.ContractRevision20261125.P003.BoundaryScalarConnectionLocalSmoothness
import KnotHolonomy.ContractRevision20261125.P003.BoundaryLeviCivitaSmoothness
import KnotHolonomy.ContractRevision20261125.P003.BoundaryLeviCivitaFull
import KnotHolonomy.ContractRevision20261125.P003.BoundaryJetAtFamilyReadback

/-! The internal first-order jet interfaces are constructed from the same
actual S/hS on every retained regular chart and punctured full chart.
Their native coefficients are smooth on the complete full chart, including
the axis. No normal-form or additional connection condition is accepted. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryActualPrimitiveReadback
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development
open SingularAnalysis.SU2HilbertTrace GaugeGeometry CovariantSobolev
open BoundaryI01Atlas BoundaryActualAtlas BoundaryActualCoreRecovery
open BoundaryActualCoreMatching BoundaryActualMixedColour BoundaryActualConnection
open BoundaryActualConnectionReadback BoundaryScalarConnectionLocalSmoothness
open BoundaryVectorFieldCoordinates BoundaryLeviCivitaRegular BoundaryLeviCivitaSmoothness
open BoundaryPhysicalTangentInverse BoundaryLeviCivitaFull BoundaryJetAtReadback

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
abbrev E3 := BoundaryI01Atlas.E3

def originalConnection (S : ASDSetup.Raw.{u} d n omega) (side : Bool) :=
  hilbertNativeAdjointConnection (𝓡 3) (S.boundary side).val (S.boundary side).property.1

def regularRho (Y : Representative) (p : Complement Y) (x : E3) :
    TangentSpace (𝓡 3) ((regularChart Y p).symm x) →L[ℝ] E3 :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (regularChart Y p ((regularChart Y p).symm x))).toContinuousLinearMap.comp
    (mfderiv (𝓡 3) 𝓘(ℝ,E3) (regularChart Y p) ((regularChart Y p).symm x))

theorem regularRho_chartVelocity (Y : Representative) (p : Complement Y)
    (x w : E3) (hx : x ∈ (regularChart Y p).target) :
    regularRho Y p x (BoundaryOriginalMetric.chartVelocity Y p x w) = w :=
  chartForward_inverse Y p x w hx

theorem chartVelocity_regularRho (Y : Representative) (p : Complement Y)
    (x : E3) (hx : x ∈ (regularChart Y p).target)
    (v : TangentSpace (𝓡 3) ((regularChart Y p).symm x)) :
    BoundaryOriginalMetric.chartVelocity Y p x (regularRho Y p x v) = v := by
  let q := (regularChart Y p).symm x
  have hq : q ∈ (regularChart Y p).source := (regularChart Y p).map_target hx
  let e : TangentSpace (𝓡 3) q ≃L[ℝ] E3 :=
    ((PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ,E3) ∞
      (regularChartPartial Y p) hq).mfderivToContinuousLinearEquiv (by simp)).trans
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (regularChart Y p q))
  apply e.injective
  exact regularRho_chartVelocity Y p x (regularRho Y p x v) hx

theorem regular_primitive (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (p : Complement (ASDGeometry.endKnot (K := K) side)) :
    PrimitiveChartReadback (boundaryMetric S hS side) (originalConnection S side)
      (connection S hS side) (.inr p) (regularChart _ p).symm (regularRho _ p)
      (fun _ => ContinuousLinearMap.id ℝ HilbertSU2) (regularChart _ p).target where
  domain_open := (regularChart _ p).open_target
  domain_sub := fun _ hx => hx
  projection_continuous := (regularChartPartial _ p).contMDiffOn_invFun.continuousOn
  scalar_smooth := fun V hV f X hf hX => boundary_connection_contMDiffOn S side V hV f X hf hX
  lc_smooth := fun V hV Y X hY hX => leviCivita_contMDiffOn S hS side Y X V hV hX hY
  coordinate_smooth := by
    intro V hV X hX x hx hxV
    exact (chartVector_contDiffAt _ p X x hx
      (hX.contMDiffAt (hV.mem_nhds hxV))).differentiableAt (by simp)
  scalar_readback := by
    intro V hV f X hf hX x hx hxV
    have h := regular_scalar_readback S side p f x hx
      (hf.contMDiffAt (hV.mem_nhds hxV)) (regularRho _ p x (X ((regularChart _ p).symm x)))
    rw [chartVelocity_regularRho _ p x hx] at h
    exact h.symm
  lc_readback := by
    intro V hV Y X hY hX x hx hxV
    have h := leviCivita_fixed_chart S hS side p ((regularChart _ p).symm x) Y X
      ((regularChart _ p).map_target hx) (hY.contMDiffAt (hV.mem_nhds hxV))
    rw [(regularChart _ p).right_inv hx] at h
    rw [← regularGamma_apply S hS side p] at h
    exact h

theorem full_primitive (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) :
    PrimitiveChartReadback (boundaryMetric S hS side) (originalConnection S side)
      (connection S hS side) (.inl c) (physicalPoint S side c) (rho S hS side c)
      (fun x => (colour S hS side c x).toContinuousLinearEquiv.toContinuousLinearMap)
      (regularDomain S hS side c) where
  domain_open := regularDomain_open S hS side c
  domain_sub := inter_subset_left
  projection_continuous := (physicalPoint_smooth S hS side c).continuousOn
  scalar_smooth := fun V hV f X hf hX => boundary_connection_contMDiffOn S side V hV f X hf hX
  lc_smooth := fun V hV Y X hY hX => leviCivita_contMDiffOn S hS side Y X V hV hX hY
  coordinate_smooth := by
    intro V hV X hX x hx hxV
    exact (fullVector_smoothAt S hS side c X x hx
      (hX.contMDiffAt (hV.mem_nhds hxV))).differentiableAt (by simp)
  scalar_readback := by
    intro V hV f X hf hX x hx hxV
    have h := full_scalar_readback S hS side c f V hV hf x hx hxV
      (rho S hS side c x (X (physicalPoint S side c x)))
    change _ = colour S hS side c x
      (originalConnection S side f (physicalPoint S side c x)
        (physicalTangent S side c x (rho S hS side c x (X (physicalPoint S side c x))))) at h
    rw [physicalTangent_rho S hS side c x hx] at h
    exact h.symm
  lc_readback := by
    intro V hV Y X hY hX x hx hxV
    exact full_leviCivita_readback S hS side c Y X x hx (hY.contMDiffAt (hV.mem_nhds hxV))

#print axioms chartVelocity_regularRho
#print axioms regular_primitive
#print axioms full_primitive

end KnotHolonomy.ContractRevision20261125.P003.BoundaryActualPrimitiveReadback
