import P053BoundaryRootGauge

/-! The original abelian Cartan is parallel on both physical boundary
components, and every full boundary lift lies in the same actual strict
tail on which the original GG16 flat metric frame is constructed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
open Set Function
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053BoundaryAbelianCartan
open Geometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261125.P003
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open KnotHolonomy.Dots.Development GaugeGeometry
open KnotHolonomy.Analysis SU2AngularConnection
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply
open BoundaryActualChartSelection BoundaryActualFullChart
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (side : Bool)

theorem adjoint_Cartan_zero (A : su2) (t : ℝ) (hA : A.val = t • H) :
    adjoint A (diagonal 1) = 0 := by
  apply SU2HilbertTrace.toActual.injective
  rw [map_zero]
  apply Subtype.ext
  change toMatrix (adjoint A (diagonal 1)) = 0
  rw [toMatrix_adjoint,toMatrix_diagonal,one_smul,hA]
  simp only [smul_mul_assoc,mul_smul_comm,sub_self]

variable {Y : KnotHolonomy.Unknotting.KnotType.Representative}
local notation "I" => modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))

theorem abelian_Cartan_parallel
    (A : KnotHolonomy.Dots.Development.ManifoldConnections.TangentMatrixForm I
      (M := KnotHolonomy.Family.KnotComplement.Complement Y))
    (hA : ∀ p v, A p v ∈ su2)
    (hAb : ∀ p v, ∃ t : ℝ, A p v = t • H)
    (p : KnotHolonomy.Family.KnotComplement.Complement Y) (v : TangentSpace I p) :
    hilbertNativeAdjointConnection I A hA (fun _ => diagonal 1) p v = 0 := by
  rw [hilbertNativeAdjointConnection_apply]
  simp only [mvfderiv_const,zero_apply,zero_add]
  obtain ⟨t,ht⟩ := hAb p v
  exact adjoint_Cartan_zero (tangentFormToSU2 I A hA p v) t ht

include hAb in
theorem full_Cartan_parallel (c : Circle) (z : BoundaryI01Atlas.E3)
    (hz : z ∈ BoundaryActualMixedColour.regularDomain S hS side c)
    (v : BoundaryI01Atlas.E3) :
    fderiv ℝ (fun y => BoundaryActualMixedColour.colour S hS side c y (diagonal 1)) z v +
      BoundaryActualConnection.fullCoefficient S hS side c z v
        (BoundaryActualMixedColour.colour S hS side c z (diagonal 1)) = 0 := by
  have he := BoundaryActualConnectionReadback.full_scalar_readback S hS side c
    (fun _ => diagonal 1) Set.univ isOpen_univ contMDiffOn_const z hz (Set.mem_univ _) v
  rw [abelian_Cartan_parallel (Y := endKnot (K := d.representative) side) _ _ (hAb side).2,map_zero] at he
  exact he

theorem lift_strictTail (c : Circle) (z : BoundaryI01Atlas.E3)
    (hz : z ∈ nativeDomain S hS side c) :
    lift S hS side c z ∈ GG13.actualStrictTail S
      (BoundaryConnectionRestriction.endSurfacePoint side sliceTime c) := by
  refine ⟨lift_mem_uniform S hS side c hz,?_⟩
  change 1 < actualAttachedTime d.disk (uniformizingMap S.completion n
    (originalChart S side c).chart (lift S hS side c z))
  rw [lift_projects S hS side c hz,actualAttachedTime_openEnd_all]
  exact sliceTime_gt_one

#print axioms adjoint_Cartan_zero
#print axioms abelian_Cartan_parallel
#print axioms full_Cartan_parallel
#print axioms lift_strictTail
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053BoundaryAbelianCartan
