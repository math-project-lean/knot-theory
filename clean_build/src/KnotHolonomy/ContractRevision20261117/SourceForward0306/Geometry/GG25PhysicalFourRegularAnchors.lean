import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25RegularCovectorBasis
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeNormalCoverMetricRegularity
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open GC03 GC04
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (p : Completion.Surface d.disk)
open GC06 Geometry.GG13 KnotHolonomy.ContractRevision20261020.NativeOriginalConeCoverMetric
theorem actual_four_regular_anchor_covectors (hS : S.GeometryConditions) (e : Coord 4 ≃L[ℝ] Model 4)
    (U : Set (Model 4)) (oU : IsOpen U) (K : Set (Coord 4)) (kK : IsCompact K) (inside : K ⊆ e ⁻¹' U)
    (c : Coord 4) (hc : c∈interior K) (N : Set (Coord 4)) (oN : IsOpen N) (cn : c∈N) :
    let F := fun w : Phase 4 => ((Geometry.GG25Canonical.nativePieceDistance x d S p U (e w.1) (e w.2)).toReal)^2
    ∃ (a : Fin 4 → Coord 4) (B : Module.Basis (Fin 4) ℝ (Coord 4)),
    ∀ i, a i∈N ∧ normalProjection (e (a i))≠0 ∧ anchorCov F c (a i)=B i := by
  intro F
  obtain ⟨_,H,ef,ch,_⟩ := actual_physical_covector_chart x d S p hS e U oU K kK inside c hc
  let R := e ⁻¹' {z : Model 4 | normalProjection z ≠ 0}
  have op : IsOpen R := (isOpen_ne_fun normalProjection.continuous continuous_const).preimage e.continuous
  have den : Dense R := actualNormalComplement_dense.preimage e.toHomeomorph.isOpenMap
  obtain ⟨a,B,ha⟩ := regular_anchor_basis H ef ch N R oN cn op den
  exact ⟨a,B,fun i => ⟨(ha i).1.1,(ha i).1.2,(ha i).2⟩⟩
#print axioms actual_four_regular_anchor_covectors
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
