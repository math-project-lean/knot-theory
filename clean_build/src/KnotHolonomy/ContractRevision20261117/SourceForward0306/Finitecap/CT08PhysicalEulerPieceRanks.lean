import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT08ActualSeifertTrimHomotopy
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualSigmaRationalMV
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualRetainedH2Vanishing
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualSeifertCap
open SourceActualCapIntrinsicCollar
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Family.DoubleTwistSeifertGenusUpper
open DG01 DG01.RationalCap PD06
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
local notation "F" => (sourceCapSurface x).core.carrier
local notation "O" => outgoingParameterOpen x d

abbrev ct08ActualTrimToFull : C(O,F) := ⟨Subtype.val,continuous_subtype_val⟩

/-- All degrees: the actual open trim inclusion induces the exact native
rational homology isomorphism, not merely an equal Betti number. -/
theorem ct08_actual_trim_inclusion_HQ_isIso (k : ℕ) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ct08ActualTrimToFull x d))) coeff k) := by
  let c := capCollarWidth x d / 2
  have hc : 0 < capCollarWidth x d := capCollarWidth_pos x d
  have cpos : 0 < c := by unfold c; linarith
  have cb : c < capCollarWidth x d := by unfold c; linarith
  let e := actual_CT08_trim_inclusion_homotopy_equiv x d c cpos cb
  change IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom e.toFun)) coeff k)
  exact absoluteSupportEquiv e k

/-- The known finite genus-one SOURCE band surface is literally the full
original Seifert cap. The rational H1 rank of its actual trim is also two. -/
theorem ct08_actual_outgoing_full_and_trim_H1_ranks :
    Module.finrank ℚ ((ct08QChain F).homology 1) = 2 ∧
    Module.finrank ℚ ((ct08QChain O).homology 1) = 2 := by
  have genus : HasHomologicalGenus F 1 := by
    unfold sourceCapSurface
    exact actualSurface_hasHomologicalGenus_one _ _
  have h : Module.finrank ℚ ((ct08QChain F).homology 1) = 2 :=
    finrank_of_hasHomologicalGenus genus
  let f := SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ct08ActualTrimToFull x d))) coeff 1
  letI : IsIso f := ct08_actual_trim_inclusion_HQ_isIso x d 1
  exact ⟨h,(asIso f).toLinearEquiv.finrank_eq.trans h⟩

theorem ct08_actual_incoming_disk_HQ_positive_degree_zero (k : ℕ) (hk : 0 < k) :
    IsZero ((ct08QChain physicalIncomingDisk).homology k) := by
  let E := EuclideanSpace ℝ (Fin 2)
  letI : ContractibleSpace (physicalIncomingDisk : Type) := by
    change ContractibleSpace (Metric.ball (0:E) 1)
    exact (convex_ball (0:E) 1).contractibleSpace ⟨0,Metric.mem_ball_self (by norm_num)⟩
  exact TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace coeff
    (TopCat.of physicalIncomingDisk) hk.ne'

#print axioms ct08_actual_trim_inclusion_HQ_isIso
#print axioms ct08_actual_outgoing_full_and_trim_H1_ranks
#print axioms ct08_actual_incoming_disk_HQ_positive_degree_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
