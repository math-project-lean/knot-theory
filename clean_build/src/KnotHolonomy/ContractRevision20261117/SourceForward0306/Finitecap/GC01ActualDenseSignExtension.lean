import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualOffAxisDensity
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier

/-- Actual original cover density restricts to every actual OPEN chart
overlap in the original F. No off-axis density hypothesis is supplied. -/
theorem actualOriginalCover_dense_in_open (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ)
    (U : Set (CapFilledCarrier x d n)) (hU : IsOpen U) :
    Dense {u : U | u.val ∈ range (capCoverInclusion x d n)} :=
  (actualOriginalCover_dense x d n).preimage hU.isOpenEmbedding_subtypeVal.isOpenMap

/-- Actual-domain dense extension mechanism for a genuine transition
Jacobian. Its continuity, nonvanishing, and off-axis sign must still be
matched to that Jacobian; none is asserted for a replacement operator. -/
theorem actualOriginalCover_positive_extension (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ)
    (U : Set (CapFilledCarrier x d n)) (hU : IsOpen U)
    (f : CapFilledCarrier x d n → ℝ) (hf : ContinuousOn f U)
    (hne : ∀ z ∈ U, f z ≠ 0)
    (hpos : ∀ z ∈ U, z ∈ range (capCoverInclusion x d n) → 0 < f z) :
    ∀ z ∈ U, 0 < f z := by
  intro z hz
  exact positive_on_chart_domain_of_dense_nonzero U f hf
    {u : U | u.val ∈ range (capCoverInclusion x d n)}
    (actualOriginalCover_dense_in_open x d n U hU)
    (fun u hu => hpos u.val u.property hu) hne z hz

#print axioms actualOriginalCover_dense_in_open
#print axioms actualOriginalCover_positive_extension
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
