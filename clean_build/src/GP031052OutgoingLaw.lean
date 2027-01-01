import GP031051EmbeddedCharts
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Geometry.SurfaceLocalGeometry
local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2
local notation "I4" => 𝓡 4
theorem surfaceOutgoingChartLaw (P : GP01Data x d G) (p : outgoingParameterOpen x d) :
    letI := actualPieceChartedSpace x d G
    EmbeddedChartLaw (W:=V4) (Subtype.val : OriginalSigma x d G → ActualTwoCapAttachment x d G)
      (surfaceOutgoingChart x d G p) := by
  let := actualPieceChartedSpace x d G
  let c := surfaceOutgoingParamChart x d G p
  let E := surfaceOutgoingChart x d G p
  have spec := (fullDivisorOutgoingPlaneChart x d G p).choose_spec.choose_spec
  have et : E.target = c.target := spec.2.2.2.1
  have ei (y : V2) (hy : y ∈ c.target) : ∃ u : outgoingParameterOpen x d,
      u.val = c.symm y ∧ E.symm y = pushedOutgoingToFull x d G u := spec.2.2.2.2 y hy
  constructor
  · let O : TopologicalSpace.Opens V2 := ⟨E.target,E.open_target⟩
    have ht (z : O) : z.val ∈ c.target := et ▸ z.property
    let h : O → outgoingParameterOpen x d := fun z => (ei z.val (ht z)).choose
    have hm (z : O) : (h z).val = c.symm z.val := (ei z.val (ht z)).choose_spec.1
    have hh : ContMDiff I2 boundaryModel ∞ h := by
      apply (ContMDiff.subtypeVal_comp_iff _ _).mp
      intro z
      have hu := (c.contMDiffOn_invFun.contMDiffAt (c.open_target.mem_nhds (ht z))).comp z (contMDiff_subtype_val z)
      exact hu.congr_of_eventuallyEq (Filter.Eventually.of_forall hm)
    have hj := (outgoingFull_ambient_smooth x d G P).comp hh
    intro y hy
    let z : O := ⟨y,hy⟩
    have he (v : O) : (E.symm v.val).val = (pushedOutgoingToFull x d G (h v)).val :=
      congrArg Subtype.val (ei v.val (ht v)).choose_spec.2
    have hz : ContMDiffAt I2 I4 ∞ (fun v : O => (E.symm v.val).val) z :=
      (hj z).congr_of_eventuallyEq (Filter.Eventually.of_forall he)
    have hz' : ContMDiffAt I2 I4 ∞ (fun v : O => (Subtype.val ∘ E.symm) v.val) z := hz
    exact (contMDiffAt_subtype_iff.mp hz').contMDiffWithinAt
  · intro O s hs hdom hj
    have ex (z : O) : ∃ u : outgoingParameterOpen x d,
        u.val ∈ c.source ∧ pushedOutgoingToFull x d G u = s z ∧ E (s z) = c u.val := by
      have ht : E (s z) ∈ c.target := et ▸ E.map_source (hdom z)
      obtain ⟨u,hu,hh⟩ := ei _ ht
      refine ⟨u,hu ▸ c.map_target ht,hh.symm.trans (E.left_inv (hdom z)),?_⟩
      rw [hu]; exact (c.right_inv ht).symm
    let h : O → outgoingParameterOpen x d := fun z => (ex z).choose
    have he (z : O) : pushedOutgoingToFull x d G (h z) = s z := (ex z).choose_spec.2.1
    have hc : Continuous h := (pushedOutgoingToFull_isOpenEmbedding x d G).isEmbedding.isInducing.continuous_iff.mpr (by
      rw [show pushedOutgoingToFull x d G ∘ h = s from funext he]; exact hs)
    have hh := outgoingOriginalXRecognition x d G I2 P h hc (hj.congr (fun z => congrArg Subtype.val (he z)))
    have hv := contMDiff_subtype_val.comp hh
    intro z
    have hz := ((c.contMDiffOn_toFun.contMDiffAt (c.open_source.mem_nhds (ex z).choose_spec.1)).comp z (hv z))
    exact hz.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun o => (ex o).choose_spec.2.2))
#print axioms surfaceOutgoingChartLaw
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
