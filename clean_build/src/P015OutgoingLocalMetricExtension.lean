import P015LocalIntrinsicIsometry
import P015OutgoingAxisRemoval

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
open Set Function Filter Manifold
open scoped ContDiff Topology Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledCompact SourceCapFilledHausdorff
open KnotHolonomy.Dots.SharedGeometry
open GG02 GG41MetricTransport

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

theorem originalCover_eq_branch_complement :
    range (capCoverInclusion x d n) = (range (capBranchInclusion x d n))ᶜ := by
  ext q
  cases q <;> simp [capCoverInclusion,capBranchInclusion]

/-- All axis-removal, density, positivity, continuity and locality hypotheses
are discharged by the SAME original selected cap tuple. Only a genuine map's
regular differential identities remain as map-specific inputs. -/
theorem sameOutgoing_local_intrinsic_isometry_of_regular_tensor
    (e : OpenPartialHomeomorph (CapFilledCarrier x d n) (CapFilledCarrier x d n))
    (hf : letI := capFilledChartedSpace x d n hn
      ∀ q∈e.source, q∈range (capCoverInclusion x d n) →
        ContMDiffAt (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞ e q)
    (hmetric : letI := capFilledChartedSpace x d n hn
      ∀ q∈e.source, q∈range (capCoverInclusion x d n) → ∀ u v : E4,
        B.g (e q)
          (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) e q u)
          (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) e q v) = B.g q u v)
    (hi : letI := capFilledChartedSpace x d n hn
      ∀ q∈e.target, q∈range (capCoverInclusion x d n) →
        ContMDiffAt (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞ e.symm q)
    (himetric : letI := capFilledChartedSpace x d n hn
      ∀ q∈e.target, q∈range (capCoverInclusion x d n) → ∀ u v : E4,
        B.g (e.symm q)
          (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) e.symm q u)
          (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) e.symm q v) = B.g q u v)
    (hpres : ∀ q∈e.source, q∈range (capCoverInclusion x d n) → e q∈range (capCoverInclusion x d n))
    (p : CapFilledCarrier x d n) (hp : p∈e.source) :
    letI := capFilledChartedSpace x d n hn
    ∃ W : Set (CapFilledCarrier x d n), IsOpen W ∧ p∈W ∧ W⊆e.source ∧
      ∀ a∈W, ∀ b∈W,
        ambientIntrinsic (modelWithCornersEuclideanHalfSpace 4) B.g univ (e a) (e b) =
          ambientIntrinsic (modelWithCornersEuclideanHalfSpace 4) B.g univ a b := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := capFilled_compactSpace x d n hn
  letI := capFilled_t2Space x d n
  letI : SecondCountableTopology (EuclideanHalfSpace 4) :=
    (modelWithCornersEuclideanHalfSpace 4).secondCountableTopology
  letI : SecondCountableTopology (CapFilledCarrier x d n) :=
    ChartedSpace.secondCountable_of_sigmaCompact (H := EuclideanHalfSpace 4) (CapFilledCarrier x d n)
  have hcont : Continuous (fun q : TangentBundle (modelWithCornersEuclideanHalfSpace 4)
      (CapFilledCarrier x d n) => B.g q.proj q.2 q.2) := B.physical.2.2.1.continuous
  have hremove : ∀ (U : Set (CapFilledCarrier x d n)), IsOpen U →
      ∀ a∈range (capCoverInclusion x d n), ∀ b∈range (capCoverInclusion x d n),
      ambientIntrinsic (modelWithCornersEuclideanHalfSpace 4) B.g
        (U∩range (capCoverInclusion x d n)) a b =
      ambientIntrinsic (modelWithCornersEuclideanHalfSpace 4) B.g U a b := by
    intro U hU a ha b hb
    rw [originalCover_eq_branch_complement x d n] at ha hb ⊢
    exact sameOutgoing_full_open_axis_removal x d n S hn anchor B ⟨U,hU⟩ a b ha hb
  exact local_intrinsic_isometry_of_regular_tensor
    (modelWithCornersEuclideanHalfSpace 4) B.g B.physical.2.1 hcont
    (range (capCoverInclusion x d n)) (GC01.actualOriginalCover_dense x d n)
    hremove e hf hmetric hi himetric hpres p hp

#print axioms sameOutgoing_local_intrinsic_isometry_of_regular_tensor

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
