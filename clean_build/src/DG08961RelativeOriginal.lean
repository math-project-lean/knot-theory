import DG08961ActualPrism
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set CategoryTheory
open scoped ContDiff Topology Manifold unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08961
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry
open MP01Port MP01Physical
/-- Arbitrary closed fixed seam when the literal input map is already smooth
near that seam; unconditional pole preservation is supplied separately.
An arbitrary nonsmooth seam is NOT declared smooth while fixed. -/
theorem original_archive_relative_seam
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
    (w : ℝ) (hw : 0<w) (h : w<capCollarWidth x d) (j : Fin (p+1)) (i : Fin 2)
    {S A : Set Sphere2} (hS : IsClosed S) (hA : IsOpen A) (hSA : S ⊆ A) :
    letI := capFilledChartedSpace x d (p+1) (Nat.zero_lt_succ p)
    let f := currentArchiveFormulaSphere x d (p+1) (Nat.zero_lt_succ p) w hw h j i
    ContMDiffOn (𝓡 2) (modelWithCornersEuclideanHalfSpace 4) ∞ (fun z => (f z).val) A →
    ∃ (g : C(Sphere2,ActualCapInterior x d (p+1) (Nat.zero_lt_succ p))) (Q : f.Homotopy g),
      ContMDiff (𝓡 2) (modelWithCornersEuclideanHalfSpace 4) ∞ (fun z => (g z).val) ∧
      IsCompact (range Q) ∧ (∀ t : I, ∀ z ∈ S, Q (t,z)=f z) ∧
      smoothPhysicalClass x d p g = actualAdjacentMembrane x d p j i := by
  letI := capFilledChartedSpace x d (p+1) (Nat.zero_lt_succ p)
  let f := currentArchiveFormulaSphere x d (p+1) (Nat.zero_lt_succ p) w hw h j i
  dsimp only
  intro hf
  obtain ⟨g,Q,hg,hcomp,hfix⟩ := actualCap_finite_chart_smoothing (𝓡 2) x d (p+1) (Nat.zero_lt_succ p) f hS hA hSA hf
  exact ⟨g,Q,hg,hcomp,hfix,(smoothPhysicalClass_homotopy x d p f g Q).symm.trans
    (archiveComplexSphereValue_actual x d p w hw h j i)⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08961
