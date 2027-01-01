import OriginalFrame809Family
/-! Closed coverage of the literal retained SOURCE subfamily, after the
actual beta image membership has been proved. Both original normal and
ordinary charts are retained; no cap value or cap section is an input. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open Set Function Topology Manifold
open scoped Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceCover
open Geometry.GG06.Rescue809 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.OriginalFrame809 Geometry.GG02.OriginalBeta809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

/-- Every point of the actual beta-restricted original piece has a true
normalized SOURCE chart, including both the branch and ordinary cases. -/
theorem retained_normalized_cover (β : ℝ)
    (q : capAttachmentOriginalPiece x d S.completion)
    (hb : rightInclusion (actualTwoCapOverlap x d S.completion) q ∈
      actual950RetainedBetaImage x d S.completion β) :
    ∃ j : Normalized809Index x d n S,
      (∃ r, j=Sum.inr (Sum.inr r)) ∧
      ∃ z : E4, z∈(normalized809Family x d n S hn β j).domain ∧
        (normalized809Family x d n S hn β j).projection z =
          rightInclusion (actualTwoCapOverlap x d S.completion) q := by
  rcases retained949_covered x d n hn S q with hnormal | hordinary
  · obtain ⟨p,b,hbq⟩ := hnormal
    have he : (retained949Chart x d n hn S p b).projection b.val =
        rightInclusion (actualTwoCapOverlap x d S.completion) q := by
      exact (Registry809.native949_extend_apply (retained949Map x d n S p) b b).trans hbq
    have hc := retained809_normalized_center x d n S hn β p b (he.symm ▸ hb)
    refine ⟨.inr (.inr (.inl ⟨p,b⟩)), ⟨.inl ⟨p,b⟩,rfl⟩,
      (retained950NativeGauge (retained984Weight x d n S p b.val)) b.val, hc.1, ?_⟩
    exact hc.2.trans he
  · let C := retained949RegularCoordinate x d n S q
    have ht : rightInclusion (actualTwoCapOverlap x d S.completion) q ∈ C.target := by
      rw [retained949_regular_range]
      exact hordinary
    let z := C.symm (rightInclusion (actualTwoCapOverlap x d S.completion) q)
    have hz : z∈(retained949RegularChart x d n S q).domain := C.map_target ht
    have he : (retained949RegularChart x d n S q).projection z =
        rightInclusion (actualTwoCapOverlap x d S.completion) q := C.right_inv ht
    let a : (retained949RegularChart x d n S q).domain := ⟨z,hz⟩
    have hc := retained809_ordinary_normalized_center x d n S β q a (he.symm ▸ hb)
    refine ⟨.inr (.inr (.inr ⟨q,a⟩)), ⟨.inr ⟨q,a⟩,rfl⟩,
      (retained950NativeGauge (retained809OrdinaryWeight x d n S q a.val)) a.val,
      hc.1, ?_⟩
    exact hc.2.trans he

#print axioms retained_normalized_cover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceCover
