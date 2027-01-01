import OriginalOverlapCostsIntrinsic
noncomputable section
set_option autoImplicit false
open Set Function Manifold MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
theorem originalPatchIntrinsic_eq {N M:Type*} [TopologicalSpace N] [ChartedSpace (Model 4) N] [IsManifold (𝓡 4) ∞ N]
    [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (e:PartialDiffeomorph (𝓡 4) (𝓡 4) N M ∞) (hs:∀q:N,q∈e.source)
    (G:N→Model 4→L[ℝ] Model 4→L[ℝ] ℝ) (H:M→Model 4→L[ℝ] Model 4→L[ℝ] ℝ)
    (cov:∀q u v,H (e q) (mfderiv (𝓡 4) (𝓡 4) e q u) (mfderiv (𝓡 4) (𝓡 4) e q v)=G q u v)
    (Q:Set M) (sub:Q⊆e.target) (a b:N):
    ambientIntrinsic (𝓡 4) H Q (e a) (e b)=ambientIntrinsic (𝓡 4) G (e ⁻¹' Q) a b:=by
  have cc:=overlapOneLeg_transport e hs G H cov sub
  have E:Injective e:=fun a b eq=>e.toPartialEquiv.injOn (hs a) (hs b) eq
  have cut:overlapPieceCosts e G Q=overlapPieceCosts id H Q:=by unfold overlapPieceCosts;rw[cc]
  have m:=originalOverlap_intrinsic id Function.injective_id H Q (e a) (e b)
  have n:=originalOverlap_intrinsic e E G Q a b
  simpa only [id_eq,preimage_id_eq] using m.symm.trans ((congrArg (fun f=>overlapLengthInf (f (e a) (e b))) cut.symm).trans n)
#print axioms originalPatchIntrinsic_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
