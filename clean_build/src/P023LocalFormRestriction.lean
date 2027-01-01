import P023LocalFormContraction

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

open Set Function Manifold Topology
open scoped ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Forms
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open GC01 SC01 DR01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "F" => Filled x d n
local notation "IF" => modelWithCornersEuclideanHalfSpace 4
local notation "IB" => 𝓘(ℝ, Fin 3 → ℝ)

/-- Actual inclusion from the smaller open intersection to the larger one. -/
def inclusion (U V : TopologicalSpace.Opens F) (h : V ≤ U) : V → U :=
  fun p => ⟨p.val,h p.property⟩

theorem inclusion_smooth (U V : TopologicalSpace.Opens F) (h : V ≤ U) :
    letI := capFilledChartedSpace x d n hn
    ContMDiff IF IF ∞ (inclusion x d n U V h) := by
  letI := capFilledChartedSpace x d n hn
  apply (ContMDiff.subtypeVal_comp_iff U (inclusion x d n U V h)).mp
  exact contMDiff_subtype_val

/-- Pullback restriction on the unchanged SC01 local form spaces. -/
def restriction (U V : TopologicalSpace.Opens F) (h : V ≤ U) (k : ℕ) :
    localForms x d n hn U k →ₗ[ℂ] localForms x d n hn V k := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact nativeSmoothPullback IF IF (inclusion_smooth x d n hn U V h) k

theorem restriction_chain (U V : TopologicalSpace.Opens F) (h : V ≤ U) (k : ℕ) :
    (localD x d n hn V k).comp (restriction x d n hn U V h k) =
      (restriction x d n hn U V h (k + 1)).comp (localD x d n hn U k) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact nativeD_pullback IF IF (inclusion_smooth x d n hn U V h) k

theorem restriction_comp (U V W : TopologicalSpace.Opens F)
    (hVU : V ≤ U) (hWV : W ≤ V) (k : ℕ) :
    (restriction x d n hn V W hWV k).comp (restriction x d n hn U V hVU k) =
      restriction x d n hn U W (le_trans hWV hVU) k := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact nativeSmoothPullback_comp IF IF IF
    (inclusion_smooth x d n hn U V hVU) (inclusion_smooth x d n hn V W hWV) k

theorem restriction_global (U V : TopologicalSpace.Opens F) (h : V ≤ U) (k : ℕ) :
    (restriction x d n hn U V h k).comp (restrictFilled x d n hn U k) =
      restrictFilled x d n hn V k := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact nativeSmoothPullback_comp IF IF IF contMDiff_subtype_val
    (inclusion_smooth x d n hn U V h) k

theorem restriction_constant (U V : TopologicalSpace.Opens F) (h : V ≤ U) (c : ℂ) :
    restriction x d n hn U V h 0 (localConstantZeroForm x d n hn U c) =
      localConstantZeroForm x d n hn V c := by
  apply Subtype.ext
  funext p
  ext v
  rfl

theorem restriction_zero_value (U V : TopologicalSpace.Opens F) (h : V ≤ U)
    (f : localForms x d n hn U 0) (p : V) :
    (restriction x d n hn U V h 0 f).val p (fun i => Fin.elim0 i) =
      f.val (inclusion x d n U V h p) (fun i => Fin.elim0 i) := by
  change f.val _ _ = f.val _ _
  exact congrArg (f.val _) (Subsingleton.elim _ _)

def boundaryInclusion (U V : TopologicalSpace.Opens F) (h : V ≤ U) :
    actualOpenBoundary x d n hn V → actualOpenBoundary x d n hn U :=
  fun p => ⟨p.val,h p.property⟩

theorem boundaryInclusion_smooth (U V : TopologicalSpace.Opens F) (h : V ≤ U) :
    letI := actualBoundaryChartedSpace x d n hn
    ContMDiff IB IB ∞ (boundaryInclusion x d n hn U V h) := by
  letI := actualBoundaryChartedSpace x d n hn
  apply (ContMDiff.subtypeVal_comp_iff (actualOpenBoundary x d n hn U)
    (boundaryInclusion x d n hn U V h)).mp
  exact contMDiff_subtype_val

def boundaryRestriction (U V : TopologicalSpace.Opens F) (h : V ≤ U) (k : ℕ) :
    localBoundaryForms x d n hn U k →ₗ[ℂ] localBoundaryForms x d n hn V k := by
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  exact nativeSmoothPullback IB IB (boundaryInclusion_smooth x d n hn U V h) k

theorem trace_restriction (U V : TopologicalSpace.Opens F) (h : V ≤ U) (k : ℕ) :
    (localTrace x d n hn V k).comp (restriction x d n hn U V h k) =
      (boundaryRestriction x d n hn U V h k).comp (localTrace x d n hn U k) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  change (nativeSmoothPullback IF IB (localBoundaryInclusion_smooth x d n hn V) k).comp
      (nativeSmoothPullback IF IF (inclusion_smooth x d n hn U V h) k) =
    (nativeSmoothPullback IB IB (boundaryInclusion_smooth x d n hn U V h) k).comp
      (nativeSmoothPullback IF IB (localBoundaryInclusion_smooth x d n hn U) k)
  rw [nativeSmoothPullback_comp, nativeSmoothPullback_comp]

/-- Restriction remains in the original trace kernel. -/
def relativeRestriction (U V : TopologicalSpace.Opens F) (h : V ≤ U) (k : ℕ) :
    localRelative x d n hn U k →ₗ[ℂ] localRelative x d n hn V k :=
  ((restriction x d n hn U V h k).comp (localRelative x d n hn U k).subtype).codRestrict
    (localRelative x d n hn V k) (fun a => by
      change localTrace x d n hn V k (restriction x d n hn U V h k a.val) = 0
      rw [show localTrace x d n hn V k (restriction x d n hn U V h k a.val) =
          boundaryRestriction x d n hn U V h k (localTrace x d n hn U k a.val) from
        LinearMap.congr_fun (trace_restriction x d n hn U V h k) a.val]
      rw [show localTrace x d n hn U k a.val = 0 from a.property, map_zero])

theorem relativeRestriction_chain (U V : TopologicalSpace.Opens F) (h : V ≤ U) (k : ℕ) :
    (localRelativeD x d n hn V k).comp (relativeRestriction x d n hn U V h k) =
      (relativeRestriction x d n hn U V h (k + 1)).comp (localRelativeD x d n hn U k) := by
  ext a : 1
  apply Subtype.ext
  exact LinearMap.congr_fun (restriction_chain x d n hn U V h k) a.val

/-- Closedness implies equal coefficients after inclusion, even though the
two chosen contraction points need not coincide. -/
theorem closed_coefficient_restriction (U V : TopologicalSpace.Opens F) (h : V ≤ U)
    (bU : U) (PU : ℝ × U → U) (A : AbsoluteData x d n hn U bU PU)
    (bV : V) (f : localForms x d n hn U 0) (hf : localD x d n hn U 0 f = 0) :
    (restriction x d n hn U V h 0 f).val bV (fun i => Fin.elim0 i) =
      f.val bU (fun i => Fin.elim0 i) := by
  rw [restriction_zero_value]
  exact closed_value A f hf (inclusion x d n U V h bV)

#print axioms restriction_chain
#print axioms restriction_comp
#print axioms restriction_global
#print axioms trace_restriction
#print axioms relativeRestriction_chain
#print axioms closed_coefficient_restriction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Forms
