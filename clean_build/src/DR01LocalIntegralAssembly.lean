import DR01IntegralLinearMap
import DR01ActualRelativeIntegralTrace

/-!
Bundling the actual integral and its already proved tangential preservation
on the original SC01 local complex. The regularity record contains precisely
the smoothness and genuine integrability facts to be derived from the native
chart calculation. It contains no de Rham homotopy equation.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Manifold
open scoped ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace
open GC01 SC01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

local notation "F" => CapFilledCarrier x d n
local notation "B" => actualBoundary x d n hn
local notation "IF" => modelWithCornersEuclideanHalfSpace 4

structure LocalIntegralRegularity (V : TopologicalSpace.Opens F) (P : ℝ × V → V) : Prop where
  smooth :
    letI := capFilledChartedSpace x d n hn
    ∀ k (a : localForms x d n hn V (k + 1)),
      nativeIntegralK IF P k a.val ∈ NativeSmooth (M := V) IF k
  integrable :
    letI := capFilledChartedSpace x d n hn
    ∀ k (a : localForms x d n hn V (k + 1)), NativeTimeIntegrable IF P k a.val

def localIntegralK (V : TopologicalSpace.Opens F) (P : ℝ × V → V)
    (R : LocalIntegralRegularity x d n hn V P) (k : ℕ) :
    localForms x d n hn V (k + 1) →ₗ[ℂ] localForms x d n hn V k := by
  letI := capFilledChartedSpace x d n hn
  exact nativeIntegralLinearMap IF P k (R.smooth k) (R.integrable k)

theorem localIntegralK_underlying (V : TopologicalSpace.Opens F) (P : ℝ × V → V)
    (R : LocalIntegralRegularity x d n hn V P) (k : ℕ)
    (a : localForms x d n hn V (k + 1)) :
    letI := capFilledChartedSpace x d n hn
    (localIntegralK x d n hn V P R k a).val = nativeIntegralK IF P k a.val := by
  rfl

def localRelativeIntegralK
    (V : TopologicalSpace.Opens F) (f : ℝ × V → F) (b : V) (hb : b.val ∈ B)
    (hm : MapsTo f (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)) V)
    (hface : MapsTo (fun q : ℝ × actualOpenBoundary x d n hn V =>
        f (q.1, localBoundaryInclusion x d n hn V q.2))
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set (actualOpenBoundary x d n hn V))) B)
    (R : LocalIntegralRegularity x d n hn V (openLift V f b)) (k : ℕ) :
    letI := capFilledChartedSpace x d n hn
    ContMDiffOn (𝓘(ℝ, ℝ).prod IF) IF ∞ f (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)) →
    localRelative x d n hn V (k + 1) →ₗ[ℂ] localRelative x d n hn V k := by
  letI := capFilledChartedSpace x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  intro hf
  let K := localIntegralK x d n hn V (openLift V f b) R k
  refine (K.comp (localRelative x d n hn V (k + 1)).subtype).codRestrict
    (localRelative x d n hn V k) ?_
  intro a
  change localTrace x d n hn V k (K a.val) = 0
  apply (localTrace_zero_iff_pointwise x d n hn V k (K a.val)).mpr
  intro p
  exact nativeIntegralK_of_localRelative_trace_zero x d n hn V f b hb hm hface hf k a p

#print axioms localIntegralK
#print axioms localRelativeIntegralK

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
