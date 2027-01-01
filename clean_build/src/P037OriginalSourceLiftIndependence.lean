import P037OriginalSourceSection

/-! The copied cap tensors are constructed from SOURCE values by true
native inverse pullback. Two genuine cap-to-SOURCE lifts have the same read
because their relative arrow is an original SOURCE-to-SOURCE arrow. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
open Set Function Filter Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceSections
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P037OriginalNativeArrows
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
universe u v
local instance (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
    (S : ASDSetup.Raw.{u} d.disk n x.omega) : TopologicalSpace
      (KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0<n} {β : ℝ}
  {D : Family x d n S hn β}
  {I : Type v} {index : I → Normalized809Index x d n S}
  (s : SourceSection x d n S hn β D I index)
  {i : Normalized809Index x d n S} (j k : I)
  (A : Arrow x d n S hn β i (index j)) (B : Arrow x d n S hn β i (index k))
  (y : E4) (hA : y∈A.base.source) (hB : y∈B.base.source)

include hA hB in
theorem scalar_independent : pullScalar s j A y=pullScalar s k B y := by
  apply inverseCoefficient_read_eq (D.E A y) (D.E B y) (D.E (relative A B) (A.base y))
    (relative_coefficient D A B y hA hB)
  simpa only [relative_apply A B y hA] using
    s.scalar_compatible j k (relative A B) (A.base y) (relative_mem A B y hA hB)

include hA hB in
theorem one_independent : pullOne s j A y=pullOne s k B y := by
  apply ContinuousLinearMap.ext
  intro v
  change (D.E A y).symm (s.one j (A.base y) (fderiv ℝ A.base y v)) =
    (D.E B y).symm (s.one k (B.base y) (fderiv ℝ B.base y v))
  apply inverseCoefficient_read_eq (D.E A y) (D.E B y) (D.E (relative A B) (A.base y))
    (relative_coefficient D A B y hA hB)
  rw [relative_derivative A B y hA hB]
  exact (congrArg (fun z => s.one k z
    (fderiv ℝ (relative A B).base (A.base y) (fderiv ℝ A.base y v)))
      (relative_apply A B y hA).symm).trans
    (s.one_compatible j k (relative A B) (A.base y) (relative_mem A B y hA hB)
      (fderiv ℝ A.base y v))

include hA hB in
theorem two_independent : pullTwo s j A y=pullTwo s k B y := by
  apply ContinuousAlternatingMap.ext
  intro v
  change (D.E A y).symm (s.two j (A.base y) (fun t => fderiv ℝ A.base y (v t))) =
    (D.E B y).symm (s.two k (B.base y) (fun t => fderiv ℝ B.base y (v t)))
  apply inverseCoefficient_read_eq (D.E A y) (D.E B y) (D.E (relative A B) (A.base y))
    (relative_coefficient D A B y hA hB)
  rw [relative_derivative A B y hA hB]
  exact (congrArg (fun z => s.two k z
    (fun t => fderiv ℝ (relative A B).base (A.base y) (fderiv ℝ A.base y (v t))))
      (relative_apply A B y hA).symm).trans
    (s.two_compatible j k (relative A B) (A.base y) (relative_mem A B y hA hB)
      (fun t => fderiv ℝ A.base y (v t)))

#print axioms scalar_independent
#print axioms one_independent
#print axioms two_independent
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceSections
