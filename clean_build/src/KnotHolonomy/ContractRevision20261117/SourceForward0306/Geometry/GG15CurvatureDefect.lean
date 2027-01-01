import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15StrictTail

/- Actual GG15 production starting point, not GG15 completion. This constructs
the native sequential candidate and consumes its actual original-B stage ODE.
Zero curvature, commuting the remaining derivatives, and all-direction
parallelism are NOT assumed or asserted here. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.GaugeGeometry
open ASDAdjoint
local instance defectEndGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance defectEndSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (p : Completion.Surface d) (z : Model 4)


/-- Covariant derivative uses the SAME actual endomorphism coefficient sign
as GG14: dF + B F, while its transport equation is dF = -B F. -/
def covariantDerivative (B : ActualCoverCoefficients) (F : Model 4 → ActualModelEnd)
    (v : Model 4) (x : Model 4) : ActualModelEnd :=
  fderiv ℝ F x v + (B x v).comp (F x)

theorem covariantDerivative_fderiv
    (B : ActualCoverCoefficients) (F : Model 4 → ActualModelEnd)
    {U : Set (Model 4)} (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U)
    (hF : ContDiffOn ℝ ∞ F U) (x : Model 4) (hx : x ∈ U) (v w : Model 4) :
    fderiv ℝ (covariantDerivative B F w) x v =
      fderiv ℝ (fderiv ℝ F) x v w +
        (B x w).comp (fderiv ℝ F x v) +
        (fderiv ℝ B x v w).comp (F x) := by
  have hBa := ((hB.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hFa := ((hF.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hDF : ContDiffOn ℝ ∞ (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by simp)
  have hDFa := ((hDF.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hslot := hDFa.clm_apply (hasFDerivAt_const w x)
  have hBslot := hBa.clm_apply (hasFDerivAt_const w x)
  have hp := hBslot.clm_comp hFa
  have hd := (hslot.add hp).fderiv
  have he := congrArg (fun L => L v) hd
  change fderiv ℝ ((fun y => fderiv ℝ F y w) + fun y => (B y w).comp (F y)) x v = _
  simpa [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,ContinuousLinearMap.compL_apply,add_assoc] using he

/-- Exact curvature forcing. It does NOT assert that the actual curvature
vanishes, nor assume a desired flat frame. -/
theorem covariantDerivative_commutator
    (B : ActualCoverCoefficients) (F : Model 4 → ActualModelEnd)
    {U : Set (Model 4)} (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U)
    (hF : ContDiffOn ℝ ∞ F U) (x : Model 4) (hx : x ∈ U) (v w : Model 4) :
    covariantDerivative B (covariantDerivative B F w) v x -
      covariantDerivative B (covariantDerivative B F v) w x =
      (actualCoverCurvatureOperator B x v w).comp (F x) := by
  have hsym := (hF.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by simp)
  change ∀ a b, fderiv ℝ (fderiv ℝ F) x a b = fderiv ℝ (fderiv ℝ F) x b a at hsym
  change fderiv ℝ (covariantDerivative B F w) x v +
      (B x v).comp (fderiv ℝ F x w + (B x w).comp (F x)) -
      (fderiv ℝ (covariantDerivative B F v) x w +
        (B x w).comp (fderiv ℝ F x v + (B x v).comp (F x))) = _
  rw [covariantDerivative_fderiv B F hU hB hF x hx v w,
    covariantDerivative_fderiv B F hU hB hF x hx w v]
  rw [hsym v w, actualCoverCurvatureOperator_apply]
  simp only [ContinuousLinearMap.comp_add,ContinuousLinearMap.add_comp,
    ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_assoc]
  abel

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.covariantDerivative_fderiv
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.covariantDerivative_commutator
