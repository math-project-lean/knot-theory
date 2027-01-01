import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14Readback

/- Actual original B binding of the fixed-interval smooth endpoint. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.GaugeGeometry
open ASDAdjoint
local instance nativeEndpointEndGroup : NormedAddCommGroup ActualModelEnd :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance nativeEndpointEndSpace : NormedSpace ℝ ActualModelEnd :=
  ContinuousLinearMap.toNormedSpace
local instance nativeEndpointOperatorGroup : NormedAddCommGroup (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance nativeEndpointOperatorSpace : NormedSpace ℝ (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem scaledEndpoint_eq_actual_curve (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4)
    {U : Set (Model 4 × ℝ)} {V : Set ℝ}
    (hI : Icc (0 : ℝ) 1 ⊆ V) (hbox : U ×ˢ V ⊆ scaledCoordinateDomain S p k)
    {z : Model 4} {t : ℝ} (hzt : (z,t) ∈ U)
    (hsmall : ‖scaledCoefficientProfile S hS p k (z,t)‖ < 1)
    (F : ℝ → ActualModelEnd) (hzero : F 0 = ContinuousLinearMap.id ℝ AdjointModel)
    (hF : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt F (coordinateOperator S hS p k (z,t*s) (F (t*s))) (t*s)) :
    scaledEndpoint S hS p k (z,t) = F t := by
  have hp (s : Icc (0 : ℝ) 1) :
      scaledCoefficientProfile S hS p k (z,t) s =
        t • coordinateOperator S hS p k (z,t*(s : ℝ)) :=
    intervalProfile_apply (scaledCoordinateOperator S hS p k) 0 1
      (((scaledCoordinateOperator_smooth S hS p k).mono hbox).continuousOn) hI hzt s
  have hd : ∀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1),
      HasDerivAt (fun r => F (t*r))
        (scaledCoefficientProfile S hS p k (z,t) ⟨s,hs⟩ (F (t*s))) s := by
    intro s hs
    rw [hp]
    have ht : HasDerivAt (fun r : ℝ => t*r) t s := by
      simpa only [mul_one, id_eq] using (hasDerivAt_id s).const_mul t
    have hh : HasDerivAt (fun r => F (t*r))
        (t • coordinateOperator S hS p k (z,t*s) (F (t*s))) s :=
      (hF s hs).scomp s ht
    simpa only [ContinuousLinearMap.smul_apply] using hh
  have he := volterraProfileSolution_eq_curve (scaledCoefficientProfile S hS p k (z,t))
    hsmall (fun r => F (t*r)) hd ⟨1,by constructor <;> norm_num⟩
  simpa only [scaledEndpoint, mul_zero, hzero, mul_one] using he

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.scaledEndpoint_eq_actual_curve
