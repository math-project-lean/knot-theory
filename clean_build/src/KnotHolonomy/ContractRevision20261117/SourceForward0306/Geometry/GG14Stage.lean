import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14LocalFrame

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
local instance stageFrameEndGroup : NormedAddCommGroup ActualModelEnd :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance stageFrameEndSpace : NormedSpace ℝ ActualModelEnd :=
  ContinuousLinearMap.toNormedSpace
local instance stageFrameOperatorGroup : NormedAddCommGroup (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance stageFrameOperatorSpace : NormedSpace ℝ (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- Initial frames are transported by the same constructed fundamental solution,
not by a separately chosen parameter-dependent ODE solution. -/
def endpointWithInitialFrame (hS : S.GeometryConditions) (p : Completion.Surface d)
    (k : Fin 4) (w : (Model 4 × ℝ) × ActualModelEnd) : ActualModelEnd :=
  (scaledEndpoint S hS p k w.1).comp w.2

theorem endpointWithInitialFrame_smoothAt (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4)
    {U : Set (Model 4 × ℝ)} {V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (hI : Icc (0 : ℝ) 1 ⊆ V) (hbox : U ×ˢ V ⊆ scaledCoordinateDomain S p k)
    {zt : Model 4 × ℝ} (hzt : zt ∈ U)
    (hsmall : ‖scaledCoefficientProfile S hS p k zt‖ < 1)
    (Q : ActualModelEnd) :
    ContDiffAt ℝ ∞ (endpointWithInitialFrame S hS p k) (zt,Q) := by
  have h := (scaledEndpoint_smoothAt S hS p k hU hV hI hbox hzt hsmall).comp
    (zt,Q) contDiff_fst.contDiffAt
  exact ((ContinuousLinearMap.compL ℝ AdjointModel AdjointModel AdjointModel).contDiff.contDiffAt.comp
    (zt,Q) h).clm_apply contDiff_snd.contDiffAt

theorem endpointWithInitialFrame_zero (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) (z : Model 4) (Q : ActualModelEnd) :
    endpointWithInitialFrame S hS p k ((z,0),Q) = Q := by
  unfold endpointWithInitialFrame
  rw [scaledEndpoint_zero]
  rfl

/- This stage consumes the actually constructed local solution. All initial
invertible frames use one positive interval, independently of Q. -/
theorem actualInitialFrame_local_ODE_and_invertible (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4)
    {U : Set (Model 4 × ℝ)} {V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (hI : Icc (0 : ℝ) 1 ⊆ V) (hbox : U ×ˢ V ⊆ scaledCoordinateDomain S p k)
    {z : Model 4} (hz : (z,0) ∈ U) (R : ℝ) (hR : 0 < R)
    (hseg : ∀ t ∈ Icc (-R) R, (z,t) ∈ coordinateParameterDomain S p k) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ R ∧
      ∀ Q : AdjointModel ≃L[ℝ] AdjointModel, ∀ t ∈ Ioo (-ε) ε,
        HasDerivAt (fun r => endpointWithInitialFrame S hS p k ((z,r),Q.toContinuousLinearMap))
          ((coordinateCoefficient S hS p k (z,t)).comp
            (endpointWithInitialFrame S hS p k ((z,t),Q.toContinuousLinearMap))) t ∧
        Function.Bijective (endpointWithInitialFrame S hS p k ((z,t),Q.toContinuousLinearMap)) := by
  obtain ⟨ε,hε,hεR,h⟩ := actualEndpoint_local_ODE_and_invertible S hS p k hU hV hI hbox hz R hR hseg
  refine ⟨ε,hε,hεR,?_⟩
  intro Q t ht
  obtain ⟨hd,hbij⟩ := h t ht
  let L : ActualModelEnd →L[ℝ] ActualModelEnd :=
    (ContinuousLinearMap.compL ℝ AdjointModel AdjointModel AdjointModel).flip Q.toContinuousLinearMap
  have hd' := L.hasFDerivAt.comp_hasDerivAt t hd
  refine ⟨hd',?_⟩
  exact hbij.comp Q.bijective

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.endpointWithInitialFrame_smoothAt
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.endpointWithInitialFrame_zero
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.actualInitialFrame_local_ODE_and_invertible
