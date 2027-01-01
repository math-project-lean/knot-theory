import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14LocalReverse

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
local instance fourStageFrameEndGroup : NormedAddCommGroup ActualModelEnd :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance fourStageFrameEndSpace : NormedSpace ℝ ActualModelEnd :=
  ContinuousLinearMap.toNormedSpace
local instance fourStageFrameOperatorGroup : NormedAddCommGroup (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance fourStageFrameOperatorSpace : NormedSpace ℝ (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- Actual coordinate vertices, in the fixed native chart and its fixed basis.
The four real clocks are independent parameters, not new geometric data. -/
def coordinateVertex (z : Model 4) (a : Fin 4 → ℝ) (m : ℕ) : Model 4 :=
  z + ∑ i : Fin 4, if i.val < m then a i • EuclideanSpace.basisFun (Fin 4) ℝ i else 0

theorem coordinateVertex_zero (z : Model 4) (m : ℕ) : coordinateVertex z 0 m = z := by
  simp [coordinateVertex]

theorem coordinateVertex_smooth (z : Model 4) (m : ℕ) :
    ContDiff ℝ ∞ (fun a : Fin 4 → ℝ => coordinateVertex z a m) := by
  apply ContDiff.add contDiff_const
  apply ContDiff.sum
  intro i hi
  by_cases h : i.val < m
  · simp only [if_pos h]
    exact (contDiff_apply ℝ ℝ i).smul contDiff_const
  · simp only [if_neg h]
    exact contDiff_const

def coordinateStepFactor (hS : S.GeometryConditions) (p : Completion.Surface d)
    (z : Model 4) (a : Fin 4 → ℝ) (k : Fin 4) : ActualModelEnd :=
  scaledEndpoint S hS p k (coordinateVertex z a k.val,a k)

theorem coordinateStepFactor_zero (hS : S.GeometryConditions) (p : Completion.Surface d)
    (z : Model 4) (k : Fin 4) :
    coordinateStepFactor S hS p z 0 k = ContinuousLinearMap.id ℝ AdjointModel := by
  simp only [coordinateStepFactor, coordinateVertex_zero, Pi.zero_apply, scaledEndpoint_zero]

theorem coordinateStepFactor_smoothAt_zero (hS : S.GeometryConditions)
    (p : Completion.Surface d) (z : Model 4) (k : Fin 4)
    {U : Set (Model 4 × ℝ)} {V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (hI : Icc (0 : ℝ) 1 ⊆ V) (hbox : U ×ˢ V ⊆ scaledCoordinateDomain S p k)
    (hz : (z,0) ∈ U) :
    ContDiffAt ℝ ∞ (fun a => coordinateStepFactor S hS p z a k) 0 := by
  have ha : ContDiff ℝ ∞ (fun a : Fin 4 → ℝ => (coordinateVertex z a k.val,a k)) :=
    (coordinateVertex_smooth z k.val).prodMk (contDiff_apply ℝ ℝ k)
  have hf : ContDiffAt ℝ ∞ (scaledEndpoint S hS p k)
      (coordinateVertex z (0 : Fin 4 → ℝ) k.val,(0 : Fin 4 → ℝ) k) := by
    simpa only [coordinateVertex_zero, Pi.zero_apply] using
      scaledEndpoint_smoothAt_zero S hS p k hU hV hI hbox hz
  exact hf.comp 0 ha.contDiffAt

/-- Sequential transport multiplies in traversal order, not reversed order. -/
def fourCoordinateFrame (hS : S.GeometryConditions) (p : Completion.Surface d)
    (z : Model 4) (aQ : (Fin 4 → ℝ) × ActualModelEnd) : ActualModelEnd :=
  (coordinateStepFactor S hS p z aQ.1 3).comp
    ((coordinateStepFactor S hS p z aQ.1 2).comp
      ((coordinateStepFactor S hS p z aQ.1 1).comp
        ((coordinateStepFactor S hS p z aQ.1 0).comp aQ.2)))

theorem fourCoordinateFrame_zero (hS : S.GeometryConditions) (p : Completion.Surface d)
    (z : Model 4) (Q : ActualModelEnd) : fourCoordinateFrame S hS p z (0,Q) = Q := by
  simp only [fourCoordinateFrame, coordinateStepFactor_zero, ContinuousLinearMap.id_comp]

theorem fourCoordinateFrame_smoothAt_zero (hS : S.GeometryConditions)
    (p : Completion.Surface d) (z : Model 4)
    {U : Set (Model 4 × ℝ)} {V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (hI : Icc (0 : ℝ) 1 ⊆ V)
    (hbox : ∀ k : Fin 4, U ×ˢ V ⊆ scaledCoordinateDomain S p k)
    (hz : (z,0) ∈ U) (Q : ActualModelEnd) :
    ContDiffAt ℝ ∞ (fourCoordinateFrame S hS p z) (0,Q) := by
  have hk (k : Fin 4) : ContDiffAt ℝ ∞
      (fun aQ : (Fin 4 → ℝ) × ActualModelEnd => coordinateStepFactor S hS p z aQ.1 k) (0,Q) :=
    (coordinateStepFactor_smoothAt_zero S hS p z k hU hV hI (hbox k) hz).comp
      (f := fun aQ : (Fin 4 → ℝ) × ActualModelEnd => aQ.1) (0,Q)
      contDiff_fst.contDiffAt
  have hcomp (f g : ((Fin 4 → ℝ) × ActualModelEnd) → ActualModelEnd)
      (hf : ContDiffAt ℝ ∞ f (0,Q)) (hg : ContDiffAt ℝ ∞ g (0,Q)) :
      ContDiffAt ℝ ∞ (fun w => (f w).comp (g w)) (0,Q) :=
    ((ContinuousLinearMap.compL ℝ AdjointModel AdjointModel AdjointModel).contDiff.contDiffAt.comp
      (0,Q) hf).clm_apply hg
  exact hcomp _ _ (hk 3) (hcomp _ _ (hk 2) (hcomp _ _ (hk 1)
    (hcomp _ _ (hk 0) contDiff_snd.contDiffAt)))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.coordinateVertex_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.coordinateStepFactor_smoothAt_zero
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.fourCoordinateFrame_zero
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.fourCoordinateFrame_smoothAt_zero
