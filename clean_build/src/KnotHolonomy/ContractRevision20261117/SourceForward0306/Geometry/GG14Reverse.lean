import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14Stage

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
local instance reverseFrameEndGroup : NormedAddCommGroup ActualModelEnd :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance reverseFrameEndSpace : NormedSpace ℝ ActualModelEnd :=
  ContinuousLinearMap.toNormedSpace
local instance reverseFrameOperatorGroup : NormedAddCommGroup (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance reverseFrameOperatorSpace : NormedSpace ℝ (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem coordinatePath_shift (z : Model 4) (k : Fin 4) (t s : ℝ) :
    coordinatePath (coordinatePath z k t) k s = coordinatePath z k (t+s) := by
  simp only [coordinatePath, add_smul, add_assoc]

theorem coordinateCoefficient_shift (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) (z : Model 4) (t s : ℝ) :
    coordinateCoefficient S hS p k (coordinatePath z k t,s) =
      coordinateCoefficient S hS p k (z,t+s) := by
  unfold coordinateCoefficient
  rw [coordinatePath_shift]

theorem coordinateOperator_shift (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) (z : Model 4) (t s : ℝ) :
    coordinateOperator S hS p k (coordinatePath z k t,s) =
      coordinateOperator S hS p k (z,t+s) := by
  unfold coordinateOperator
  rw [coordinateCoefficient_shift]

/- A reversed native coordinate path uses the same actual B and the actual
translated basepoint. Its endpoint is the inverse, not merely an abstract
pointwise inverse renamed as reverse transport. -/
theorem reverseEndpoint_eq_inverse_of_actual_curve (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4)
    {U : Set (Model 4 × ℝ)} {V : Set ℝ}
    (hI : Icc (0 : ℝ) 1 ⊆ V) (hbox : U ×ˢ V ⊆ scaledCoordinateDomain S p k)
    (z : Model 4) (t : ℝ) (hzt : (coordinatePath z k t,-t) ∈ U)
    (hsmall : ‖scaledCoefficientProfile S hS p k (coordinatePath z k t,-t)‖ < 1)
    (F : ℝ → ActualModelEnd) (hF0 : F 0 = ContinuousLinearMap.id ℝ AdjointModel)
    (Q : AdjointModel ≃L[ℝ] AdjointModel) (hQt : Q.toContinuousLinearMap = F t)
    (hF : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt F (coordinateOperator S hS p k (z,t+(-t)*s) (F (t+(-t)*s))) (t+(-t)*s)) :
    scaledEndpoint S hS p k (coordinatePath z k t,-t) = Q.symm.toContinuousLinearMap := by
  let G : ℝ → ActualModelEnd := fun u => (F (t+u)).comp Q.symm.toContinuousLinearMap
  have hG0 : G 0 = ContinuousLinearMap.id ℝ AdjointModel := by
    dsimp [G]
    rw [add_zero, ←hQt]
    apply ContinuousLinearMap.ext
    intro v
    exact Q.apply_symm_apply v
  have hG : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt G (coordinateOperator S hS p k (coordinatePath z k t,(-t)*s)
        (G ((-t)*s))) ((-t)*s) := by
    intro s hs
    let L : ActualModelEnd →L[ℝ] ActualModelEnd :=
      (ContinuousLinearMap.compL ℝ AdjointModel AdjointModel AdjointModel).flip Q.symm.toContinuousLinearMap
    have htshift : HasDerivAt (fun u : ℝ => t+u) 1 ((-t)*s) :=
      (hasDerivAt_id ((-t)*s)).const_add t
    have hh : HasDerivAt (fun u => F (t+u))
        ((1 : ℝ) • coordinateOperator S hS p k (z,t+(-t)*s) (F (t+(-t)*s))) ((-t)*s) :=
      (hF s hs).scomp ((-t)*s) htshift
    have hh' : HasDerivAt (fun u => F (t+u))
        (coordinateOperator S hS p k (z,t+(-t)*s) (F (t+(-t)*s))) ((-t)*s) := by
      simpa only [one_smul] using hh
    have hd := L.hasFDerivAt.comp_hasDerivAt ((-t)*s) hh'
    rw [coordinateOperator_shift]
    exact hd
  have h := scaledEndpoint_eq_actual_curve S hS p k hI hbox hzt hsmall G hG0 hG
  simpa only [G, add_neg_cancel, hF0, ContinuousLinearMap.id_comp] using h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.coordinateOperator_shift
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.reverseEndpoint_eq_inverse_of_actual_curve
