import P012IncomingFrame

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.P012IncomingFrame
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint
open EndpointIndexContracts ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingPhysicalSeam001 SourceActualTwoCapEndFrame

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (theta : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (hAb : AbelianBoundary S)
local notation "P" => IncomingPuncturedCollarParameters x d
local notation "Ip" => (𝓡 3).prod 𝓘(ℝ,ℝ)

/-- Native cap expression with its actual vector slot. -/
def capSeamExpression (c : Model 4 → P) (z : Model 4 × AdjointModel) : AdjointModel :=
  frameOperator x d S hS theta hR hAb (c z.1) z.2

/-- Retained expression obtained from the actual physical frame by the original
    end-frame trivialization at the actual cap-to-retained posting. -/
def retainedSeamExpression (c : Model 4 → P) (z : Model 4 × AdjointModel) : AdjointModel :=
  actualEndAdjointFrame S.bundle false
    (incomingWholePuncturedRetainedPosting x d n S.completion (c z.1))
    (incomingWholePuncturedRetainedPosting_mem x d n S.completion (c z.1))
    (frame x d S hS theta hR hAb (c z.1) z.2)

theorem cap_retained_expression (c : Model 4 → P) :
    retainedSeamExpression x d S hS theta hR hAb c =
      capSeamExpression x d S hS theta hR hAb c := by
  funext z
  exact frame_readback x d S hS theta hR hAb (c z.1) z.2

/-- The inverse cap expression is the actual inverse gauge operator. -/
def capInverseExpression (c : Model 4 → P) (z : Model 4 × AdjointModel) : AdjointModel :=
  inverseOperator x d S hS theta hR hAb (c z.1) z.2

/-- Inverse of the same physical frame, with the physical fibre argument made
    by the original end-frame isometry. -/
def retainedInverseExpression (c : Model 4 → P) (z : Model 4 × AdjointModel) : AdjointModel :=
  (frame x d S hS theta hR hAb (c z.1)).symm
    ((actualEndAdjointFrame S.bundle false
      (incomingWholePuncturedRetainedPosting x d n S.completion (c z.1))
      (incomingWholePuncturedRetainedPosting_mem x d n S.completion (c z.1))).symm z.2)

theorem cap_retained_inverse_expression (c : Model 4 → P) :
    retainedInverseExpression x d S hS theta hR hAb c =
      capInverseExpression x d S hS theta hR hAb c := by
  funext z
  unfold retainedInverseExpression capInverseExpression
  rw [inverse_readback, LinearIsometryEquiv.apply_symm_apply]

/-- Joint smoothness includes all base and fibre variables in every original
    smooth product coordinate map. -/
theorem cap_expression_joint_smooth (c : Model 4 → P)
    (hc : ContMDiff 𝓘(ℝ,Model 4) Ip ∞ c) :
    ContDiff ℝ ∞ (capSeamExpression x d S hS theta hR hAb c) := by
  have h : ContDiff ℝ ∞ (fun y => frameOperator x d S hS theta hR hAb (c y)) :=
    contMDiff_iff_contDiff.mp ((frameOperator_smooth x d S hS theta hR hAb).comp hc)
  exact (h.comp contDiff_fst).clm_apply contDiff_snd

theorem inverse_expression_joint_smooth (c : Model 4 → P)
    (hc : ContMDiff 𝓘(ℝ,Model 4) Ip ∞ c) :
    ContDiff ℝ ∞ (capInverseExpression x d S hS theta hR hAb c) := by
  have h : ContDiff ℝ ∞ (fun y => inverseOperator x d S hS theta hR hAb (c y)) :=
    contMDiff_iff_contDiff.mp ((inverseOperator_smooth x d S hS theta hR hAb).comp hc)
  exact (h.comp contDiff_fst).clm_apply contDiff_snd

/-- Every finite mixed seam jet, with arbitrary spatial, clock and fibre
    directions, is equal after the actual physical cap-to-retained posting. -/
theorem all_finite_mixed_seam_jets (c : Model 4 → P) (m : ℕ)
    (z : Model 4 × AdjointModel) (v : Fin m → Model 4 × AdjointModel) :
    iteratedFDeriv ℝ m (retainedSeamExpression x d S hS theta hR hAb c) z v =
      iteratedFDeriv ℝ m (capSeamExpression x d S hS theta hR hAb c) z v := by
  rw [cap_retained_expression]

/-- The same all-orders statement for the true inverse, including mixed slots. -/
theorem all_finite_mixed_inverse_seam_jets (c : Model 4 → P) (m : ℕ)
    (z : Model 4 × AdjointModel) (v : Fin m → Model 4 × AdjointModel) :
    iteratedFDeriv ℝ m (retainedInverseExpression x d S hS theta hR hAb c) z v =
      iteratedFDeriv ℝ m (capInverseExpression x d S hS theta hR hAb c) z v := by
  rw [cap_retained_inverse_expression]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.P012IncomingFrame
