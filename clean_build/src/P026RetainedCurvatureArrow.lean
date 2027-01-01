import P026RetainedConnectionArrow
import P026GeneralCartan
import P026RecoveryBasis
import P026RetainedCurvature

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026CurvatureArrow
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 NativeCoverCoefficientCurvature
open NativeWeakCurvatureConstruction
open Geometry.GG13 Geometry.GG26CanonicalFibre Geometry.GG32Recovery
open P026ReferenceArrow P026ArrowCurvature
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (p q : Completion.Surface d)
  (F : OrbifoldTransition S.bundle (S.atlas.charts p) (S.atlas.charts q))

private theorem transport_bracket
    {a b : Complement S.completion} (h : b = a) (u v : Fiber S.bundle a) :
    h.symm ▸ originalFibreBracket u v =
      originalFibreBracket (h.symm ▸ u) (h.symm ▸ v) := by
  subst b
  rfl

theorem transition_bracket_off_axis
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (hz : z.val ∈ F.change.source) (a b : AdjointModel) :
    F.linear z.val (actualCommutator SU2Model a b) =
      actualCommutator SU2Model (F.linear z.val a) (F.linear z.val b) := by
  let w := transitionPoint S p q F z hz
  have hb := transitionPoint_base S p q F z hz
  let u := ((S.atlas.charts p).fiberIsometry z).symm a
  let v := ((S.atlas.charts p).fiberIsometry z).symm b
  have hu : (S.atlas.charts p).fiberIsometry z u = a := by
    exact ((S.atlas.charts p).fiberIsometry z).apply_symm_apply a
  have hv : (S.atlas.charts p).fiberIsometry z v = b := by
    exact ((S.atlas.charts p).fiberIsometry z).apply_symm_apply b
  have hbr := originalChart_bracket S p z u v
  rw [hu,hv] at hbr
  change F.linear z.val (Geometry.GG16.actualModelBracket a b) =
    Geometry.GG16.actualModelBracket (F.linear z.val a) (F.linear z.val b)
  rw [← hbr]
  rw [F.actual_transition z w hz rfl hb (originalFibreBracket u v)]
  rw [transport_bracket S hb u v, originalChart_bracket S q w]
  rw [← F.actual_transition z w hz rfl hb u,
    ← F.actual_transition z w hz rfl hb v, hu, hv]

/-- Bracket compatibility of the actual original transition extends to its
full source from the regular-locus original fibre identity. -/
theorem transition_bracket (z : Model 4) (hz : z ∈ F.change.source)
    (a b : AdjointModel) :
    F.linear z (actualCommutator SU2Model a b) =
      actualCommutator SU2Model (F.linear z a) (F.linear z b) := by
  have hE : ContDiffOn ℝ ∞ (fibre S p q F) F.change.source := F.linear_smooth
  have hleft : ContinuousOn (fun y => fibre S p q F y (actualCommutator SU2Model a b))
      F.change.source := (hE.clm_apply contDiffOn_const).continuousOn
  have hright : ContinuousOn (fun y => actualCommutator SU2Model
      (fibre S p q F y a) (fibre S p q F y b)) F.change.source := by
    change ContinuousOn (fun y => commutatorContinuous SU2Model
      (fibre S p q F y a) (fibre S p q F y b)) F.change.source
    exact (((contDiffOn_const : ContDiffOn ℝ ∞
      (fun _ : Model 4 => commutatorContinuous SU2Model) F.change.source).clm_apply
      (hE.clm_apply contDiffOn_const)).clm_apply
      (hE.clm_apply contDiffOn_const)).continuousOn
  have he : EqOn (fun y => fibre S p q F y (actualCommutator SU2Model a b))
      (fun y => actualCommutator SU2Model (fibre S p q F y a) (fibre S p q F y b))
      (F.change.source ∩ OffAxisSource (G := S.completion) n (S.atlas.charts p).chart) :=
    fun y hy => transition_bracket_off_axis S p q F ⟨y,hy.2⟩ hy.1 a b
  apply he.of_subset_closure hleft hright (fun y hy => hy.1) ?_ hz
  intro y hy
  exact F.change.open_source.inter_closure ⟨hy,
    actualUniformizingSource_subset_closure_offAxis S.completion n (S.atlas.charts p).chart
      (F.source_subset hy)⟩

/-- The literal original inhomogeneous coefficient law gives actual
operator-curvature covariance with the true derivative in both slots. -/
theorem operator_curvature_transition (hS : S.GeometryConditions)
    (z : Model 4) (hz : z ∈ F.change.source) (v w : Model 4) (a : AdjointModel) :
    coverOperatorCurvature (referenceCoverCoefficients S hS q) (F.change z)
      (fderiv ℝ F.change z v) (fderiv ℝ F.change z w) (F.linear z a) =
      F.linear z (coverOperatorCurvature (referenceCoverCoefficients S hS p) z v w a) := by
  have hBp := ((referenceCoverCoefficients_condition S hS p).1.contDiffAt
    ((S.atlas.charts p).uniformizing_open.mem_nhds (F.source_subset hz))).differentiableAt (by simp)
  have hBq := ((referenceCoverCoefficients_condition S hS q).1.contDiffAt
    ((S.atlas.charts q).uniformizing_open.mem_nhds
      (F.target_subset (F.change.map_source hz)))).differentiableAt (by simp)
  have hf := F.smooth.contDiffAt (F.change.open_source.mem_nhds hz)
  have hE : ContDiffAt ℝ ∞ (fibre S p q F) z :=
    F.linear_smooth.contDiffAt (F.change.open_source.mem_nhds hz)
  have hc : ∀ᶠ y in 𝓝 z, ∀ b a,
      referenceCoverCoefficients S hS q (F.change y) (fderiv ℝ F.change y b)
        (fibre S p q F y a) =
      fibre S p q F y (referenceCoverCoefficients S hS p y b a) -
        fderiv ℝ (fibre S p q F) y b a := by
    filter_upwards [F.change.open_source.mem_nhds hz] with y hy
    exact coefficients_transition S p q F hS y hy
  have h := curvature_change (referenceCoverCoefficients S hS p)
    (referenceCoverCoefficients S hS q) F.change (fibre S p q F)
    z hBp hBq hf hE hc v w a
  have ho : operatorCurvature (referenceCoverCoefficients S hS q) (F.change z)
      (fderiv ℝ F.change z v) (fderiv ℝ F.change z w) (fibre S p q F z a) =
      fibre S p q F z (operatorCurvature (referenceCoverCoefficients S hS p) z v w a) := by
    simpa only [operatorCurvature_apply] using h
  exact ho

/-- Actual recovered two-slot curvature covariance, including every axis
point of the original overlap. No curvature or fixedness premise is added. -/
theorem recovered_curvature_transition (hS : S.GeometryConditions)
    (z : Model 4) (hz : z ∈ F.change.source) (v w : Model 4) :
    recoveredCoverBilinear (referenceCoverCoefficients S hS q) (F.change z)
      (fderiv ℝ F.change z v) (fderiv ℝ F.change z w) =
      F.linear z (recoveredCoverBilinear (referenceCoverCoefficients S hS p) z v w) :=
  curvatureRecovery_natural (F.linear z) (transition_bracket S p q F z hz)
    _ _ (operator_curvature_transition S p q F hS z hz v w)

#print axioms recovered_curvature_transition
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026CurvatureArrow
