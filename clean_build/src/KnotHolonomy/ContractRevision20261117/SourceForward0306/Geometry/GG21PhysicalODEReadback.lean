import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17PhysicalParallel
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhysicalODEReadback
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG13 Geometry.GG13CoverLift Geometry.GG13CoverNative Geometry.GG17PhysicalConnection
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (p : Completion.Surface d)

def physicalFibreCurve (γ : ℝ→Model 4)
    (hγ : ∀ t,γ t∈OffAxisSource (G:=S.completion) nu (S.atlas.charts p).chart)
    (V : ℝ→AdjointModel) (t : ℝ) : Fiber S.bundle (physicalCurve S p γ hγ t) :=
  ((S.atlas.charts p).fiberIsometry ⟨γ t,hγ t⟩).symm (V t)

/-- Intrinsic original covariant-parallel test relation for a constructed
candidate. It is an internal equivalence hypothesis, not a new SOURCE input. -/
def OriginalMetricParallelAt (γ : ℝ→Model 4)
    (hγ : ∀ t,γ t∈OffAxisSource (G:=S.completion) nu (S.atlas.charts p).chart)
    (V : ℝ→AdjointModel) (t : ℝ) : Prop := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  exact ∀ (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T),
    HasDerivAt (fun s=>inner ℝ (physicalFibreCurve S p γ hγ V s) (T (physicalCurve S p γ hγ s)))
      (inner ℝ (physicalFibreCurve S p γ hγ V t)
        (S.nativeAdjoint.val T (physicalCurve S p γ hγ t)
          (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (physicalCurve S p γ hγ) t
            ((NormedSpace.fromTangentSpace (𝕜:=ℝ) t).symm 1)))) t

/-- The converse dictionary uses actual smooth sections with arbitrary value,
not a newly postulated test density or a supplied holonomy conclusion. -/
theorem nativeODE_of_originalMetricParallel (γ : ℝ→Model 4)
    (hγ : ∀ t,γ t∈OffAxisSource (G:=S.completion) nu (S.atlas.charts p).chart)
    (V : ℝ→AdjointModel) (t : ℝ) (γdot : Model 4) (Vdot : AdjointModel)
    (hdγ : HasDerivAt γ γdot t) (hdV : HasDerivAt V Vdot t)
    (hparallel : OriginalMetricParallelAt S p γ hγ V t) :
    Vdot=-(actualReferenceCoverCoefficients S hS p (γ t) γdot (V t)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have hall (a : AdjointModel) :
      inner ℝ (Vdot+actualReferenceCoverCoefficients S hS p (γ t) γdot (V t)) a=0 := by
    obtain ⟨T,hT,hvalue⟩ := actual_localLift_value_exists S p ⟨γ t,hγ t⟩ a
    let f : ℝ→AdjointModel := fun s=>localLift S.bundle (S.atlas.charts p) T (γ s)
    have hf := ((actual_localLift_smoothAt S p T hT ⟨γ t,hγ t⟩).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t hdγ
    have hcalc := HasDerivAt.inner ℝ hdV hf
    have hp := hparallel T hT
    have heq : (fun s=>inner ℝ (physicalFibreCurve S p γ hγ V s)
        (T (physicalCurve S p γ hγ s)))=(fun s=>inner ℝ (V s) (f s)) := by
      funext s
      have hi := ((S.atlas.charts p).fiberIsometry ⟨γ s,hγ s⟩).inner_map_map
        (physicalFibreCurve S p γ hγ V s) (T (physicalCurve S p γ hγ s))
      simpa only [physicalFibreCurve,LinearIsometryEquiv.apply_symm_apply,
        localLift,dif_pos (hγ s),physicalCurve,f] using hi.symm
    rw [heq] at hp
    have hi := ((S.atlas.charts p).fiberIsometry ⟨γ t,hγ t⟩).inner_map_map
      (physicalFibreCurve S p γ hγ V t)
      (S.nativeAdjoint.val T (physicalCurve S p γ hγ t)
        (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (physicalCurve S p γ hγ) t
          ((NormedSpace.fromTangentSpace (𝕜:=ℝ) t).symm 1)))
    rw [original_section_along_curve S hS p γ hγ t γdot hdγ T hT] at hi
    simp only [physicalFibreCurve,LinearIsometryEquiv.apply_symm_apply] at hi
    dsimp only [physicalFibreCurve] at hp
    erw [←hi] at hp
    have he := hcalc.unique hp
    rw [←hf.deriv,inner_add_right,hvalue] at he
    simp only [Function.comp_def,hvalue] at he
    have hs := actualReferenceCoverCoefficients_skew S hS p (γ t) (hγ t).1 γdot (V t) a
    rw [inner_add_left]
    linarith
  have hi := hall (Vdot+actualReferenceCoverCoefficients S hS p (γ t) γdot (V t))
  have hn : ‖Vdot+actualReferenceCoverCoefficients S hS p (γ t) γdot (V t)‖^2=0 := by
    simpa only [real_inner_self_eq_norm_sq] using hi
  have hzero : Vdot+actualReferenceCoverCoefficients S hS p (γ t) γdot (V t)=0 :=
    norm_eq_zero.mp (by nlinarith [norm_nonneg (Vdot+actualReferenceCoverCoefficients S hS p (γ t) γdot (V t))])
  exact eq_neg_of_add_eq_zero_left hzero

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhysicalODEReadback
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhysicalODEReadback.nativeODE_of_originalMetricParallel
