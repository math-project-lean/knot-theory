import KnotHolonomy.ContractRevision20261125.P003.BoundaryAdjointModel
import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02

/-! Pullback of the coefficient supplied by the original hS.coverConnection.
The input lift in these local calculus lemmas is to be constructed from the
original metric; its existence is not added to the P003 external inputs.
No connection matrix, jet estimate, or integrability premise is substituted. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryCoverConnectionPullback
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open ASDAdjoint BoundaryAdjointModel

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}

/-- Exactly the coefficient whose existence is already part of hS. -/
def originalCoefficient (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (a : Completion.Surface d) : Model 4 → Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel :=
  Classical.choose (hS.coverConnection a)

theorem originalCoefficient_spec (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (a : Completion.Surface d) :
    CoverConnectionCondition S.bundle (S.atlas.charts a) S.adjoint S.reference.val.val
      S.nativeAdjoint (originalCoefficient S hS a) :=
  Classical.choose_spec (hS.coverConnection a)

def coefficientConjugation : (AdjointModel →L[ℝ] AdjointModel) →L[ℝ]
    (HilbertSU2 →L[ℝ] HilbertSU2) :=
  ((ContinuousLinearMap.compL ℝ HilbertSU2 AdjointModel HilbertSU2).flip
    modelIdentification.val.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (ContinuousLinearMap.compL ℝ AdjointModel AdjointModel HilbertSU2
      modelIdentification.val.toContinuousLinearEquiv.toContinuousLinearMap)

theorem coefficientConjugation_apply (B : AdjointModel →L[ℝ] AdjointModel) (v : HilbertSU2) :
    coefficientConjugation B v = modelIdentification.val (B (modelIdentification.val.symm v)) := rfl

def coefficientAdapter : (Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel) →L[ℝ]
    (Model 4 →L[ℝ] HilbertSU2 →L[ℝ] HilbertSU2) :=
  ((ContinuousLinearEquiv.refl ℝ (Model 4)).arrowCongr
    (modelIdentification.val.toContinuousLinearEquiv.arrowCongr
      modelIdentification.val.toContinuousLinearEquiv)).toContinuousLinearMap

def hilbertCoefficient (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (a : Completion.Surface d) (x : Model 4) :
    Model 4 →L[ℝ] HilbertSU2 →L[ℝ] HilbertSU2 :=
  coefficientAdapter (originalCoefficient S hS a x)

theorem hilbertCoefficient_apply (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (a : Completion.Surface d) (x v : Model 4) (w : HilbertSU2) :
    hilbertCoefficient S hS a x v w =
      modelIdentification.val (originalCoefficient S hS a x v (modelIdentification.val.symm w)) := rfl

theorem hilbertCoefficient_smooth (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (a : Completion.Surface d) :
    ContDiffOn ℝ ∞ (hilbertCoefficient S hS a)
      (ASDGeometry.uniformizingSource S.completion n (S.atlas.charts a).chart) := by
  have hc := ContinuousLinearMap.contDiff (𝕜 := ℝ)
    (E := Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel)
    (F := Model 4 →L[ℝ] HilbertSU2 →L[ℝ] HilbertSU2) (n := ∞) coefficientAdapter
  have h := hc.comp_contDiffOn (originalCoefficient_spec S hS a).1
  convert h using 1
  rfl

theorem hilbertCoefficient_skew (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (a : Completion.Surface d) (z : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion n (S.atlas.charts a).chart)
    (v : Model 4) (w y : HilbertSU2) :
    inner ℝ (hilbertCoefficient S hS a z v w) y +
      inner ℝ w (hilbertCoefficient S hS a z v y) = 0 := by
  let e := modelIdentification.val
  let B := originalCoefficient S hS a z v
  change inner ℝ (e (B (e.symm w))) y + inner ℝ w (e (B (e.symm y))) = 0
  calc
    inner ℝ (e (B (e.symm w))) y + inner ℝ w (e (B (e.symm y))) =
        inner ℝ (e (B (e.symm w))) (e (e.symm y)) +
          inner ℝ (e (e.symm w)) (e (B (e.symm y))) := by simp only [e.apply_symm_apply]
    _ = inner ℝ (B (e.symm w)) (e.symm y) + inner ℝ (e.symm w) (B (e.symm y)) := by
      rw [e.inner_map_map,e.inner_map_map]
    _ = 0 := (originalCoefficient_spec S hS a).2.1 z hz v (e.symm w) (e.symm y)

/-- Actual differential pullback; direction is the first connection slot. -/
def nativeCoefficient (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (a : Completion.Surface d) (L : Model 3 → Model 4) (x : Model 3) :
    Model 3 →L[ℝ] HilbertSU2 →L[ℝ] HilbertSU2 :=
  (hilbertCoefficient S hS a (L x)).comp (fderiv ℝ L x)

theorem nativeCoefficient_apply (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (a : Completion.Surface d) (L : Model 3 → Model 4) (x v : Model 3) (w : HilbertSU2) :
    nativeCoefficient S hS a L x v w =
      modelIdentification.val (originalCoefficient S hS a (L x) (fderiv ℝ L x v)
        (modelIdentification.val.symm w)) := rfl

theorem nativeCoefficient_smooth (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (a : Completion.Surface d) (L : Model 3 → Model 4) (U : Set (Model 3))
    (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L U)
    (hLU : MapsTo L U (ASDGeometry.uniformizingSource S.completion n (S.atlas.charts a).chart)) :
    ContDiffOn ℝ ∞ (nativeCoefficient S hS a L) U := by
  exact NativeFiniteJets.clmComp_smooth
    ((hilbertCoefficient_smooth S hS a).comp hL hLU)
    (hL.fderiv_of_isOpen (m := ∞) hU (by simp))

theorem nativeCoefficient_skew (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (a : Completion.Surface d) (L : Model 3 → Model 4) (x v : Model 3)
    (hx : L x ∈ ASDGeometry.uniformizingSource S.completion n (S.atlas.charts a).chart)
    (w y : HilbertSU2) :
    inner ℝ (nativeCoefficient S hS a L x v w) y +
      inner ℝ w (nativeCoefficient S hS a L x v y) = 0 :=
  hilbertCoefficient_skew S hS a (L x) hx (fderiv ℝ L x v) w y

/-- The original native connection readback, before the local lift chain rule.
Every section and tangent here is the original physical one in hS. -/
theorem original_connection_readback (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (a : Completion.Surface d) (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts a).chart) (v : Model 4) :
    modelIdentification.val
      (fderivWithin ℝ (localLift S.bundle (S.atlas.charts a) T)
        (OffAxisSource (G := S.completion) n (S.atlas.charts a).chart) z.val v) +
      hilbertCoefficient S hS a z.val v
        (modelIdentification.val (localLift S.bundle (S.atlas.charts a) T z.val)) =
      modelIdentification.val ((S.atlas.charts a).fiberIsometry z
        (S.nativeAdjoint.val T (coverPoint n (S.atlas.charts a).chart z)
          (coverTangent n (S.atlas.charts a).chart z v))) := by
  have h := congrArg modelIdentification.val ((originalCoefficient_spec S hS a).2.2 T hT z v)
  simpa only [map_add,hilbertCoefficient_apply,LinearIsometryEquiv.symm_apply_apply] using h

#print axioms nativeCoefficient_smooth
#print axioms original_connection_readback

end KnotHolonomy.ContractRevision20261125.P003.BoundaryCoverConnectionPullback
