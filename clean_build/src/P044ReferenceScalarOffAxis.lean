import P044ProjectionTrace

/-! Intrinsic projected trace of the original represented reference.
This is the genuine compensated formula on the actual off-axis domain,
using the same physical ambient curvature, projection, and raw Thom form.
The PH04 axis theorem extends this identity continuously in tangential slots.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044OffAxis
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry ASDReference
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261029
open ActualNormalResidueAlgebra ActualReferenceChernWeilCoefficients
open ActualNormalReferenceThomCurvature ActualProjectedCurvatureThomForm
open P044Projection

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)

theorem residue_projected_trace (q : Complement S.completion)
    (hq : q.val ∈ S.normalReduction.neighborhood) :
    LinearMap.trace ℂ (S.bundle.Fiber q)
      ((complexRestrictedResidue S q hq).toLinearMap.comp
        (S.normalReduction.projection ⟨q.val,hq⟩).toLinearMap) = Complex.I := by
  have hcomp : (complexRestrictedResidue S q hq).toLinearMap.comp
      (S.normalReduction.projection ⟨q.val,hq⟩).toLinearMap =
        Complex.I • (S.normalReduction.projection ⟨q.val,hq⟩).toLinearMap := by
    ext v
    change residueAction S.bundle S.normalReduction ⟨q.val,hq⟩
      (S.normalReduction.projection ⟨q.val,hq⟩ v) =
        Complex.I • (S.normalReduction.projection ⟨q.val,hq⟩ v)
    simp [residueAction, S.normalReduction.idempotent, two_smul]
  have htrace : LinearMap.trace ℂ (S.bundle.Fiber q)
      (S.normalReduction.projection ⟨q.val,hq⟩).toLinearMap = 1 :=
    projection_trace S.bundle S.normalReduction ⟨q.val,hq⟩
  rw [hcomp, map_smul, htrace]
  simp

local instance originalAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model S.bundle.AmbientFiber) := by
  letI := S.completion.ambientCharts
  exact FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
    (F := SU2Model) (E := S.bundle.AmbientFiber)

variable (e : letI := S.completion.ambientCharts;
  Trivialization SU2Model
    (TotalSpace.proj : TotalSpace SU2Model S.bundle.AmbientFiber → Completion.Ambient d))
  [e.IsLinear ℂ] [MemTrivializationAtlas e]

theorem represented_reference_projected_trace
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F)
    (q : Complement S.completion) (he : q.val ∈ e.baseSet)
    (hq : q.val ∈ S.normalReduction.neighborhood)
    (v w : TangentSpace (𝓡 4) q) :
    (LinearMap.trace ℂ (S.bundle.Fiber q)
      ((AdjointFiber.toEnd _ (F q ![v,w])).toLinearMap.comp
        (S.normalReduction.projection ⟨q.val,hq⟩).toLinearMap)).im =
      actualComplementProjectedCurvatureTwoForm S hS q hq ![v,w] +
        2 * Real.pi * omega * actualThomCoefficient S q v w := by
  rw [represented_reference_endomorphism S hS e F hF q he hq v w]
  simp only [normalReferenceEndomorphism, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, LinearMap.add_comp, LinearMap.smul_comp,
    map_add, map_smul, smul_eq_mul]
  rw [residue_projected_trace S q hq]
  simp only [Complex.add_im]
  rw [← actualComplementProjectedCurvatureTwoForm_pair S hS e q he hq v w]
  simp

theorem represented_reference_model_entry_im
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F)
    (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts s).chart)
    (he : (coverPoint n (S.atlas.charts s).chart z).val ∈ e.baseSet)
    (hq : (coverPoint n (S.atlas.charts s).chart z).val ∈ S.normalReduction.neighborhood)
    (v w : Model 4) :
    (modelMatrix ((S.atlas.charts s).fiberIsometry z
      (F (coverPoint n (S.atlas.charts s).chart z)
        ![coverTangent n (S.atlas.charts s).chart z v,
          coverTangent n (S.atlas.charts s).chart z w])) 0 0).im =
      actualComplementProjectedCurvatureTwoForm S hS
        (coverPoint n (S.atlas.charts s).chart z) hq
        ![coverTangent n (S.atlas.charts s).chart z v,
          coverTangent n (S.atlas.charts s).chart z w] +
      2 * Real.pi * omega * actualThomCoefficient S
        (coverPoint n (S.atlas.charts s).chart z)
        (coverTangent n (S.atlas.charts s).chart z v)
        (coverTangent n (S.atlas.charts s).chart z w) := by
  rw [atlas_model_entry_eq_projected_trace S hS s z hq]
  exact represented_reference_projected_trace S hS e F hF _ he hq _ _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044OffAxis
