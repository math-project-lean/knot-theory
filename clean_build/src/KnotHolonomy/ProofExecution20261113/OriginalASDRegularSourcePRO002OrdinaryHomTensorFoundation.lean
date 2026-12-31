import KnotHolonomy.ProofExecution20261113.AdjointTensorEvaluation
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

noncomputable section
open Set Function Bundle Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 150000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryRankOneTensorReturn
universe u

variable {K : Representative} {disk : ImmersedDisk K}
variable (G : Completion.Geometry disk) (E : ASDSectors.FramedSU2Bundle disk G)
  (J : ASDAdjoint.Geometry E)
local notation "P" => ASDGeometry.Complement G
local notation "Ad" => ASDAdjoint.AdjointModel
local notation "AV" => ASDAdjoint.Fiber E
/-- The original tangent family, with its actual complement chart instance. -/
abbrev actualTangentFamily : P → Type := by
  letI := ASDGeometry.complementCharts G
  exact TangentSpace (𝓡 4) (M := P)

local notation "TV" => actualTangentFamily G

local notation "HV" => fun q : P => TV q →L[ℝ] AV q

local instance : ∀ q : P, ContinuousSMul ℝ (AV q) := fun _ =>
  IsBoundedSMul.continuousSMul

/-- The original rank-one covariant tensor carried by the actual Hom bundle. -/
def tensorOfActualHom (T : ∀ q : P, TV q →L[ℝ] AV q) : ASDAdjoint.CovariantTensor E 1 :=
  fun q => ContinuousMultilinearMap.ofSubsingleton ℝ (TV q) (AV q) (0 : Fin 1) (T q)

theorem tensorOfActualHom_apply (T : ∀ q : P, TV q →L[ℝ] AV q) (q : P) (v : Fin 1 → TV q) :
    tensorOfActualHom G E T q v = T q (v 0) :=
  rfl

/-- Smooth actual Hom sections give the original SmoothTensor predicate,
using all local smooth tangent fields. No preferred-frame measurability is assumed. -/
theorem actual_smooth_hom_section_is_original_rank_one_smooth_tensor :
    letI := ASDGeometry.complementCharts G
    letI := ASDGeometry.complementManifold G
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (T : ∀ q : P, TV q →L[ℝ] AV q),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Model 4 →L[ℝ] Ad)) ∞
      (fun q => (⟨q,T q⟩ : TotalSpace (Model 4 →L[ℝ] Ad) HV)) →
    CovariantSobolev.SmoothTensor Ad (tensorOfActualHom G E T) := by
  letI := ASDGeometry.complementCharts G
  letI := ASDGeometry.complementManifold G
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro T hT
  apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J _).mpr
  intro U _ Y hY
  simpa only [tensorOfActualHom_apply] using
    (ContMDiffOn.clm_bundle_apply (E₁ := TV) (E₂ := AV)
      (F₁ := Model 4) (F₂ := Ad) (b := fun q : P => q)
      hT.contMDiffOn (hY 0))

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryRankOneTensorReturn
