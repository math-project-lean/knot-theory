import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomTensorFoundation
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
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryRankOneTensorReturn
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true
set_option backward.isDefEq.respectTransparency.types true
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryRankOneTensorReturn
universe u

variable {K : Representative} {disk : ImmersedDisk K}
variable (G : Completion.Geometry disk) (E : ASDSectors.FramedSU2Bundle disk G)
  (J : ASDAdjoint.Geometry E)
local notation "P" => ASDGeometry.Complement G
local notation "Ad" => ASDAdjoint.AdjointModel
local notation "AV" => ASDAdjoint.Fiber E
local notation "TV" => actualTangentFamily G
local notation "HV" => fun q : P => TV q →L[ℝ] AV q

/-- Install the original fiber structures explicitly.  The transparent
reconstruction through `ASDAdjoint.Fiber` is deliberately avoided below. -/
local instance : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
  fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
local instance : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
  fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
local instance : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
  fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
local instance : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
  fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
local instance : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
  fun q => ASDAdjoint.fiberFiniteDimensional E q
local instance : ∀ q : P, CompleteSpace (E.Fiber q) :=
  fun q => ASDAdjoint.fiberCompleteSpace E q
local instance : ∀ q : P, NormedAddCommGroup (AV q) :=
  fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
local instance : ∀ q : P, InnerProductSpace ℝ (AV q) :=
  fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
local instance : ∀ q : P, NormedSpace ℝ (AV q) :=
  fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))

/-- Fix the operator-norm model once. Reconstructing the nested Hom model
instances inside every inverse-trivialization equality caused the previous
attempt's repeated definitional-reduction work. -/
local instance : NormedAddCommGroup (Model 4 →L[ℝ] Ad) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Model 4 →L[ℝ] Ad) :=
  ContinuousLinearMap.toNormedSpace

local instance : ∀ q : P, ContinuousSMul ℝ (AV q) := fun _ =>
  IsBoundedSMul.continuousSMul

/-- Actual anchored Hom return before applying the physical cutoff. -/
@[irreducible] def actualHomChartReturn (a : P) (f : P → Model 4 →L[ℝ] Ad) :
    ∀ q : P, TV q →L[ℝ] AV q := by
  letI := ASDGeometry.complementCharts G
  letI := ASDGeometry.complementManifold G
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  exact fun q => Bundle.Trivialization.symmL (F := Model 4 →L[ℝ] Ad)
    (E := HV) ℝ (trivializationAt (Model 4 →L[ℝ] Ad) HV a) q (f q)

@[irreducible] def actualHomChartRead (a q : P) (T : TV q →L[ℝ] AV q) : Model 4 →L[ℝ] Ad := by
  letI := ASDGeometry.complementCharts G
  letI := ASDGeometry.complementManifold G
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  exact Bundle.Trivialization.continuousLinearMapAt (F := Model 4 →L[ℝ] Ad)
    (E := HV) ℝ (trivializationAt (Model 4 →L[ℝ] Ad) HV a) q T

theorem actual_hom_chart_read_returns_the_same_value :
    letI := ASDGeometry.complementCharts G
    letI := ASDGeometry.complementManifold G
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (a q : P), q ∈ (trivializationAt (Model 4 →L[ℝ] Ad) HV a).baseSet →
    ∀ (f : P → Model 4 →L[ℝ] Ad),
    actualHomChartRead G E J a q (actualHomChartReturn G E J a f q) = f q := by
  letI := ASDGeometry.complementCharts G
  letI := ASDGeometry.complementManifold G
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro a q hq f
  unfold actualHomChartRead actualHomChartReturn
  exact Bundle.Trivialization.continuousLinearMapAt_symmL (R := ℝ)
    (F := Model 4 →L[ℝ] Ad) (E := HV)
    (trivializationAt (Model 4 →L[ℝ] Ad) HV a) hq (f q)

theorem actual_hom_chart_return_recovers_the_same_native_hom :
    letI := ASDGeometry.complementCharts G
    letI := ASDGeometry.complementManifold G
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (a q : P), q ∈ (trivializationAt (Model 4 →L[ℝ] Ad) HV a).baseSet →
    ∀ (T : TV q →L[ℝ] AV q),
    actualHomChartReturn G E J a (fun _ => actualHomChartRead G E J a q T) q = T := by
  letI := ASDGeometry.complementCharts G
  letI := ASDGeometry.complementManifold G
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro a q hq T
  unfold actualHomChartReturn actualHomChartRead
  exact Bundle.Trivialization.symmL_continuousLinearMapAt (R := ℝ)
    (F := Model 4 →L[ℝ] Ad) (E := HV)
    (trivializationAt (Model 4 →L[ℝ] Ad) HV a) hq T

/-- Fixed-anchor inverse trivialization, followed by the actual physical
cutoff, is a smooth global native rank-one tensor. Admission of its literal
weighted jets to the original Sobolev core is a separate obligation. -/
theorem actual_compact_chart_hom_return_is_original_smooth :
    letI := ASDGeometry.complementCharts G
    letI := ASDGeometry.complementManifold G
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (a : P) (U : Set P), IsOpen U →
      U ⊆ (trivializationAt (Model 4 →L[ℝ] Ad) HV a).baseSet →
    ∀ (χ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → tsupport χ ⊆ U →
    ∀ (f : P → Model 4 →L[ℝ] Ad),
      ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4 →L[ℝ] Ad) ∞ f U →
    CovariantSobolev.SmoothTensor Ad
      (tensorOfActualHom G E (fun q => χ q • actualHomChartReturn G E J a f q)) := by
  letI := ASDGeometry.complementCharts G
  letI := ASDGeometry.complementManifold G
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro a U hU hUb χ hχ hχU f hf
  let t := trivializationAt (Model 4 →L[ℝ] Ad) HV a
  have hret : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Model 4 →L[ℝ] Ad)) ∞
      (fun q => (⟨q,actualHomChartReturn G E J a f q⟩ : TotalSpace (Model 4 →L[ℝ] Ad) HV)) U := by
    apply (t.contMDiffOn_section_iff hU hUb).mpr
    apply hf.congr
    intro q hq
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem
      (F := Model 4 →L[ℝ] Ad) (E := HV) ℝ t (hUb hq)
      (actualHomChartReturn G E J a f q)]
    simpa only [actualHomChartRead] using
      actual_hom_chart_read_returns_the_same_value G E J a q (hUb hq) f
  apply actual_smooth_hom_section_is_original_rank_one_smooth_tensor G E J
  exact hχ.contMDiffOn.smul_section_of_tsupport hU hχU hret

/-- The actual full twelve-coordinate fiber return, expressed as a Hom map. -/
def bodyValueToActualHom : BodyValue →L[ℝ] (Model 4 →L[ℝ] Ad) :=
  (continuousMultilinearCurryFin1 ℝ (Model 4) Ad).toContinuousLinearEquiv.toContinuousLinearMap.comp tensorBodyReturn

def actualHomToBodyValue : (Model 4 →L[ℝ] Ad) →L[ℝ] BodyValue :=
  tensorBodyRead.comp
    (continuousMultilinearCurryFin1 ℝ (Model 4) Ad).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem same_twelve_body_values_survive_actual_hom_fiber_return (v : BodyValue) :
    actualHomToBodyValue (bodyValueToActualHom v) = v := by
  change tensorBodyRead ((continuousMultilinearCurryFin1 ℝ (Model 4) Ad).symm
    ((continuousMultilinearCurryFin1 ℝ (Model 4) Ad) (tensorBodyReturn v))) = v
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact tensorBodyRead_return v

/-- The actual physical cutoff is retained in every original body coordinate. -/
theorem same_actual_cutoff_rank_one_return_has_its_twelve_literal_body_values :
    letI := ASDGeometry.complementCharts G
    letI := ASDGeometry.complementManifold G
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (a q : P), q ∈ (trivializationAt (Model 4 →L[ℝ] Ad) HV a).baseSet →
    ∀ (χ : P → ℝ) (f : P → BodyValue),
    actualHomToBodyValue (actualHomChartRead G E J a q
      (χ q • actualHomChartReturn G E J a (fun p => bodyValueToActualHom (f p)) q)) =
      χ q • f q := by
  letI := ASDGeometry.complementCharts G
  letI := ASDGeometry.complementManifold G
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro a q hq χ f
  have hsmul : actualHomChartRead G E J a q
      (χ q • actualHomChartReturn G E J a (fun p => bodyValueToActualHom (f p)) q) =
      χ q • actualHomChartRead G E J a q
        (actualHomChartReturn G E J a (fun p => bodyValueToActualHom (f p)) q) := by
    unfold actualHomChartRead
    exact (Bundle.Trivialization.continuousLinearMapAt (F := Model 4 →L[ℝ] Ad)
      (E := HV) ℝ (trivializationAt (Model 4 →L[ℝ] Ad) HV a) q).map_smul _ _
  rw [hsmul,actual_hom_chart_read_returns_the_same_value G E J a q hq]
  rw [map_smul,same_twelve_body_values_survive_actual_hom_fiber_return]

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryRankOneTensorReturn
