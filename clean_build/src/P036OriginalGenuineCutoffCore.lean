import P053N12RawDensityCompactCore
import P053N12RawTargetOriginalNativeHodgeLawsData
import I13OriginalOperatorNormalization

/-! The old genuine physical self-dual two-form is cut off and lifted to
the original full-native genuine SD core. The existing I13 producer supplies
all support, smoothness and actual transport obligations. Its unaveraged
alternation is divided by two exactly once. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators Matrix
namespace KnotHolonomy.P036OriginalGenuineCutoffCore
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeInvariantSmoothing
open P036OriginalTargetDensity
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeOperator
open KnotHolonomy.P036OriginalNativeHodgeInvolution
open KnotHolonomy.P036OriginalNativeHodgeData
open KnotHolonomy.P007I13.OperatorNormalization
universe u v

theorem half_realAlternation_of_twoForm {W : Type v}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : NativeAlternating 4 2 W) :
    (1 / 2 : ℝ) • realAlternationLinear 4 2 W T.toContinuousMultilinearMap = T := by
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0, v 1] := by
    funext j
    fin_cases j <;> rfl
  have hswap : T ![v 1, v 0] = -T ![v 0, v 1] := by
    have h := T.toAlternatingMap.map_swap (![v 0, v 1]) (i := 0) (j := 1) (by decide)
    have hh : (![v 0, v 1] : Fin 2 → Model 4) ∘ (Equiv.swap 0 1) = ![v 1, v 0] := by
      funext j
      fin_cases j <;> simp
    rw [hh] at h
    exact h
  rw [hv, ContinuousAlternatingMap.smul_apply, realAlternationLinear_two]
  change (1 / 2 : ℝ) • (T ![v 0, v 1] - T ![v 1, v 0]) = T ![v 0, v 1]
  rw [hswap, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  norm_num

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ ASDAdjoint.AdjointModel
    (ASDAdjoint.Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
variable (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (Ro : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (radius : ℝ) (hR : 2 ≤ radius) (F : ASDClosedGraph.TwoForm S.bundle)
  (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
    (fun q => (F q).toContinuousMultilinearMap))
  (hOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2
    (fun q => (F q).toContinuousMultilinearMap))

local notation "A" => originalNativeAtlas S
local notation "V" => OriginalNativeColour S
local notation "H" => KnotHolonomy.P036OriginalNativeHodgeData.hodge S hS
local notation "cut" => originalTensorCutoffCore S hS radius hR
  (fun q => (F q).toContinuousMultilinearMap) hT hOrb Ro

/-- Material old I13 construction on the ordered full-native cutoff core. -/
def genuineCutoff : SelfDualCore S hS Ra :=
  (1 / 2 : ℝ) • KnotHolonomy.P007I13.TargetProjection.selfDualCore Ro Ra H
    (KnotHolonomy.P036OriginalNativeHodgeLawsData.laws S hS Ra) cut

@[simp] theorem genuineCutoff_value (i : OriginalNativeChart S) (x : Model 4) :
    (genuineCutoff S hS Ra Ro radius hR F hT hOrb).val.val i x =
      (1 / 2 : ℝ) • nativeSelfDualProjection A V H i x
        (realAlternationLinear 4 2 ASDAdjoint.AdjointModel ((cut).val i x)) := rfl

/-- Exact original off-axis field readback. Self-duality here is the old
physical hodgeAt condition from the unchanged old TargetCoreSet. -/
theorem genuineCutoff_read
    (hSD : ∀ q, ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q) = F q)
    (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) :
    (genuineCutoff S hS Ra Ro radius hR F hT hOrb).val.val i z.val =
      originalTimeCutoffScalar S radius (originalNativePoint S i z) •
        nativeFormAt S i z (F (originalNativePoint S i z)) := by
  let U : NativeAlternating (A).dimension 2 (V i) := originalTimeCutoffScalar S radius (originalNativePoint S i z) •
    nativeFormAt S i z (F (originalNativePoint S i z))
  have hcut : (cut).val i z.val = U.toContinuousMultilinearMap := by
    apply ContinuousMultilinearMap.ext
    intro v
    exact originalTensorCutoffCore_read S hS radius hR
      (fun q => (F q).toContinuousMultilinearMap) hT hOrb Ro i z v
  have hU : (H).star i z.val U = U := by
    dsimp only [U]
    rw [map_smul]
    change originalTimeCutoffScalar S radius (originalNativePoint S i z) •
      star S i z.val (nativeFormAt S i z (F (originalNativePoint S i z))) = _
    rw [star_actualHodge S hS, hSD]
  rw [genuineCutoff_value, hcut]
  change (1 / 2 : ℝ) • nativeSelfDualProjectionCLM A V H i z.val
    (realAlternationLinear 4 2 ASDAdjoint.AdjointModel U.toContinuousMultilinearMap) = U
  rw [← map_smul, half_realAlternation_of_twoForm]
  change (1 / 2 : ℝ) • (U + (H).star i z.val U) = U
  rw [hU, ← two_smul ℝ, smul_smul]
  norm_num

/-- The reconstructed physical form is literally the old scalar cutoff
of the same original F, at every physical point. -/
theorem genuineCutoff_physical
    (hSD : ∀ q, ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q) = F q)
    (q : ASDGeometry.Complement S.completion) :
    physicalAlternating S Ra (genuineCutoff S hS Ra Ro radius hR F hT hOrb).val q =
      originalTimeCutoffScalar S radius q • F q := by
  let i : OriginalNativeChart S := Sum.inr q
  let z := regularCenterLift S q
  have hpoint : physicalAlternating S Ra
      (genuineCutoff S hS Ra Ro radius hR F hT hOrb).val (originalNativePoint S i z) =
        originalTimeCutoffScalar S radius (originalNativePoint S i z) •
          F (originalNativePoint S i z) := by
    apply nativeFormAt_injective S i z
    rw [nativeFormAt_physicalAlternating S Ra Ro, genuineCutoff_read S hS Ra Ro radius hR F hT hOrb hSD]
    apply ContinuousAlternatingMap.ext
    intro v
    change originalTimeCutoffScalar S radius (originalNativePoint S i z) •
        originalNativeFrame S i z
          (F (originalNativePoint S i z) (fun j => originalNativeTangent S i z (v j))) =
      originalNativeFrame S i z
        (originalTimeCutoffScalar S radius (originalNativePoint S i z) •
          F (originalNativePoint S i z) (fun j => originalNativeTangent S i z (v j)))
    exact (map_smul (originalNativeFrame S i z) _ _).symm
  exact Eq.mp (congrArg (fun p : ASDGeometry.Complement S.completion =>
    physicalAlternating S Ra (genuineCutoff S hS Ra Ro radius hR F hT hOrb).val p =
      originalTimeCutoffScalar S radius p • F p) (regularCenter_point S q)) hpoint

#print axioms half_realAlternation_of_twoForm
#print axioms genuineCutoff
#print axioms genuineCutoff_read
#print axioms genuineCutoff_physical
end KnotHolonomy.P036OriginalGenuineCutoffCore
