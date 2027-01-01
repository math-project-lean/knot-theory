import P040OriginalXTubeThom

universe uRaw36

/-! The same original-X normal fibre and its actual DG02 logarithm. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 8000
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110 SourceEndpointContracts
open SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open DG01 DG01.RationalCap DG07 P040DG03
attribute [local instance] GP031045V2.quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "XX" => ActualTwoCapAttachment x d raw.completion
local notation "I4" => 𝓘(ℝ,E4)
local instance : ChartedSpace E4 XX := (actualGP02 x d n raw).ordinaryCharts
local instance : IsManifold I4 ∞ XX := (actualGP02 x d n raw).ordinaryManifold
local instance : T2Space XX := (actualGP02 x d n raw).hausdorff
local instance : CompactSpace XX := (actualGP02 x d n raw).compact

variable (e : originalXTop x d n raw → OpenPartialHomeomorph (originalXTop x d n raw) E4)
variable (ec : ∀ p, p ∈ (e p).source)
variable (G : NormalFiberGeometry (originalXTop x d n raw) e (originalXTube x d n raw))

def originalXNormalNativePoint (p : originalXTop x d n raw) :
    C(E4,(originalXExponentialPair x d n raw).W) where
  toFun v := (nativeTubeHomeomorph (originalXExponentialPair x d n raw)).symm
    (normalFiber (originalXTop x d n raw) e G p v)
  continuous_toFun :=
    (nativeTubeHomeomorph (originalXExponentialPair x d n raw)).symm.continuous.comp
      (normalFiber (originalXTop x d n raw) e G p).continuous

theorem originalXNormalNativePoint_val (p : originalXTop x d n raw) (v : E4) :
    (originalXNormalNativePoint x d n raw e G p v).val.val =
    (normalFiber (originalXTop x d n raw) e G p v).val := by
  exact congrArg Subtype.val
    ((nativeTubeHomeomorph (originalXExponentialPair x d n raw)).apply_symm_apply _)

def originalXNormalLogValue (p : originalXTop x d n raw) (v : E4) :
    TangentSpace I4 p :=
  ((originalXExponentialPair x d n raw).pair (originalXNormalNativePoint x d n raw e G p v)).val.snd

theorem originalXNormalLog_base (p : originalXTop x d n raw) (v : E4) :
    ((originalXExponentialPair x d n raw).pair (originalXNormalNativePoint x d n raw e G p v)).val.proj = p := by
  have h := congrArg (fun a : TangentBundle I4 (originalXTop x d n raw) => a.proj)
    ((originalXExponentialPair x d n raw).native_log (originalXNormalNativePoint x d n raw e G p v))
  change _ = (originalXNormalNativePoint x d n raw e G p v).val.val.1 at h
  rw [originalXNormalNativePoint_val] at h
  exact h

theorem originalXNormalLog_total (p : originalXTop x d n raw) (v : E4) :
    (TotalSpace.mk p (originalXNormalLogValue x d n raw e G p v) : TangentBundle I4 (originalXTop x d n raw)) =
    ((originalXExponentialPair x d n raw).pair (originalXNormalNativePoint x d n raw e G p v)).val := by
  apply TotalSpace.ext
  · exact (originalXNormalLog_base x d n raw e G p v).symm
  · exact heq_of_eq rfl

def originalXNormalLog (p : originalXTop x d n raw) : C(E4,TangentSpace I4 p) where
  toFun := originalXNormalLogValue x d n raw e G p
  continuous_toFun := by
    apply (FiberBundle.totalSpaceMk_isInducing E4 (TangentSpace I4) p).continuous_iff.mpr
    have h := continuous_subtype_val.comp
      ((originalXExponentialPair x d n raw).pair.continuous.comp
        (originalXNormalNativePoint x d n raw e G p).continuous)
    exact h.congr (fun v => (originalXNormalLog_total x d n raw e G p v).symm)

include ec in
theorem originalXNormalLog_zero (p : originalXTop x d n raw) :
    originalXNormalLog x d n raw e G p 0 = 0 := by
  change ((originalXExponentialPair x d n raw).pair
    (originalXNormalNativePoint x d n raw e G p 0)).val.snd = 0
  apply (DG03.global_zero_iff (originalXExponentialPair x d n raw)
    (originalXMetric x d n raw).metric_smooth
    (originalXMetric x d n raw).metric_symm
    (originalXMetric x d n raw).metric_pos _).mpr
  rw [originalXNormalNativePoint_val,normalFiber_zero _ e ec]

theorem originalXNormalLog_avoids (p : originalXTop x d n raw) :
    MapsTo (originalXNormalLog x d n raw e G p) ({(0:E4)}ᶜ)
      ({(0:TangentSpace I4 p)}ᶜ) := by
  intro v hv hzero
  have h := (DG03.global_zero_iff (originalXExponentialPair x d n raw)
    (originalXMetric x d n raw).metric_smooth
    (originalXMetric x d n raw).metric_symm
    (originalXMetric x d n raw).metric_pos
    (originalXNormalNativePoint x d n raw e G p v)).mp hzero
  rw [originalXNormalNativePoint_val] at h
  exact normalFiber_off_zero _ _ G p hv h.symm

def originalXNormalLogPair (p : originalXTop x d n raw) :
    SourceCapSmallConePair.ambientFourPuncturedPair ⟶
      TopPair.ofSubset (X:=TopCat.of (TangentSpace I4 p)) ({0}ᶜ) :=
  TopPair.ofSubsetMap (TopCat.ofHom (originalXNormalLog x d n raw e G p))
    (originalXNormalLog_avoids x d n raw e G p)

theorem originalXNormalFiber_log_pair (p : originalXTop x d n raw) :
    normalFiberPair (originalXTop x d n raw) e G p ≫ originalXTubeToTangentPair x d n raw =
      originalXNormalLogPair x d n raw e G p ≫
        TauCeti.fiberThomPairMap E4 (TangentSpace I4) p := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro v
  exact (originalXNormalLog_total x d n raw e G p v).symm

theorem originalXNormalFiber_class_log (p : originalXTop x d n raw) :
    (TopPair.singularCohomologyMap (normalFiberPair (originalXTop x d n raw) e G p) 4).hom
      (originalXTubeThomClass x d n raw) =
    (TopPair.singularCohomologyMap (originalXNormalLogPair x d n raw e G p) 4).hom
      ((TopPair.singularCohomologyMap
        (TauCeti.fiberThomPairMap E4 (TangentSpace I4) p) 4).hom
          (originalXTangentClass x d n raw)) := by
  have h := congrArg
    (fun f => TopPair.singularCohomologyMap (R:=AD08.R) (k:=ℚ) (M:=AD08.R) f 4)
    (originalXNormalFiber_log_pair x d n raw e G p)
  rw [TopPair.singularCohomologyMap_comp,TopPair.singularCohomologyMap_comp] at h
  exact ConcreteCategory.congr_hom h (originalXTangentClass x d n raw)

#print axioms originalXNormalFiber_log_pair
#print axioms originalXNormalFiber_class_log
#print axioms originalXNormalLog
#print axioms originalXNormalLog_zero
#print axioms originalXNormalLog_avoids
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
