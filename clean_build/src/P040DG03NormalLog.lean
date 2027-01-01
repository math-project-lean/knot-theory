import P040DG03TubeTransport

universe uRaw36

/-! The literal normal fibre followed by the same DG02 logarithm is a
continuous map into the fixed tangent fibre and preserves its puncture. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG03
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open GC01 GC02 DG01 DG01.RationalCap PD07Reentry1056 DG07
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local instance normalLogAtlas : ChartedSpace DoubleCoordinates (ActualAuxiliaryDouble x d n hn) :=
  (actualGC01Data x d n hn).atlas
local instance normalLogManifold : IsManifold DoubleModel ∞ (ActualAuxiliaryDouble x d n hn) :=
  originalDoubleManifold x d n hn
local instance normalLogCompact : CompactSpace (ActualAuxiliaryDouble x d n hn) :=
  actualAuxiliaryDouble_compact x d n hn
local instance normalLogT2 : T2Space (ActualAuxiliaryDouble x d n hn) :=
  actualAuxiliaryDouble_hausdorff x d n hn
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
variable (G : OriginalNormalFiberGeometry x d n hn (originalTube x d n hn raw))

def originalNormalNativePoint (p : doubleTop x d n hn) :
    C(E4,(originalExponentialPair x d n hn raw).W) where
  toFun v := (nativeTubeHomeomorph (originalExponentialPair x d n hn raw)).symm
    (originalNormalFiber x d n hn G p v)
  continuous_toFun :=
    (nativeTubeHomeomorph (originalExponentialPair x d n hn raw)).symm.continuous.comp
      (originalNormalFiber x d n hn G p).continuous

theorem originalNormalNativePoint_val (p : doubleTop x d n hn) (v : E4) :
    (originalNormalNativePoint x d n hn raw G p v).val.val =
    (originalNormalFiber x d n hn G p v).val := by
  exact congrArg Subtype.val
    ((nativeTubeHomeomorph (originalExponentialPair x d n hn raw)).apply_symm_apply _)

def originalNormalLogValue (p : doubleTop x d n hn) (v : E4) :
    TangentSpace DoubleModel p :=
  ((originalExponentialPair x d n hn raw).pair (originalNormalNativePoint x d n hn raw G p v)).val.snd

theorem originalNormalLog_base (p : doubleTop x d n hn) (v : E4) :
    ((originalExponentialPair x d n hn raw).pair (originalNormalNativePoint x d n hn raw G p v)).val.proj = p := by
  have h := congrArg (fun a : TangentBundle DoubleModel (doubleTop x d n hn) => a.proj)
    ((originalExponentialPair x d n hn raw).native_log (originalNormalNativePoint x d n hn raw G p v))
  change _ = (originalNormalNativePoint x d n hn raw G p v).val.val.1 at h
  rw [originalNormalNativePoint_val] at h
  exact h

theorem originalNormalLog_total (p : doubleTop x d n hn) (v : E4) :
    (TotalSpace.mk p (originalNormalLogValue x d n hn raw G p v) : TangentBundle DoubleModel (doubleTop x d n hn)) =
    ((originalExponentialPair x d n hn raw).pair (originalNormalNativePoint x d n hn raw G p v)).val := by
  apply TotalSpace.ext
  · exact (originalNormalLog_base x d n hn raw G p v).symm
  · exact heq_of_eq rfl

def originalNormalLog (p : doubleTop x d n hn) : C(E4,TangentSpace DoubleModel p) where
  toFun := originalNormalLogValue x d n hn raw G p
  continuous_toFun := by
    apply (FiberBundle.totalSpaceMk_isInducing DoubleCoordinates (TangentSpace DoubleModel) p).continuous_iff.mpr
    have h := continuous_subtype_val.comp
      ((originalExponentialPair x d n hn raw).pair.continuous.comp
        (originalNormalNativePoint x d n hn raw G p).continuous)
    exact h.congr (fun v => (originalNormalLog_total x d n hn raw G p v).symm)

theorem originalNormalLog_zero (p : doubleTop x d n hn) :
    originalNormalLog x d n hn raw G p 0 = 0 := by
  change ((originalExponentialPair x d n hn raw).pair
    (originalNormalNativePoint x d n hn raw G p 0)).val.snd = 0
  apply (DG03.global_zero_iff (originalExponentialPair x d n hn raw)
    (originalTubeMetric x d n hn raw).metric_smooth
    (originalTubeMetric x d n hn raw).metric_symm
    (originalTubeMetric x d n hn raw).metric_pos _).mpr
  rw [originalNormalNativePoint_val,originalNormalFiber_zero]

theorem originalNormalLog_avoids (p : doubleTop x d n hn) :
    MapsTo (originalNormalLog x d n hn raw G p) ({(0:E4)}ᶜ)
      ({(0:TangentSpace DoubleModel p)}ᶜ) := by
  intro v hv hzero
  have h := (DG03.global_zero_iff (originalExponentialPair x d n hn raw)
    (originalTubeMetric x d n hn raw).metric_smooth
    (originalTubeMetric x d n hn raw).metric_symm
    (originalTubeMetric x d n hn raw).metric_pos
    (originalNormalNativePoint x d n hn raw G p v)).mp hzero
  rw [originalNormalNativePoint_val] at h
  exact normalFiber_off_zero _ _ G p hv h.symm

def originalNormalLogPair (p : doubleTop x d n hn) :
    SourceCapSmallConePair.ambientFourPuncturedPair ⟶
      TopPair.ofSubset (X:=TopCat.of (TangentSpace DoubleModel p)) ({0}ᶜ) :=
  TopPair.ofSubsetMap (TopCat.ofHom (originalNormalLog x d n hn raw G p))
    (originalNormalLog_avoids x d n hn raw G p)

theorem originalNormalFiber_log_pair (p : doubleTop x d n hn) :
    originalNormalFiberPair x d n hn G p ≫ originalTubeToTangentPair x d n hn raw =
      originalNormalLogPair x d n hn raw G p ≫
        TauCeti.fiberThomPairMap DoubleCoordinates (TangentSpace DoubleModel) p := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro v
  exact (originalNormalLog_total x d n hn raw G p v).symm

theorem originalNormalFiber_class_log (p : doubleTop x d n hn) :
    (TopPair.singularCohomologyMap (originalNormalFiberPair x d n hn G p) 4).hom
      (originalTubeThomClass x d n hn raw) =
    (TopPair.singularCohomologyMap (originalNormalLogPair x d n hn raw G p) 4).hom
      ((TopPair.singularCohomologyMap
        (TauCeti.fiberThomPairMap DoubleCoordinates (TangentSpace DoubleModel) p) 4).hom
          (originalDoubleTangentClass x d n hn)) := by
  have h := congrArg
    (fun f => TopPair.singularCohomologyMap (R:=AD08.R) (k:=ℚ) (M:=AD08.R) f 4)
    (originalNormalFiber_log_pair x d n hn raw G p)
  rw [TopPair.singularCohomologyMap_comp,TopPair.singularCohomologyMap_comp] at h
  exact ConcreteCategory.congr_hom h (originalDoubleTangentClass x d n hn)

#print axioms originalNormalFiber_log_pair
#print axioms originalNormalFiber_class_log
#print axioms originalNormalLog
#print axioms originalNormalLog_zero
#print axioms originalNormalLog_avoids
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG03
