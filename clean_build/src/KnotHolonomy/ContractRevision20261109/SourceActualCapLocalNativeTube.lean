import KnotHolonomy.ContractRevision20261109.SourceActualCapContractibleCharts
import KnotHolonomy.ContractRevision20261109.SourceActualCapBoundedNormalFilling
import KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover

/-!
The same actual cap has a common positive native-radius disk over every
internally supplied contractible half-chart. The entire zero section,
including boundary points, uses the same relative positive tube T=F o P.
The punctured chart is an actual open embedding into the ORIGINAL cap
complement. The native q_n has not yet been identified with the global
cover on this entire neighborhood.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set Function Filter Topology Metric Manifold
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapLocalNativeTube
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapOpenNormalTube SourceActualCapNormalTubePair SourceActualCapPositiveMeridian
open SourceActualCapBoundedNormalFilling SourceActualCapContractibleCharts SourceNativeProductAngleCover
open SeifertRadialPushIn (ClosedBall4)

/-- The original native Euclidean coordinates, read in the cap's real pair coordinates. -/
def nativeNormalPair : E2 ≃L[ℝ] (ℝ × ℝ) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.symm.trans Complex.equivRealProdCLM

theorem nativeNormalPair_complex (v : E2) :
    ((nativeNormalPair v).1 : ℂ)+((nativeNormalPair v).2 : ℂ)*Complex.I=normalComplexCLM v :=
  Complex.re_add_im _

theorem nativeNormalPair_norm_le (v : E2) : ‖nativeNormalPair v‖≤‖v‖ := by
  change max ‖(normalComplexCLM v).re‖ ‖(normalComplexCLM v).im‖≤‖v‖
  have hn : ‖normalComplexCLM v‖=‖v‖ := Complex.orthonormalBasisOneI.repr.symm.norm_map v
  apply max_le
  · exact (Complex.abs_re_le_norm _).trans_eq hn
  · exact (Complex.abs_im_le_norm _).trans_eq hn

theorem nativeNormalPair_eq_zero (v : E2) : nativeNormalPair v=0 ↔ v=0 :=
  nativeNormalPair.injective.eq_iff' (map_zero _)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capLocalNativeRadius : ℝ := 2*capMeridianRadius x d

theorem capLocalNativeRadius_pos : 0<capLocalNativeRadius x d :=
  mul_pos zero_lt_two (capMeridianRadius_pos x d)

def capNativeNormalDomain : Set (CapSurface x × E2) :=
  {q | (q.1,nativeNormalPair q.2)∈capPositiveOpenNormalDomain x d}

theorem capNativeNormalDomain_isOpen : IsOpen (capNativeNormalDomain x d) :=
  (capPositiveOpenNormalDomain_isOpen x d).preimage
    (continuous_fst.prodMk (nativeNormalPair.continuous.comp continuous_snd))

def capNativeNormalDomainHomeomorph :
    capNativeNormalDomain x d ≃ₜ capPositiveOpenNormalDomain x d :=
  ((Homeomorph.refl (CapSurface x)).prodCongr nativeNormalPair.toHomeomorph).subtype
    (fun _ => Iff.rfl)

theorem capNativeNormalDomain_small (p : CapSurface x) (v : E2)
    (hv : ‖v‖<capLocalNativeRadius x d) : (p,v)∈capNativeNormalDomain x d := by
  apply capPositiveTubeRadius_mem x d
  exact (nativeNormalPair_norm_le v).trans (hv.le.trans (capMeridianRadius_twice_le x d))

def capNativeNormalForward (q : capNativeNormalDomain x d) : ClosedBall4 :=
  capPositiveOpenNormalTube x d (capNativeNormalDomainHomeomorph x d q)

theorem capNativeNormalForward_continuous : Continuous (capNativeNormalForward x d) :=
  continuous_subtype_val.comp ((capPositiveOpenNormalHomeomorph x d).continuous.comp
    (capNativeNormalDomainHomeomorph x d).continuous)

theorem capNativeNormalForward_isOpenEmbedding : IsOpenEmbedding (capNativeNormalForward x d) :=
  (capOpenNormalImage_isOpen x d).isOpenEmbedding_subtypeVal.comp
    ((capPositiveOpenNormalHomeomorph x d).isOpenEmbedding.comp
      (capNativeNormalDomainHomeomorph x d).isOpenEmbedding)

def capLocalNativeParameter (p : CapSurface x) :
    C(capContractibleChart x d p × ball (0 : E2) (capLocalNativeRadius x d),capNativeNormalDomain x d) where
  toFun q := ⟨(q.1.val,q.2.val),capNativeNormalDomain_small x d q.1.val q.2.val
    (by simpa only [mem_ball,dist_zero_right] using q.2.property)⟩
  continuous_toFun := ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

theorem capLocalNativeParameter_isOpenEmbedding (p : CapSurface x) :
    IsOpenEmbedding (capLocalNativeParameter x d p) := by
  have h : IsOpenEmbedding (fun q : capContractibleChart x d p ×
      ball (0 : E2) (capLocalNativeRadius x d) => (q.1.val,q.2.val)) :=
    (capContractibleChart_isOpen x d p).isOpenEmbedding_subtypeVal.prodMap
      isOpen_ball.isOpenEmbedding_subtypeVal
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    (capLocalNativeParameter x d p).continuous
  · intro q r he
    apply h.injective
    exact congrArg Subtype.val he
  · exact h.isOpenMap.codRestrict _

def capLocalNativeTube (p : CapSurface x) :
    C(capContractibleChart x d p × ball (0 : E2) (capLocalNativeRadius x d),ClosedBall4) :=
  ⟨fun q => capNativeNormalForward x d (capLocalNativeParameter x d p q),
    (capNativeNormalForward_continuous x d).comp (capLocalNativeParameter x d p).continuous⟩

theorem capLocalNativeTube_isOpenEmbedding (p : CapSurface x) :
    IsOpenEmbedding (capLocalNativeTube x d p) :=
  (capNativeNormalForward_isOpenEmbedding x d).comp (capLocalNativeParameter_isOpenEmbedding x d p)

theorem capLocalNativeTube_value (p : CapSurface x)
    (q : capContractibleChart x d p × ball (0 : E2) (capLocalNativeRadius x d)) :
    (capLocalNativeTube x d p q).val=
      SourceActualCapRelativeNormalMap.capRelativeNormalMap x d q.1.val
        (SourceActualCapPositiveNormalCoordinates.capPositiveNormalFrame x d q.1.val
          (nativeNormalPair q.2.val)) := rfl

theorem capLocalNativeTube_axis (p : CapSurface x) (u : capContractibleChart x d p) :
    (capLocalNativeTube x d p (u,⟨0,mem_ball_self (capLocalNativeRadius_pos x d)⟩)).val=
      (sourceCap x d).map u.val := by
  rw [capLocalNativeTube_value,map_zero,map_zero,
    SourceActualCapRelativeNormalMap.capRelativeNormalMap_axis]

theorem capLocalNativeTube_divisor_iff (p : CapSurface x)
    (q : capContractibleChart x d p × ball (0 : E2) (capLocalNativeRadius x d)) :
    (capLocalNativeTube x d p q).val∈sourceCapDivisor x d ↔ q.2.val=0 := by
  change (capPositiveOpenNormalTube x d
    (capNativeNormalDomainHomeomorph x d (capLocalNativeParameter x d p q))).val∈_ ↔ _
  rw [capPositiveOpenNormalTube_divisor_iff]
  exact nativeNormalPair_eq_zero q.2.val

def nativePuncturedDiskInclude (r : ℝ) : C(puncturedNativeDisk r,ball (0 : E2) r) where
  toFun v := ⟨v.val,by simpa only [mem_ball,dist_zero_right] using v.property.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

theorem nativePuncturedDiskInclude_isOpenEmbedding (r : ℝ) :
    IsOpenEmbedding (nativePuncturedDiskInclude r) := by
  have h := (puncturedNativeDisk_isOpen r).isOpenEmbedding_subtypeVal
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (nativePuncturedDiskInclude r).continuous ?_ ?_
  · intro u v he
    apply Subtype.ext
    exact congrArg (fun w : ball (0 : E2) r => w.val) he
  · exact h.isOpenMap.codRestrict _

def capLocalNativePunctureInclude (p : CapSurface x) :
    C(capContractibleChart x d p × puncturedNativeDisk (capLocalNativeRadius x d),
      capContractibleChart x d p × ball (0 : E2) (capLocalNativeRadius x d)) where
  toFun q := (q.1,nativePuncturedDiskInclude _ q.2)
  continuous_toFun := continuous_fst.prodMk ((nativePuncturedDiskInclude _).continuous.comp continuous_snd)

theorem capLocalNativePunctureInclude_isOpenEmbedding (p : CapSurface x) :
    IsOpenEmbedding (capLocalNativePunctureInclude x d p) :=
  (Homeomorph.refl (capContractibleChart x d p)).isOpenEmbedding.prodMap
    (nativePuncturedDiskInclude_isOpenEmbedding _)

theorem capLocalNativePuncture_avoids (p : CapSurface x)
    (q : capContractibleChart x d p × puncturedNativeDisk (capLocalNativeRadius x d)) :
    (capLocalNativeTube x d p (capLocalNativePunctureInclude x d p q)).val∉sourceCapDivisor x d := by
  intro h
  exact q.2.property.1 ((capLocalNativeTube_divisor_iff x d p _).mp h)

def capLocalNativePuncturedTube (p : CapSurface x) :
    C(capContractibleChart x d p × puncturedNativeDisk (capLocalNativeRadius x d),SourceCapComplement x d) where
  toFun q := ⟨capLocalNativeTube x d p (capLocalNativePunctureInclude x d p q),
    capLocalNativePuncture_avoids x d p q⟩
  continuous_toFun := ((capLocalNativeTube x d p).continuous.comp
    (capLocalNativePunctureInclude x d p).continuous).subtype_mk _

theorem capLocalNativePuncturedTube_isOpenEmbedding (p : CapSurface x) :
    IsOpenEmbedding (capLocalNativePuncturedTube x d p) := by
  have h := (capLocalNativeTube_isOpenEmbedding x d p).comp
    (capLocalNativePunctureInclude_isOpenEmbedding x d p)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (capLocalNativePuncturedTube x d p).continuous ?_ ?_
  · intro u v he
    apply h.injective
    exact congrArg (fun z : SourceCapComplement x d => z.val) he
  · exact h.isOpenMap.codRestrict _

def capLocalNativePuncturedImage (p : CapSurface x) : Set (SourceCapComplement x d) :=
  range (capLocalNativePuncturedTube x d p)

theorem capLocalNativePuncturedImage_isOpen (p : CapSurface x) :
    IsOpen (capLocalNativePuncturedImage x d p) :=
  (capLocalNativePuncturedTube_isOpenEmbedding x d p).isOpen_range

def capLocalNativePuncturedHomeomorph (p : CapSurface x) :
    capContractibleChart x d p × puncturedNativeDisk (capLocalNativeRadius x d) ≃ₜ
      capLocalNativePuncturedImage x d p :=
  (capLocalNativePuncturedTube_isOpenEmbedding x d p).isEmbedding.toHomeomorph

#print axioms capLocalNativeTube_isOpenEmbedding
#print axioms capLocalNativeTube_axis
#print axioms capLocalNativeTube_divisor_iff
#print axioms capLocalNativePuncturedHomeomorph
end KnotHolonomy.ContractRevision20261109.SourceActualCapLocalNativeTube
