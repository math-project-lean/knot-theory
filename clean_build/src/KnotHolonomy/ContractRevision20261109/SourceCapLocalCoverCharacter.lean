import KnotHolonomy.ContractRevision20261109.SourceCapLocalMeridianWinding

/-!
The actual original linking character of every loop after U × q_n is
n times its actual bounded normal-disk winding. The common chart, radius,
basepoint and cap are internally supplied and are fixed before n and loops.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261109.SourceCapLocalCoverCharacter
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube SourceActualCapLocalBaseRetraction
open SourceNativeProductAngleCover SourceNativeDiskRadial SourceCapLocalMeridianWinding
open SourceCapPointMeridianCharacter

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capLocalNativeBasepoint (p : CapSurface x) : CapLocalPuncturedParameters x d p :=
  (capContractibleChartPoint x d p,capLocalMeridianNormal x d)

def capLocalProductCover (n : ℕ) (p : CapSurface x) :
    C(CapLocalPuncturedParameters x d p,CapLocalPuncturedParameters x d p) :=
  ⟨nativeProductDiskCover (capContractibleChart x d p) n (capLocalNativeRadius x d),
    continuous_id.prodMap (nativeDiskCover_continuous n (capLocalNativeRadius x d))⟩

theorem capLocalProductCover_basepoint (n : ℕ) (p : CapSurface x) :
    capLocalProductCover x d n p (capLocalNativeBasepoint x d p)=capLocalNativeBasepoint x d p :=
  Prod.ext rfl (capLocalMeridianNormal_cover x d n)

def capLocalProductCoverPi1 (n : ℕ) (p : CapSurface x) :
    FundamentalGroup (CapLocalPuncturedParameters x d p) (capLocalNativeBasepoint x d p) →*
      FundamentalGroup (CapLocalPuncturedParameters x d p) (capLocalNativeBasepoint x d p) :=
  FundamentalGroup.mapOfEq (capLocalProductCover x d n p) (capLocalProductCover_basepoint x d n p)

def capLocalCoveredTube (n : ℕ) (p : CapSurface x) :
    C(CapLocalPuncturedParameters x d p,SourceCapComplement x d) :=
  (capLocalNativePuncturedTube x d p).comp (capLocalProductCover x d n p)

theorem capLocalTube_linking_winding (p : CapSurface x)
    (g : FundamentalGroup (CapLocalPuncturedParameters x d p) (capLocalNativeBasepoint x d p)) :
    capLinkingCharacterAt x d (capLocalNativePuncturedTube x d p (capLocalNativeBasepoint x d p))
      (FundamentalGroup.map (capLocalNativePuncturedTube x d p) (capLocalNativeBasepoint x d p) g)=
    nativeDiskWinding (capLocalMeridianNormal x d)
      (FundamentalGroup.map ContinuousMap.snd (capLocalNativeBasepoint x d p) g) :=
  (capLocalTube_linking_eq_normal_loop x d p (capLocalNativeBasepoint x d p) g).trans
    (capLocalFixedPointTube_linking x d p _)

theorem capLocalProductCover_normal_pi1 (n : ℕ) (p : CapSurface x)
    (g : FundamentalGroup (CapLocalPuncturedParameters x d p) (capLocalNativeBasepoint x d p)) :
    FundamentalGroup.map ContinuousMap.snd (capLocalNativeBasepoint x d p)
      (capLocalProductCoverPi1 x d n p g)=
    FundamentalGroup.mapOfEq (nativeDiskCoverMap n (capLocalNativeRadius x d))
      (capLocalMeridianNormal_cover x d n)
      (FundamentalGroup.map ContinuousMap.snd (capLocalNativeBasepoint x d p) g) := by
  have hl := FundamentalGroup.mapOfEq_comp
    (ContinuousMap.snd : C(CapLocalPuncturedParameters x d p,
      puncturedNativeDisk (capLocalNativeRadius x d)))
    (capLocalProductCover x d n p) (capLocalProductCover_basepoint x d n p) rfl g
  have hr := FundamentalGroup.mapOfEq_comp
    (x := capLocalNativeBasepoint x d p) (y := capLocalMeridianNormal x d)
    (z := capLocalMeridianNormal x d)
    (nativeDiskCoverMap n (capLocalNativeRadius x d))
    (ContinuousMap.snd : C(CapLocalPuncturedParameters x d p,
      puncturedNativeDisk (capLocalNativeRadius x d))) rfl (capLocalMeridianNormal_cover x d n) g
  rw [FundamentalGroup.mapOfEq_rfl] at hl hr
  exact hl.trans hr.symm

theorem nativeDiskWinding_mapOfEq {r : ℝ} (f : C(puncturedNativeDisk r,puncturedNativeDisk r))
    (a : puncturedNativeDisk r) {b : puncturedNativeDisk r} (h : f a=b)
    (g : FundamentalGroup (puncturedNativeDisk r) a) :
    nativeDiskWinding b (FundamentalGroup.mapOfEq f h g)=
      nativeDiskWinding (f a) (FundamentalGroup.map f a g) := by
  subst b
  rw [FundamentalGroup.mapOfEq_rfl]

theorem capLocalCoveredTube_linking_integer (n : ℕ) (p : CapSurface x)
    (g : FundamentalGroup (CapLocalPuncturedParameters x d p) (capLocalNativeBasepoint x d p)) :
    Multiplicative.toAdd (capLinkingCharacterAt x d
      (capLocalCoveredTube x d n p (capLocalNativeBasepoint x d p))
      (FundamentalGroup.map (capLocalCoveredTube x d n p) (capLocalNativeBasepoint x d p) g))=
    (n : ℤ)*Multiplicative.toAdd (nativeDiskWinding (capLocalMeridianNormal x d)
      (FundamentalGroup.map ContinuousMap.snd (capLocalNativeBasepoint x d p) g)) := by
  have hc := FundamentalGroup.mapOfEq_comp (capLocalNativePuncturedTube x d p)
    (capLocalProductCover x d n p) (capLocalProductCover_basepoint x d n p) rfl g
  rw [FundamentalGroup.mapOfEq_rfl] at hc
  have hh := congrArg (capLinkingCharacterAt x d
    (capLocalNativePuncturedTube x d p (capLocalNativeBasepoint x d p))) hc
  rw [capLinkingCharacterAt_mapOfEq] at hh
  change capLinkingCharacterAt x d
      (capLocalNativePuncturedTube x d p (capLocalNativeBasepoint x d p))
      (FundamentalGroup.map (capLocalNativePuncturedTube x d p) (capLocalNativeBasepoint x d p)
        (capLocalProductCoverPi1 x d n p g))=
    capLinkingCharacterAt x d (capLocalCoveredTube x d n p (capLocalNativeBasepoint x d p))
      (FundamentalGroup.map (capLocalCoveredTube x d n p) (capLocalNativeBasepoint x d p) g) at hh
  rw [←hh,capLocalTube_linking_winding,capLocalProductCover_normal_pi1,nativeDiskWinding_mapOfEq]
  exact nativeDiskWinding_cover_integer n (capLocalNativeRadius x d) (capLocalMeridianNormal x d)
    (FundamentalGroup.map ContinuousMap.snd (capLocalNativeBasepoint x d p) g)

theorem capLocalCoveredTube_linking_modulo (n : ℕ) (p : CapSurface x)
    (g : FundamentalGroup (CapLocalPuncturedParameters x d p) (capLocalNativeBasepoint x d p)) :
    ((Multiplicative.toAdd (capLinkingCharacterAt x d
      (capLocalCoveredTube x d n p (capLocalNativeBasepoint x d p))
      (FundamentalGroup.map (capLocalCoveredTube x d n p) (capLocalNativeBasepoint x d p) g)) : ℤ)
        : ZMod n)=0 := by
  rw [capLocalCoveredTube_linking_integer]
  simp

#print axioms capLocalTube_linking_winding
#print axioms capLocalCoveredTube_linking_integer
#print axioms capLocalCoveredTube_linking_modulo
end KnotHolonomy.ContractRevision20261109.SourceCapLocalCoverCharacter
