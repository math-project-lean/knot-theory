import KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
import KnotHolonomy.ContractRevision20261109.SourceNativeNormalRadial

/-!
Restrict the ACTUAL native radial deformation to the same punctured disk.
Its radius bound is supplied by the original convex radial expression; no
punctured-plane identification is substituted for the bounded normal tube.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceNativeDiskRadial
open KnotHolonomy.Dots.SharedGeometry
open SourceNativeAngleCovering SourceNativeNormalWinding SourceNativeNormalRadial
open SourceNativeProductAngleCover

def nativeDiskInclude (r : ℝ) : C(puncturedNativeDisk r,PuncturedNativeNormal) where
  toFun v := ⟨v.val,v.property.1⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

def nativeDiskRelativePhase {r : ℝ} (v : puncturedNativeDisk r) :
    C(puncturedNativeDisk r,Circle) :=
  (nativeRelativePhase (nativeDiskInclude r v)).comp (nativeDiskInclude r)

theorem nativeDiskRelativePhase_self {r : ℝ} (v : puncturedNativeDisk r) :
    nativeDiskRelativePhase v v=1 := nativeRelativePhase_self _

def nativeDiskCircleSection {r : ℝ} (v : puncturedNativeDisk r) :
    C(Circle,puncturedNativeDisk r) where
  toFun c := ⟨(nativeCircleSection (nativeDiskInclude r v) c).val,
    (nativeCircleSection (nativeDiskInclude r v) c).property,
    by rw [nativeCircleSection_norm];exact v.property.2⟩
  continuous_toFun :=
    (continuous_subtype_val.comp (nativeCircleSection (nativeDiskInclude r v)).continuous).subtype_mk _

theorem nativeDiskCircleSection_include {r : ℝ} (v : puncturedNativeDisk r) :
    (nativeDiskInclude r).comp (nativeDiskCircleSection v)=
      nativeCircleSection (nativeDiskInclude r v) := rfl

theorem nativeDiskCircleSection_one {r : ℝ} (v : puncturedNativeDisk r) :
    nativeDiskCircleSection v 1=v :=
  Subtype.ext (congrArg (fun w : PuncturedNativeNormal => w.val) (nativeCircleSection_one (nativeDiskInclude r v)))

theorem nativeDiskRelativePhase_comp_section {r : ℝ} (v : puncturedNativeDisk r) :
    (nativeDiskRelativePhase v).comp (nativeDiskCircleSection v)=ContinuousMap.id Circle :=
  ContinuousMap.ext (nativeRelativePhase_circleSection (nativeDiskInclude r v))

def nativeDiskRadialHomotopy {r : ℝ} (v : puncturedNativeDisk r) :
    ((nativeDiskCircleSection v).comp (nativeDiskRelativePhase v)).Homotopy
      (ContinuousMap.id (puncturedNativeDisk r)) where
  toFun q := ⟨(nativeRadialHomotopy (nativeDiskInclude r v)
      (q.1,nativeDiskInclude r q.2)).val,
    (nativeRadialHomotopy (nativeDiskInclude r v) (q.1,nativeDiskInclude r q.2)).property,
    nativeRadialHomotopy_norm_lt (nativeDiskInclude r v) (nativeDiskInclude r q.2) q.1 r
      v.property.2 q.2.property.2⟩
  continuous_toFun := (continuous_subtype_val.comp
    ((nativeRadialHomotopy (nativeDiskInclude r v)).continuous.comp
      (continuous_fst.prodMk ((nativeDiskInclude r).continuous.comp continuous_snd)))).subtype_mk _
  map_zero_left u := Subtype.ext (congrArg (fun w : PuncturedNativeNormal => w.val)
    ((nativeRadialHomotopy (nativeDiskInclude r v)).map_zero_left (nativeDiskInclude r u)))
  map_one_left u := Subtype.ext (congrArg (fun w : PuncturedNativeNormal => w.val)
    ((nativeRadialHomotopy (nativeDiskInclude r v)).map_one_left (nativeDiskInclude r u)))

theorem nativeDiskRadialHomotopy_basepoint {r : ℝ} (v : puncturedNativeDisk r) (t : unitInterval) :
    nativeDiskRadialHomotopy v (t,v)=v :=
  Subtype.ext (congrArg (fun w : PuncturedNativeNormal => w.val) (nativeRadialHomotopy_basepoint (nativeDiskInclude r v) t))

def nativeDiskPhaseHomotopyEquiv {r : ℝ} (v : puncturedNativeDisk r) :
    ContinuousMap.HomotopyEquiv (puncturedNativeDisk r) Circle where
  toFun := nativeDiskRelativePhase v
  invFun := nativeDiskCircleSection v
  left_inv := ⟨nativeDiskRadialHomotopy v⟩
  right_inv := by rw [nativeDiskRelativePhase_comp_section]

def nativeDiskCoverMap (n : ℕ) (r : ℝ) :
    C(puncturedNativeDisk r,puncturedNativeDisk r) :=
  ⟨nativeDiskCover n r,nativeDiskCover_continuous n r⟩

theorem nativeDiskInclude_cover (n : ℕ) (r : ℝ) :
    (nativeDiskInclude r).comp (nativeDiskCoverMap n r)=
      (nativePuncturedCoverMap n).comp (nativeDiskInclude r) := rfl

def nativeDiskWinding {r : ℝ} (v : puncturedNativeDisk r) :
    FundamentalGroup (puncturedNativeDisk r) v →* Multiplicative ℤ :=
  (nativeWinding (nativeDiskInclude r v)).comp
    (FundamentalGroup.map (nativeDiskInclude r) v)

theorem nativeDiskWinding_cover_integer (n : ℕ) (r : ℝ) (v : puncturedNativeDisk r)
    (g : FundamentalGroup (puncturedNativeDisk r) v) :
    Multiplicative.toAdd (nativeDiskWinding (nativeDiskCover n r v)
      (FundamentalGroup.map (nativeDiskCoverMap n r) v g))=
      (n : ℤ)*Multiplicative.toAdd (nativeDiskWinding v g) := by
  have hi := congrArg (fun k => k g)
    (FundamentalGroup.map_comp (nativeDiskInclude r) (nativeDiskCoverMap n r) v)
  have hj := congrArg (fun k => k g)
    (FundamentalGroup.map_comp (nativePuncturedCoverMap n) (nativeDiskInclude r) v)
  have he : FundamentalGroup.map (nativeDiskInclude r) (nativeDiskCover n r v)
      (FundamentalGroup.map (nativeDiskCoverMap n r) v g)=
      FundamentalGroup.map (nativePuncturedCoverMap n) (nativeDiskInclude r v)
        (FundamentalGroup.map (nativeDiskInclude r) v g) := hi.symm.trans hj
  change Multiplicative.toAdd (nativeWinding (nativeDiskInclude r (nativeDiskCover n r v))
    (FundamentalGroup.map (nativeDiskInclude r) (nativeDiskCover n r v)
      (FundamentalGroup.map (nativeDiskCoverMap n r) v g)))=_
  rw [he]
  exact nativeWinding_cover_integer n (nativeDiskInclude r v)
    (FundamentalGroup.map (nativeDiskInclude r) v g)

#print axioms nativeDiskPhaseHomotopyEquiv
#print axioms nativeDiskRadialHomotopy_basepoint
#print axioms nativeDiskWinding_cover_integer
end KnotHolonomy.ContractRevision20261109.SourceNativeDiskRadial
