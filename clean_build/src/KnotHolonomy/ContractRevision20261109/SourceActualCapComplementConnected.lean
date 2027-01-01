import KnotHolonomy.ContractRevision20261109.SourceActualCapRadialApproach
import KnotHolonomy.ContractRevision20261109.SourceActualCapSmallNormalConnectivity

/-!
Path connectedness of the SAME original cap complement, with actual paths.
The actual slit contraction and actual common punctured normal tube are
joined by below-cap radial access. Every remaining curtain point enters
that tube along an above-cap radial segment. No connectedness input is added.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Function Filter Topology Metric
open scoped Topology unitInterval

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapComplementConnected
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapRadialCurtain
open SourceActualCapSlitContraction SourceActualCapRadialAccess SourceActualCapRadialApproach
open SourceActualCapSmallNormalConnectivity

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capComplementOrigin : SourceCapComplement x d :=
  sourceCapSlitInclusion x d (sourceCapSlitOrigin x d)

def capSlitPathToOrigin (q : SourceCapSlit x d) :
    Path (sourceCapSlitInclusion x d q) (capComplementOrigin x d) where
  toFun t := sourceCapSlitInclusion x d (sourceCapSlitContraction x d (t,q))
  continuous_toFun := (sourceCapSlitInclusion x d).continuous.comp
    ((sourceCapSlitContraction x d).continuous.comp (continuous_id.prodMk continuous_const))
  source' := congrArg (sourceCapSlitInclusion x d) ((sourceCapSlitContraction x d).map_zero_left q)
  target' := congrArg (sourceCapSlitInclusion x d) ((sourceCapSlitContraction x d).map_one_left q)

theorem capSmallNormalPuncturedImage_meets_slit :
    ∃ q : SourceCapSlit x d, sourceCapSlitInclusion x d q∈capSmallNormalPuncturedImage x d := by
  obtain ⟨q,hq⟩ := capBelowRadial_enters_open x d ((sourceCapSurface x).boundary.map 1)
    (capSmallNormalImage x d) (capSmallNormalImage_isOpen x d)
    (capSmallNormalImage_contains_cap x d)
  exact ⟨q,(capSmallNormalImage_punctured_iff x d _).mp hq⟩

theorem sourceCapComplement_joined_origin (q : SourceCapComplement x d) :
    Joined q (capComplementOrigin x d) := by
  by_cases hq : (q.val:E4)∈sourceRadialCurtain x d
  · obtain ⟨p,r,hr,hr1,heq⟩ := capCurtainOutside_has_above_coordinates x d q hq
    obtain ⟨s,hs,hs1,-,hsU⟩ := capAboveRadial_enters_open x d p r hr hr1
      (capSmallNormalImage x d) (capSmallNormalImage_isOpen x d)
      (capSmallNormalImage_contains_cap x d)
    have hsB := (capSmallNormalImage_punctured_iff x d _).mp hsU
    obtain ⟨a,ha⟩ := capSmallNormalPuncturedImage_meets_slit x d
    have hB : Joined (capRadialAbovePoint x d p s hs hs1) (sourceCapSlitInclusion x d a) :=
      ((capSmallNormalPuncturedImage_isPathConnected x d).joinedIn _ hsB _ ha).joined
    rw [←heq]
    exact (show Joined _ _ from ⟨capRadialAboveSegment x d p r s hr hs hr1 hs1⟩).trans
      (hB.trans ⟨capSlitPathToOrigin x d a⟩)
  · let a : SourceCapSlit x d := ⟨(q.val:E4),q.val.property,hq⟩
    exact ⟨capSlitPathToOrigin x d a⟩

theorem sourceCapComplement_pathConnected : PathConnectedSpace (SourceCapComplement x d) where
  nonempty := ⟨capComplementOrigin x d⟩
  joined q r := (sourceCapComplement_joined_origin x d q).trans
    (sourceCapComplement_joined_origin x d r).symm

#print axioms capSmallNormalPuncturedImage_meets_slit
#print axioms sourceCapComplement_joined_origin
#print axioms sourceCapComplement_pathConnected
end KnotHolonomy.ContractRevision20261109.SourceActualCapComplementConnected
