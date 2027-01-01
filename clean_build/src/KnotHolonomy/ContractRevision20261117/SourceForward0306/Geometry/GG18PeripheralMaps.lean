import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18OverlapMaps
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family KnotBoundaryTorus
open KnotHolonomy.Topology.CircleFundamentalGroup

/-- Torus order is (longitude, positive normal meridian). Any requested
longitudinal anchor is retained rather than silently replaced by 1. -/
def torusAnchor (anchor : Circle) : TorusSource := (anchor,1)

def positiveMeridianAt (anchor : Circle) : Path (torusAnchor anchor) (torusAnchor anchor) where
  toFun t := (anchor,positiveLoop t)
  continuous_toFun := continuous_const.prodMk positiveLoop.continuous
  source' := by simp [torusAnchor]
  target' := by simp [torusAnchor]

/-- This is the longitude of the ORIGINAL chosen normal framing; no preferred
zero-linking longitude is inferred here. -/
def framedLongitudeAt (anchor : Circle) : Path (torusAnchor anchor) (torusAnchor anchor) where
  toFun t := (anchor*positiveLoop t,1)
  continuous_toFun := (continuous_const.mul positiveLoop.continuous).prodMk continuous_const
  source' := by simp [torusAnchor]
  target' := by simp [torusAnchor]

def overlapBasepoint (K : Representative) (anchor : Circle) : Overlap K :=
  torusInOverlap K (torusAnchor anchor)

def positiveMeridianInOverlap (K : Representative) (anchor : Circle) :
    Path (overlapBasepoint K anchor) (overlapBasepoint K anchor) :=
  (positiveMeridianAt anchor).map (torusInOverlap K).continuous

def framedLongitudeInOverlap (K : Representative) (anchor : Circle) :
    Path (overlapBasepoint K anchor) (overlapBasepoint K anchor) :=
  (framedLongitudeAt anchor).map (torusInOverlap K).continuous

theorem tubeProjection_overlapTorus (K : Representative) (p : TorusSource) :
    tubeProjection K (overlapToTube K (torusInOverlap K p)) = p.1 :=
  congrArg Prod.fst (overlapCoordinates_torus K p)

theorem positiveMeridian_tubeProjection (K : Representative) (anchor : Circle) (t : unitInterval) :
    tubeProjection K (overlapToTube K (positiveMeridianInOverlap K anchor t)) = anchor :=
  tubeProjection_overlapTorus K (positiveMeridianAt anchor t)

theorem framedLongitude_tubeProjection (K : Representative) (anchor : Circle) (t : unitInterval) :
    tubeProjection K (overlapToTube K (framedLongitudeInOverlap K anchor t)) = anchor*positiveLoop t :=
  tubeProjection_overlapTorus K (framedLongitudeAt anchor t)

theorem positiveMeridian_overlapProjection (K : Representative) (anchor : Circle) (t : unitInterval) :
    overlapProjection K (positiveMeridianInOverlap K anchor t) = (anchor,positiveLoop t) :=
  overlapProjection_torus K (positiveMeridianAt anchor t)

theorem framedLongitude_overlapProjection (K : Representative) (anchor : Circle) (t : unitInterval) :
    overlapProjection K (framedLongitudeInOverlap K anchor t) = (anchor*positiveLoop t,1) :=
  overlapProjection_torus K (framedLongitudeAt anchor t)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18.positiveMeridian_tubeProjection
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18.framedLongitude_tubeProjection
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18.positiveMeridian_overlapProjection
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18.framedLongitude_overlapProjection
