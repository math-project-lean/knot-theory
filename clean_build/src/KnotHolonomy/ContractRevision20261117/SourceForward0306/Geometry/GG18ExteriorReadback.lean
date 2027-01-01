import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18OverlapMaps
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family KnotTubularNeighborhood KnotTubeMap KnotBoundaryTorus

/-- Actual overlap inclusion into the open exterior side of the S3 cover. -/
def overlapToComplement (K : Representative) : C(Overlap K,KnotComplement.Complement K) where
  toFun x := ⟨x.val,x.property.1⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

def overlapToCompactExterior (K : Representative) : C(Overlap K,KnotExterior.Exterior K) :=
  (KnotExteriorRetraction.retractionMap K).comp (overlapToComplement K)

def overlapClosedSource (K : Representative) (p : TorusSource) : KnotExterior.ClosedTubeSource K :=
  ⟨(overlapTorusSource K p).val, (tubeDomain_subset_closed K) (overlapTorusSource K p).property⟩

theorem overlapClosedSource_readback (K : Representative) (p : TorusSource) :
    KnotExterior.closedTubeMap K (overlapClosedSource K p) = (torusInOverlap K p).val := by
  change tubeMap K (overlapTorusSource K p).val =
    ((tubeHomeomorph K) (overlapTorusSource K p)).val
  exact (tubeHomeomorph_apply K _).symm

/-- The actual radial compact-exterior retraction sends our open intersection
radiusR/2 torus to the ORIGINAL boundary radiusR, preserving both circle
coordinates and their order. -/
theorem overlapToCompactExterior_torus (K : Representative) (p : TorusSource) :
    overlapToCompactExterior K (torusInOverlap K p) = KnotExterior.boundaryToExterior K p := by
  let x : KnotComplement.Complement K := overlapToComplement K (torusInOverlap K p)
  have hx : x ∈ KnotExteriorRetraction.tubePart K := by
    change (torusInOverlap K p).val ∈ KnotExterior.closedTube K
    rw [← KnotExterior.closedTubeMap_range]
    exact ⟨overlapClosedSource K p,overlapClosedSource_readback K p⟩
  have hc : KnotExteriorRetraction.tubeCoordinates K ⟨x,hx⟩ = overlapClosedSource K p := by
    apply KnotExterior.closedTubeMap_injective K
    exact (KnotExteriorRetraction.tubeCoordinates_map K ⟨x,hx⟩).trans
      (overlapClosedSource_readback K p).symm
  apply Subtype.ext
  change (KnotExteriorRetraction.retraction K x).val = _
  rw [KnotExterior.boundaryToExterior_coe]
  simp only [KnotExteriorRetraction.retraction,KnotExteriorRetraction.deformation,dif_pos hx,
    KnotExteriorRetraction.tubeDeformation,KnotExteriorRetraction.radialSource,hc]
  change tubeMap K (p.1,KnotExteriorRetraction.radialVector (tubeRadius K) 1
      (overlapRadius K • circleCoordinates p.2)) = boundaryTorus K p
  rw [show p = (p.1,p.2) from rfl,boundaryTorus_apply]
  congr 1
  congr 1
  have hr : overlapRadius K ≠ 0 := ne_of_gt (overlapRadius_pos K)
  simp [KnotExteriorRetraction.radialVector,KnotExteriorRetraction.radialLength,
    norm_smul,Real.norm_eq_abs,abs_of_pos (overlapRadius_pos K),circleCoordinates_norm,
    smul_smul,div_eq_mul_inv,hr,mul_assoc]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18.overlapClosedSource_readback
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18.overlapToCompactExterior_torus
