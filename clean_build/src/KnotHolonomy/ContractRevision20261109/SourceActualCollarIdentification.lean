import KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry

/-!
Actual identifications of the full original ambient collars.  The two
completed quotients and their own chosen smooth structures remain fixed.
The map uses the same boundary point, side, and positive time.  In
particular it preserves the actual divisor, rather than only mapping the
punctured complements abstractly.

This is a geometric input constructed from the original Geometry data.
It is not a cross-manifold Sobolev extension or a cap construction.  Full
orbifold cover transport and coefficient matching remain separate duties.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261109.SourceActualCollarIdentification
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

/-- The literal full end homeomorphism, with both already proved smooth
directions in the original ambient smooth structure. -/
def actualEndDiffeomorph (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    Diffeomorph Completion.ambientEndModel (𝓡 4)
      (UnitS3 × Completion.PositiveTime) (actualEndOpen G side) ∞ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    { toEquiv := (actualEndHomeomorph G side).toEquiv
      contMDiff_toFun := by
        apply (ContMDiff.subtypeVal_comp_iff (actualEndOpen G side)
          (actualEndHomeomorph G side)).mp
        exact (actualOpenEnd_isImmersion G side).contMDiff
      contMDiff_invFun := actualEndHomeomorph_symm_contMDiff G side }

@[simp] theorem actualEndDiffeomorph_apply_val (side : Bool)
    (p : UnitS3 × Completion.PositiveTime) :
    (actualEndDiffeomorph G side p).val =
      ASDGeometry.openEndMap (d := d) side p := rfl

/-- The divisor test is precisely the original literal boundary knot. -/
theorem actualEndDiffeomorph_divisor_iff (side : Bool)
    (p : UnitS3 × Completion.PositiveTime) :
    (actualEndDiffeomorph G side p).val ∈ range (Completion.surfaceMap d) ↔
      p.1 ∈ range (ASDGeometry.endKnot (K := K) side) := by
  change p ∈ ASDGeometry.openEndMap (d := d) side ⁻¹'
    range (Completion.surfaceMap d) ↔ _
  cases side with
  | false => exact Set.ext_iff.mp G.innerOpenEnd_surface_preimage p
  | true => exact Set.ext_iff.mp G.outerOpenEnd_surface_preimage p

variable {d₁ d₂ : ImmersedDisk K}
  (G₁ : Completion.Geometry d₁) (G₂ : Completion.Geometry d₂)

/-- Both collars use the literal same K on the outgoing side and the
literal fixed unknot on the incoming side. No chosen boundary equivalence
or replacement of either completed geometry is an additional premise. -/
def actualCollarIdentification (side : Bool) :
    letI := G₁.ambientCharts
    letI := G₁.ambientManifold
    letI := G₂.ambientCharts
    letI := G₂.ambientManifold
    Diffeomorph (𝓡 4) (𝓡 4)
      (actualEndOpen G₁ side) (actualEndOpen G₂ side) ∞ := by
  letI := G₁.ambientCharts
  letI := G₁.ambientManifold
  letI := G₂.ambientCharts
  letI := G₂.ambientManifold
  exact (actualEndDiffeomorph G₁ side).symm.trans
    (actualEndDiffeomorph G₂ side)

@[simp] theorem actualCollarIdentification_end (side : Bool)
    (p : UnitS3 × Completion.PositiveTime) :
    actualCollarIdentification G₁ G₂ side (actualEndDiffeomorph G₁ side p) =
      actualEndDiffeomorph G₂ side p := by
  letI := G₁.ambientCharts
  letI := G₁.ambientManifold
  letI := G₂.ambientCharts
  letI := G₂.ambientManifold
  change actualEndDiffeomorph G₂ side
      ((actualEndDiffeomorph G₁ side).symm (actualEndDiffeomorph G₁ side p)) = _
  rw [Diffeomorph.symm_apply_apply]

theorem actualCollarIdentification_parameter (side : Bool)
    (q : actualEndOpen G₁ side) :
    (actualEndHomeomorph G₂ side).symm
      (actualCollarIdentification G₁ G₂ side q) =
      (actualEndHomeomorph G₁ side).symm q := by
  exact (actualEndHomeomorph G₂ side).symm_apply_apply _

/-- Actual attached time is preserved, including the whole end rather
than only the product tail t > 1. -/
theorem actualCollarIdentification_time (side : Bool)
    (q : actualEndOpen G₁ side) :
    actualAttachedTime d₂ (actualCollarIdentification G₁ G₂ side q).val =
      actualAttachedTime d₁ q.val := by
  let p := (actualEndHomeomorph G₁ side).symm q
  have hq : actualEndDiffeomorph G₁ side p = q :=
    (actualEndHomeomorph G₁ side).apply_symm_apply q
  rw [← hq, actualCollarIdentification_end]
  change actualAttachedTime d₂ (ASDGeometry.openEndMap (d := d₂) side p) =
    actualAttachedTime d₁ (ASDGeometry.openEndMap (d := d₁) side p)
  rw [actualAttachedTime_openEnd_all, actualAttachedTime_openEnd_all]

/-- The actual singular locus is carried to the actual singular locus.
An orbifold-Sobolev transport theorem is deliberately not inferred from
this ordinary smooth identity alone. -/
theorem actualCollarIdentification_divisor_iff (side : Bool)
    (q : actualEndOpen G₁ side) :
    (actualCollarIdentification G₁ G₂ side q).val ∈
      range (Completion.surfaceMap d₂) ↔ q.val ∈ range (Completion.surfaceMap d₁) := by
  let p := (actualEndHomeomorph G₁ side).symm q
  have hq : actualEndDiffeomorph G₁ side p = q :=
    (actualEndHomeomorph G₁ side).apply_symm_apply q
  rw [← hq, actualCollarIdentification_end]
  exact (actualEndDiffeomorph_divisor_iff G₂ side p).trans
    (actualEndDiffeomorph_divisor_iff G₁ side p).symm

@[simp] theorem actualCollarIdentification_inverse (side : Bool)
    (q : actualEndOpen G₁ side) :
    actualCollarIdentification G₂ G₁ side
      (actualCollarIdentification G₁ G₂ side q) = q := by
  letI := G₁.ambientCharts
  letI := G₁.ambientManifold
  letI := G₂.ambientCharts
  letI := G₂.ambientManifold
  change actualEndDiffeomorph G₁ side
    ((actualEndDiffeomorph G₂ side).symm
      (actualEndDiffeomorph G₂ side ((actualEndDiffeomorph G₁ side).symm q))) = q
  rw [Diffeomorph.symm_apply_apply, Diffeomorph.apply_symm_apply]

#print axioms actualEndDiffeomorph
#print axioms actualEndDiffeomorph_apply_val
#print axioms actualEndDiffeomorph_divisor_iff
#print axioms actualCollarIdentification
#print axioms actualCollarIdentification_end
#print axioms actualCollarIdentification_parameter
#print axioms actualCollarIdentification_time
#print axioms actualCollarIdentification_divisor_iff
#print axioms actualCollarIdentification_inverse

end KnotHolonomy.ContractRevision20261109.SourceActualCollarIdentification
