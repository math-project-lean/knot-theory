import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18OverlapHomeomorph
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18RadialBounds
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family KnotTubularNeighborhood KnotTubeMap KnotBoundaryTorus

/-- Explicit radial homotopy of the actual S3 overlap onto its radiusR/2
positive normal torus. It never reaches the missing knot or exits the tube. -/
def overlapContraction (K : Representative) :
    (ContinuousMap.id (Overlap K)).Homotopy ((torusInOverlap K).comp (overlapProjection K)) where
  toFun tx := (overlapHomeomorph K).symm
    ⟨(((overlapHomeomorph K) tx.2).val.1,
      radialScale (overlapRadius K) tx.1 ((overlapHomeomorph K) tx.2).val.2 •
        ((overlapHomeomorph K) tx.2).val.2),by
      constructor
      · exact radialScale_stays_inside _ _ (overlapRadius_pos K) (overlapRadius_lt K) _ _
          ((overlapHomeomorph K) tx.2).property.2 ((overlapHomeomorph K) tx.2).property.1
      · exact smul_ne_zero (ne_of_gt (radialScale_pos _ (overlapRadius_pos K) _ _
          ((overlapHomeomorph K) tx.2).property.2)) ((overlapHomeomorph K) tx.2).property.2⟩
  continuous_toFun := by
    have hc : Continuous (fun tx : unitInterval × Overlap K => ((overlapHomeomorph K) tx.2).val) :=
      continuous_subtype_val.comp ((overlapHomeomorph K).continuous.comp continuous_snd)
    have ht : Continuous (fun tx : unitInterval × Overlap K => (tx.1:ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hs : Continuous (fun tx : unitInterval × Overlap K =>
        radialScale (overlapRadius K) tx.1 ((overlapHomeomorph K) tx.2).val.2) :=
      (continuous_const.sub ht).add (ht.mul
        (continuous_const.div hc.snd.norm (fun tx => norm_ne_zero_iff.mpr
          ((overlapHomeomorph K) tx.2).property.2)))
    exact (overlapHomeomorph K).symm.continuous.comp
      ((hc.fst.prodMk (hs.smul hc.snd)).subtype_mk _)
  map_zero_left x := by
    change (overlapHomeomorph K).symm _ = x
    simpa [radialScale] using (overlapHomeomorph K).symm_apply_apply x
  map_one_left x := by
    change (overlapHomeomorph K).symm _ = torusInOverlap K (overlapProjection K x)
    apply (overlapHomeomorph K).injective
    rw [(overlapHomeomorph K).apply_symm_apply]
    apply Subtype.ext
    rw [overlapHomeomorph_torus]
    change ((overlapCoordinates K x).1,
      radialScale (overlapRadius K) 1 (overlapCoordinates K x).2 • (overlapCoordinates K x).2) =
      ((overlapCoordinates K x).1, overlapRadius K • circleCoordinates
        (normalDirection (overlapCoordinates K x).2 (overlapCoordinates_nonzero K x)))
    rw [circleCoordinates_normalDirection]
    simp [radialScale,div_eq_mul_inv,smul_smul]

theorem overlapContraction_fixes_torus (K : Representative) (t : unitInterval) (p : TorusSource) :
    overlapContraction K (t,torusInOverlap K p) = torusInOverlap K p := by
  change (overlapHomeomorph K).symm _ = torusInOverlap K p
  apply (overlapHomeomorph K).injective
  rw [(overlapHomeomorph K).apply_symm_apply]
  apply Subtype.ext
  change (((overlapHomeomorph K) (torusInOverlap K p)).val.1,
    radialScale (overlapRadius K) t ((overlapHomeomorph K) (torusInOverlap K p)).val.2 •
      ((overlapHomeomorph K) (torusInOverlap K p)).val.2) = _
  rw [overlapHomeomorph_torus]
  have hn : ‖overlapRadius K • circleCoordinates p.2‖ = overlapRadius K := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (overlapRadius_pos K),circleCoordinates_norm,mul_one]
  simp [radialScale,hn,div_self (ne_of_gt (overlapRadius_pos K))]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18.overlapContraction
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18.overlapContraction_fixes_torus
