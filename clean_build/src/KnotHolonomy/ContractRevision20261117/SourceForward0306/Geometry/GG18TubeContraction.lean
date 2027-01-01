import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family
open KnotTubularNeighborhood KnotTubeMap

/-- Actual radial contraction inside the fixed open S3 tube, transported
through its original tube homeomorphism; every intermediate point stays in
that same tube and the original embedded knot is fixed pointwise. -/
def tubeContraction (K : Representative) :
    (ContinuousMap.id (TubeOpen K)).Homotopy ((tubeCore K).comp (tubeProjection K)) where
  toFun tx := (tubeHomeomorph K) ⟨((tubeCoordinates K tx.2).val.1,
      (1-(tx.1 : ℝ)) • (tubeCoordinates K tx.2).val.2), by
    have hn : ‖(tubeCoordinates K tx.2).val.2‖ < tubeRadius K := (tubeCoordinates K tx.2).property
    change ‖(1-(tx.1 : ℝ)) • (tubeCoordinates K tx.2).val.2‖ < tubeRadius K
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr tx.1.property.2)]
    nlinarith [norm_nonneg (tubeCoordinates K tx.2).val.2,tx.1.property.1]⟩
  continuous_toFun := by
    have hc : Continuous (fun tx : unitInterval × TubeOpen K => (tubeCoordinates K tx.2).val) :=
      continuous_subtype_val.comp ((tubeHomeomorph K).symm.continuous.comp continuous_snd)
    exact (tubeHomeomorph K).continuous.comp
      ((hc.fst.prodMk ((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).smul hc.snd)).subtype_mk _)
  map_zero_left x := by
    change (tubeHomeomorph K) _ = x
    simpa [tubeCoordinates] using (tubeHomeomorph K).apply_symm_apply x
  map_one_left x := by
    change (tubeHomeomorph K) _ = (tubeHomeomorph K) _
    congr 1
    apply Subtype.ext
    simp [tubeProjection]

theorem tubeContraction_fixes_core (K : Representative) (t : unitInterval) (s : Circle) :
    tubeContraction K (t,tubeCore K s) = tubeCore K s := by
  change (tubeHomeomorph K) _ = (tubeHomeomorph K) _
  congr 1
  apply Subtype.ext
  have hc : (tubeCoordinates K (tubeCore K s)).val = (s,0) := by
    change ((tubeHomeomorph K).symm ((tubeHomeomorph K) _)).val = (s,0)
    rw [(tubeHomeomorph K).symm_apply_apply]
  change ((tubeCoordinates K (tubeCore K s)).val.1,
    (1-(t:ℝ)) • (tubeCoordinates K (tubeCore K s)).val.2) = (s,0)
  rw [hc]
  simp

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18.tubeContraction
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18.tubeContraction_fixes_core
