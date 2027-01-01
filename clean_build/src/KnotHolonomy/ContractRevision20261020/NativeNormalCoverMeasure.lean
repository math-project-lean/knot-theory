import KnotHolonomy.ContractRevision20261020.NativeNormalCoverPolarMeasure

/-! The actual four-dimensional normal uniformizing map preserves
Lebesgue measure. The two original tangential coordinates are unchanged,
and the two original normal coordinates are the same planar coverMap.
The canonical base/normal splitting has its true product volume law. -/
noncomputable section
open Set Function MeasureTheory
open scoped Topology ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverMeasure
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open NativeNormalCoverPolarMeasure NativeNormalCoverMetricCoordinates PositiveWeightSupply

def actualBaseNormalSplit : Model 4 ≃L[ℝ] Model 2 × Model 2 :=
  EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 2) (m := 2)

theorem actualBaseNormalSplit_fst (z : Model 4) :
    (actualBaseNormalSplit z).1 = ASDGeometry.baseCoordinates z := by
  calc
    _ = WithLp.toLp 2 ![z 0,z 1] := by
      ext i
      fin_cases i <;> rfl
    _ = _ := by
      ext i
      fin_cases i <;> simp [ASDGeometry.baseCoordinates]

theorem actualBaseNormalSplit_snd (z : Model 4) :
    (actualBaseNormalSplit z).2 = ASDGeometry.normalProjection z := by
  rw [actualNormalProjection_coordinates]
  ext i
  fin_cases i <;> rfl

/-- Genuine product volume, proved through the literal isometry to the
Euclidean product and its canonical volume-preserving underlying map. -/
theorem actualBaseNormalSplit_measurePreserving : MeasurePreserving actualBaseNormalSplit := by
  have h₁ := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finSumFinEquiv : (Fin 2 ⊕ Fin 2) ≃ Fin 4).symm).measurePreserving
  have h₂ := (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin 2 ⊕ Fin 2 => ℝ)).measurePreserving
  have h₃ := WithLp.volume_preserving_ofLp (Model 2) (Model 2)
  exact h₃.comp (h₂.comp h₁)

theorem actualBaseNormalSplit_symm_measurePreserving :
    MeasurePreserving actualBaseNormalSplit.symm :=
  MeasurePreserving.symm actualBaseNormalSplit.toHomeomorph.toMeasurableEquiv
    actualBaseNormalSplit_measurePreserving

theorem actualBaseNormalSplit_uniformizing (nu : ℕ) (z : Model 4) :
    actualBaseNormalSplit (ASDGeometry.normalUniformizingCoordinates nu z) =
      Prod.map id (coverMap nu) (actualBaseNormalSplit z) := by
  apply Prod.ext
  · simpa only [actualBaseNormalSplit_fst,Prod.map_fst,id_eq] using
      actualBaseCoordinates_uniformizing nu z
  · simpa only [actualBaseNormalSplit_snd,Prod.map_snd] using
      actualNormalProjection_uniformizing nu z

/-- The original four-dimensional map itself has the asserted measure
law. Its exact norm-preserving angular formula is retained everywhere. -/
theorem actualNormalUniformizing_measurePreserving (nu : ℕ) (hnu : 0 < nu) :
    MeasurePreserving (ASDGeometry.normalUniformizingCoordinates nu) := by
  have hp := (MeasurePreserving.id (volume : Measure (Model 2))).prod
    (actualCoverMap_measurePreserving nu hnu)
  have h := actualBaseNormalSplit_symm_measurePreserving.comp
    (hp.comp actualBaseNormalSplit_measurePreserving)
  have he : actualBaseNormalSplit.symm ∘ Prod.map id (coverMap nu) ∘ actualBaseNormalSplit =
      ASDGeometry.normalUniformizingCoordinates nu := by
    funext z
    apply actualBaseNormalSplit.injective
    simp only [Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply,
      actualBaseNormalSplit_uniformizing]
  rwa [he] at h

theorem actualNormalUniformizing_lintegral (nu : ℕ) (hnu : 0 < nu)
    (f : Model 4 → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f (ASDGeometry.normalUniformizingCoordinates nu z)) = ∫⁻ y, f y :=
  (actualNormalUniformizing_measurePreserving nu hnu).lintegral_comp hf

/-- All actual sheets above a measurable normal-coordinate set are
accounted for in one exact integral, with no omitted angular cut. -/
theorem actualNormalUniformizing_lintegral_preimage (nu : ℕ) (hnu : 0 < nu)
    (S : Set (Model 4)) (hS : MeasurableSet S)
    (f : Model 4 → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z in ASDGeometry.normalUniformizingCoordinates nu ⁻¹' S,
      f (ASDGeometry.normalUniformizingCoordinates nu z)) = ∫⁻ y in S, f y :=
  (actualNormalUniformizing_measurePreserving nu hnu).setLIntegral_comp_preimage hS hf

/-- The same law needs measurability only on the actual coordinate set.
This allows genuine partial charts with arbitrary totalizations outside
their source, while retaining every original value on the source. -/
theorem actualNormalUniformizing_lintegral_preimage_ae (nu : ℕ) (hnu : 0 < nu)
    (S : Set (Model 4)) (hS : MeasurableSet S)
    (f : Model 4 → ℝ≥0∞) (hf : AEMeasurable f (volume.restrict S)) :
    (∫⁻ z in ASDGeometry.normalUniformizingCoordinates nu ⁻¹' S,
      f (ASDGeometry.normalUniformizingCoordinates nu z)) = ∫⁻ y in S, f y := by
  have hp := (actualNormalUniformizing_measurePreserving nu hnu).restrict_preimage hS
  have hf' : AEMeasurable f ((volume.restrict
      (ASDGeometry.normalUniformizingCoordinates nu ⁻¹' S)).map
        (ASDGeometry.normalUniformizingCoordinates nu)) := by
    rw [hp.map_eq]
    exact hf
  calc
    _ = ∫⁻ y, f y ∂((volume.restrict
        (ASDGeometry.normalUniformizingCoordinates nu ⁻¹' S)).map
          (ASDGeometry.normalUniformizingCoordinates nu)) :=
      (lintegral_map' hf' hp.aemeasurable).symm
    _ = _ := by rw [hp.map_eq]

theorem actualNormalUniformizing_measure_preimage (nu : ℕ) (hnu : 0 < nu)
    (S : Set (Model 4)) (hS : MeasurableSet S) :
    volume (ASDGeometry.normalUniformizingCoordinates nu ⁻¹' S) = volume S :=
  (actualNormalUniformizing_measurePreserving nu hnu).measure_preimage hS.nullMeasurableSet

#print axioms actualBaseNormalSplit_measurePreserving
#print axioms actualNormalUniformizing_measurePreserving
#print axioms actualNormalUniformizing_lintegral_preimage

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverMeasure
