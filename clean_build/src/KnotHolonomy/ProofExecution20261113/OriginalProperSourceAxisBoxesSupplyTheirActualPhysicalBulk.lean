import KnotHolonomy.ProofExecution20261113.OriginalPhysicalAtlasCutBoxesHaveTheirActualSignedReparametrizedFaces
import KnotHolonomy.Dots.Development.ImmersedCobordism.ProperSourceMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDSameWeakCurvatureDeterminesItsActualPhysicalNumbers

noncomputable section

open Set Filter MeasureTheory Function Manifold
open scoped Topology ContDiff BigOperators Manifold Matrix Matrix.Norms.Elementwise ENNReal
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalProperSourceAxisBoxesSupplyTheirActualPhysicalBulk

universe u
open OriginalPhysicalAtlasCutBoxesHaveTheirActualSignedReparametrizedFaces
open OriginalPhysicalAtlasCutBoxesHaveTheirActualCommonInternalFaces
open OriginalPhysicalAtlasCutBoxesHaveTheirActualVanishingOuterFaces
open OriginalPhysicalAtlasCutBoxesSupplyTheirActualRelativeStokes
open OriginalPhysicalAtlasPartitionSuppliesItsActualRelativeBoundary
open OriginalProductCollarBoxesSupplyTheirActualCommonFaceRefinement
open OriginalWeightedAxisIntegralsKeepTheirActualOrientedChartValues

open private signedRead from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalAtlasCutBoxesHaveTheirActualSignedReparametrizedFaces

private abbrev baseAxis (j : Fin 2) : Plane 2 := EuclideanSpace.single j 1
private abbrev curlAxis (A : AxisForm) (x : Plane 2) : ℂ :=
  fderiv ℝ (A 1) x (baseAxis 0) - fderiv ℝ (A 0) x (baseAxis 1)
private abbrev cAxis (A : AxisForm) (x : Plane 2) : ℝ :=
  (Complex.I * curlAxis A x).re / (2 * Real.pi)

private abbrev localAxisConnection (q : Plane 2 → Plane 2) (g : Plane 2 → Circle)
    (A : AxisForm) (j : Fin 2) (x : Plane 2) : ℂ :=
  (g x : ℂ) * (∑ k : Fin 2, (fderiv ℝ q x (baseAxis j)) k • A k (q x)) * (g x : ℂ)⁻¹ -
    fderiv ℝ (fun y => (g y : ℂ)) x (baseAxis j) * (g x : ℂ)⁻¹

/-- Same original proper-source sheet, not the image quotient at self-intersections. -/
private abbrev axisCell (q : Plane 2 → Plane 2) (lo hi : Fin 2 → ℝ) : Set (Plane 2) :=
  q '' (pack '' Icc lo hi)

private abbrev sourceCell {knot : Representative} (disk : ImmersedDisk knot)
    (q : Plane 2 → Plane 2) (lo hi : Fin 2 → ℝ) : Set (PuncturedSource disk) :=
  Subtype.val ⁻¹' axisCell q lo hi

private theorem sourceInclOriginalEmbedding {knot : Representative} (disk : ImmersedDisk knot) :
    MeasurableEmbedding (Subtype.val : PuncturedSource disk → Plane 2) :=
  properSourceInclusion_measurableEmbedding disk

private theorem sourceAreaOriginalLiteralMap {knot : Representative} (disk : ImmersedDisk knot) :
    Measure.map (Subtype.val : PuncturedSource disk → Plane 2) (properSourceAreaMeasure disk) =
      (volume : Measure (Plane 2)).restrict (PuncturedSource disk) :=
  properSourceAreaMeasure_map disk

private theorem localized_actual_proper_area_map {knot : Representative} (disk : ImmersedDisk knot)
    {P : Set (Plane 2)} (hP : MeasurableSet P) (hSub : P ⊆ PuncturedSource disk) :
    Measure.map (Subtype.val : PuncturedSource disk → Plane 2)
      ((properSourceAreaMeasure disk).restrict (Subtype.val ⁻¹' P)) = volume.restrict P := by
  rw [← Measure.restrict_map (sourceInclOriginalEmbedding disk).measurable hP,
    sourceAreaOriginalLiteralMap, Measure.restrict_restrict_of_subset hSub]

/-- The derived actual coordinate area goes to the restriction of the original
proper-source area, not a measure chosen separately on a box. -/
private theorem actual_proper_axis_cell_measure {knot : Representative} (disk : ImmersedDisk knot)
    {D O : Set (Plane 2)} {q : Plane 2 → Plane 2}
    (hD : IsCompact D) (hO : IsOpen O) (hDO : D ⊆ O) (hq : ContDiffOn ℝ ∞ q O)
    (hInj : InjOn q D) (hSheet : q '' D ⊆ PuncturedSource disk) :
    MeasurableSet (q '' D) ∧
    Measure.map q ((volume.restrict D).withDensity
      (fun x => ENNReal.ofReal |(fderiv ℝ q x).toLinearMap.det|)) =
    Measure.map (Subtype.val : PuncturedSource disk → Plane 2)
      ((properSourceAreaMeasure disk).restrict (Subtype.val ⁻¹' (q '' D))) := by
  have hImage := hD.image_of_continuousOn (hq.continuousOn.mono hDO)
  refine ⟨hImage.isClosed.measurableSet, ?_⟩
  rw [localized_actual_proper_area_map disk hImage.isClosed.measurableSet hSheet]
  refine MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar volume
    hD.isClosed.measurableSet.nullMeasurableSet (fun x hx => ?_) hInj
  exact (((hq.differentiableOn (by simp)) x (hDO hx)).differentiableAt
    (hO.mem_nhds (hDO hx))).hasFDerivAt.hasFDerivWithinAt

private theorem actual_proper_axis_cell_integral {knot : Representative} (disk : ImmersedDisk knot)
    {P : Set (Plane 2)} (hP : MeasurableSet P) (hSub : P ⊆ PuncturedSource disk) (f : Plane 2 → ℝ) :
    (∫ y in P, f y) = ∫ x in Subtype.val ⁻¹' P, f (x : Plane 2) ∂properSourceAreaMeasure disk := by
  rw [← localized_actual_proper_area_map disk hP hSub]
  exact (sourceInclOriginalEmbedding disk).integral_map f

private theorem native_axis_coefficient_sub (A B : AxisForm) (x : Plane 2) :
    (Complex.I * (curlAxis A x - curlAxis B x)).re / (2 * Real.pi) = cAxis A x - cAxis B x := by
  rw [mul_sub, Complex.sub_re, sub_div]

private theorem same_proper_source_axis_region_sum {knot : Representative} (disk : ImmersedDisk knot)
    {N : ℕ} {W : Set (PuncturedSource disk)} (cells : Fin N → Set (PuncturedSource disk))
    (hW : W = ⋃ i, cells i) (hCell : ∀ i, MeasurableSet (cells i))
    (hSeparate : Pairwise (AEDisjoint (properSourceAreaMeasure disk) on cells))
    (f : PuncturedSource disk → ℝ) (hf : Integrable f (properSourceAreaMeasure disk)) :
    (∫ x in W, f x ∂properSourceAreaMeasure disk) =
      ∑ i, ∫ x in cells i, f x ∂properSourceAreaMeasure disk := by
  rw [hW, Measure.restrict_iUnion_ae hSeparate (fun i => (hCell i).nullMeasurableSet),
    Measure.sum_fintype]
  exact integral_finsetSum_measure (fun _ _ => hf.integrableOn)

private theorem native_axis_density_integrable {knot : Representative} {disk : ImmersedDisk knot}
    (G : Completion.Geometry disk) (Ω : SurfaceCurvature G) (hΩ : SurfaceIntegrability G Ω) :
    Integrable (fun x => -monopoleDensity G Ω x / 2) (properSourceAreaMeasure disk) :=
  hΩ.1.neg.div_const 2

set_option linter.unusedVariables false in
def ActualLocatedAxisBulkWithPair (O : Set (EuclideanSpace ℝ (Fin 2)))
    (bulk : ℝ) (faceValue : Fin 2 → Bool → ℝ) (marked : Fin 2 → Bool → Prop)
    (domain : Fin 2 → Bool → Set (Fin 1 → ℝ))
    (trace : Fin 2 → Bool → (Fin 1 → ℝ) → ℝ) (lower upper : Fin 2 → ℝ) (A B : AxisForm) : Prop :=
  let E2 := EuclideanSpace ℝ (Fin 2)
  let coord : E2 ≃L[ℝ] (Fin 2 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
  let OneForm := Fin 2 → E2 → ℂ
  let e := fun i : Fin 2 => (EuclideanSpace.single i (1 : ℝ) : E2)
  let d := fun (i : Fin 2) (f : E2 → ℂ) (x : E2) => fderiv ℝ f x (e i)
  let curv := fun (A : OneForm) (x : E2) => d 0 (A 1) x - d 1 (A 0) x
  let firstChern := fun z : ℂ => (Complex.I * z).re / (2 * Real.pi)
  let relative := fun (A B : OneForm) (i : Fin 2) (x : E2) => firstChern (A i x - B i x)
  let flux := fun (A B : OneForm) (i : Fin 2) (x : E2) =>
    (![relative A B 1 x, -relative A B 0 x] : Fin 2 → ℝ) i
  let weightedFace := fun (A B : OneForm) (χ : E2 → ℝ)
      (a b : Fin 2 → ℝ) (i : Fin 2) (r : ℝ) =>
    ∫ z in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      χ (coord.symm (i.insertNth r z)) * flux A B i (coord.symm (i.insertNth r z))
  let correction := fun (A B : OneForm) (χ : E2 → ℝ) (x : E2) =>
    ∑ i : Fin 2, fderiv ℝ χ x (e i) * flux A B i x
  (∀ i, ContDiffOn ℝ ∞ (A i) O ∧ ContDiffOn ℝ ∞ (B i) O) ∧
  lower ≤ upper ∧ coord.symm '' Icc lower upper ⊆ O ∧
  bulk = (∫ z in Icc lower upper, (fun x => firstChern (curv A x) - firstChern (curv B x)) (coord.symm z)) ∧
  (∀ i t, faceValue i t =
     ∫ z in Icc (lower ∘ i.succAbove) (upper ∘ i.succAbove),
      (fun x => flux A B i x) (coord.symm (i.insertNth (if t then upper i else lower i) z))) ∧
  (∀ i t, domain i t = Icc (lower ∘ i.succAbove) (upper ∘ i.succAbove)) ∧
  (∀ i t, EqOn (trace i t) (fun z => flux A B i (coord.symm (i.insertNth (if t then upper i else lower i) z))) (domain i t)) ∧
  ∀ i t, marked i t → ∀ z ∈ Icc (lower ∘ i.succAbove) (upper ∘ i.succAbove),
      ∀ j, A j (coord.symm (i.insertNth (if t then upper i else lower i) z)) =
        B j (coord.symm (i.insertNth (if t then upper i else lower i) z))

private theorem actual_located_axis_from_pair
    {O : Set (Plane 2)} {bulk : ℝ} {face : Fin 2 → Bool → ℝ}
    {marked : Fin 2 → Bool → Prop} {domain : Fin 2 → Bool → Set (Fin 1 → ℝ)}
    {trace : Fin 2 → Bool → (Fin 1 → ℝ) → ℝ}
    {lo hi : Fin 2 → ℝ} {A B : AxisForm}
    (hRead : ActualLocatedAxisBulkWithPair O bulk face marked domain trace lo hi A B) :
    ActualLocatedOrderedLineBoxReadWithTrace O bulk face marked domain trace lo hi ∧
      IsCompact (pack '' Icc lo hi) ∧ (pack '' Icc lo hi) ⊆ O ∧
      bulk = ∫ x in pack '' Icc lo hi, cAxis A x - cAxis B x := by
  delta ActualLocatedAxisBulkWithPair at hRead
  obtain ⟨hSmooth, hOrder, hBox, hBulk, hFace, hDomain, hTrace, hAgree⟩ := hRead
  refine ⟨⟨A, B, hSmooth, hOrder, hBox, hBulk, hFace, hDomain, hTrace, hAgree⟩, ?_, hBox, ?_⟩
  · change IsCompact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm '' Icc lo hi)
    exact isCompact_Icc.image (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous
  · have hPack : MeasurePreserving (pack (n := 2)) volume volume :=
      PiLp.volume_preserving_toLp (Fin 2)
    exact hBulk.trans
      (hPack.setIntegral_image_emb pack.measurableEmbedding (fun x => cAxis A x - cAxis B x)
        (Icc lo hi)).symm

private theorem same_original_axis_box_has_its_actual_restricted_source_bulk
    {knot : Representative} (disk : ImmersedDisk knot)
    {O V : Set (Plane 2)} {q : Plane 2 → Plane 2} {g : Plane 2 → Circle} {A B : AxisForm}
    {bulk : ℝ} {face : Fin 2 → Bool → ℝ} {marked : Fin 2 → Bool → Prop}
    {domain : Fin 2 → Bool → Set (Fin 1 → ℝ)} {trace : Fin 2 → Bool → (Fin 1 → ℝ) → ℝ}
    {lo hi : Fin 2 → ℝ}
    (hO : IsOpen O) (hV : IsOpen V) (hMap : MapsTo q O V) (hq : ContDiffOn ℝ ∞ q O)
    (hAB : ∀ i, ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V)
    (hg : ContDiffOn ℝ ∞ (fun x => (g x : ℂ)) O)
    (hInj : InjOn q (pack '' Icc lo hi))
    (hPos : ∀ z ∈ pack '' Icc lo hi, 0 ≤ (fderiv ℝ q z).toLinearMap.det)
    (hSheet : axisCell q lo hi ⊆ PuncturedSource disk)
    (hBox : ActualLocatedAxisBulkWithPair O bulk face marked domain trace lo hi
      (localAxisConnection q g A) (localAxisConnection q g B)) :
    ActualLocatedOrderedLineBoxReadWithTrace O bulk face marked domain trace lo hi ∧
    MeasurableSet (sourceCell disk q lo hi) ∧
    Measure.map q ((volume.restrict (pack '' Icc lo hi)).withDensity
      (fun z => ENNReal.ofReal |(fderiv ℝ q z).toLinearMap.det|)) =
      Measure.map (Subtype.val : PuncturedSource disk → Plane 2)
        ((properSourceAreaMeasure disk).restrict (sourceCell disk q lo hi)) ∧
    bulk = ∫ x in sourceCell disk q lo hi,
      cAxis A (x : Plane 2) - cAxis B (x : Plane 2) ∂properSourceAreaMeasure disk := by
  obtain ⟨hRead, hCompact, hIn, hBulk⟩ := actual_located_axis_from_pair hBox
  obtain ⟨hImage, hMeasure⟩ := actual_proper_axis_cell_measure disk hCompact hO hIn hq hInj hSheet
  have hTransport :=
    the_same_weighted_axis_integrals_keep_their_actual_oriented_chart_values
      O V q A B g (fun _ => 1) hO hV hMap hq hAB hg contDiffOn_const
  have hCOV := hTransport.2.2.1 (pack '' Icc lo hi) 1 hCompact.isClosed.measurableSet hIn hInj
    (Or.inl rfl) (fun x hx => by simpa only [one_mul] using hPos x hx)
  have hIntegral : bulk = ∫ y in axisCell q lo hi, cAxis A y - cAxis B y := by
    calc
      bulk = ∫ x in pack '' Icc lo hi,
          cAxis (localAxisConnection q g A) x - cAxis (localAxisConnection q g B) x := hBulk
      _ = ∫ x in pack '' Icc lo hi, (Complex.I * (curlAxis (localAxisConnection q g A) x -
          curlAxis (localAxisConnection q g B) x)).re / (2 * Real.pi) := by
        exact integral_congr_ae (ae_of_all _ fun x => (native_axis_coefficient_sub _ _ x).symm)
      _ = ∫ y in axisCell q lo hi, (Complex.I * (curlAxis A y - curlAxis B y)).re / (2 * Real.pi) := by
        simpa only [one_mul] using hCOV
      _ = ∫ y in axisCell q lo hi, cAxis A y - cAxis B y :=
        integral_congr_ae (ae_of_all _ fun x => native_axis_coefficient_sub _ _ x)
  refine ⟨hRead, hImage.preimage (sourceInclOriginalEmbedding disk).measurable, hMeasure, ?_⟩
  exact hIntegral.trans (actual_proper_axis_cell_integral disk hImage hSheet fun x => cAxis A x - cAxis B x)

private theorem same_capped_axis_bulk_sum
    {knot : Representative} {disk : ImmersedDisk knot} (G : Completion.Geometry disk)
    (Ωb Ωr : SurfaceCurvature G) (hΩb : SurfaceIntegrability G Ωb) (hΩr : SurfaceIntegrability G Ωr)
    {N : ℕ} {W : Set (PuncturedSource disk)} (cells : Fin N → Set (PuncturedSource disk))
    (hW : W = ⋃ i, cells i) (hCell : ∀ i, MeasurableSet (cells i))
    (hSeparate : Pairwise (AEDisjoint (properSourceAreaMeasure disk) on cells))
    (A B : AxisForm) (bulk : Fin N → ℝ)
    (hBefore : ∀ x : PuncturedSource disk, cAxis A (x : Plane 2) = -monopoleDensity G Ωb x / 2)
    (hResidual : ∀ x : PuncturedSource disk, cAxis B (x : Plane 2) = -monopoleDensity G Ωr x / 2)
    (hBulk : ∀ i, bulk i =
      ∫ x in cells i, cAxis A (x : Plane 2) - cAxis B (x : Plane 2) ∂properSourceAreaMeasure disk)
    (mb mr : ℤ) (cap : ℝ)
    (hMb : (mb : ℝ) = cap + ∫ x in W, -monopoleDensity G Ωb x / 2 ∂properSourceAreaMeasure disk)
    (hMr : (mr : ℝ) = cap + ∫ x in W, -monopoleDensity G Ωr x / 2 ∂properSourceAreaMeasure disk) :
    (mb : ℝ) - (mr : ℝ) = ∑ i, bulk i := by
  let f := fun x => -monopoleDensity G Ωb x / 2
  let g := fun x => -monopoleDensity G Ωr x / 2
  have hf := native_axis_density_integrable G Ωb hΩb
  have hg := native_axis_density_integrable G Ωr hΩr
  calc
    (mb : ℝ) - (mr : ℝ) =
        (∫ x in W, f x ∂properSourceAreaMeasure disk) -
        (∫ x in W, g x ∂properSourceAreaMeasure disk) := by
      rw [hMb, hMr]
      change (cap + (∫ x in W, f x ∂properSourceAreaMeasure disk)) -
          (cap + (∫ x in W, g x ∂properSourceAreaMeasure disk)) = _
      ring
    _ = ∫ x in W, f x - g x ∂properSourceAreaMeasure disk :=
      (integral_sub (hf.integrableOn (s := W)) (hg.integrableOn (s := W))).symm
    _ = ∑ i, ∫ x in cells i, f x - g x ∂properSourceAreaMeasure disk :=
      same_proper_source_axis_region_sum disk cells hW hCell hSeparate (fun x => f x - g x) (hf.sub hg)
    _ = ∑ i, bulk i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hBulk i]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change f x - g x = cAxis A (x : Plane 2) - cAxis B (x : Plane 2)
        rw [hBefore x, hResidual x]

set_option linter.unusedVariables false in
def ExpectedWholeB2742 : Prop :=
  let E := EuclideanSpace ℝ (Fin 4)
  let E2 := EuclideanSpace ℝ (Fin 2)
  let A := ASDAdjoint.AdjointModel
  let V := SU2Model
  let Op := V →L[ℂ] V
  let Mat := Matrix (Fin 2) (Fin 2) ℂ
  let b := fun j : Fin 2 => (EuclideanSpace.single j (1 : ℂ) : V)
  let toOp : A → Op := ASDAdjoint.AdjointFiber.toEnd V
  let twoDet := fun (v w : V) => v 0 * w 1 - v 1 * w 0
  let SU := fun (g : Op) =>
    (∀ v w : V, inner ℂ (g v) (g w) = inner ℂ v w) ∧
    ∀ v w : V, twoDet (g v) (g w) = twoDet v w
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
    [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (I : Type) [Fintype I],
    ∀ (physicalCore : Set M) (physicalCover : I → Set M) (fromChart : I → E → M),
    IsCompact physicalCore → (∀ j, IsOpen (physicalCover j)) →
    physicalCore ⊆ ⋃ j, physicalCover j →
    ∀
    (K U Z F : I → Set E) (retract : I → E → E) (log : I → E → A)
    (cartan : I → A →L[ℝ] A) (χ η : I → E → ℝ)
    (overlap : I → I → Set E) (rechart : I → I → E → E)
    (changeFrame : I → I → E → A →L[ℝ] A)
    (radius ε : ℝ)
    (original : I → E → Op) (c firstLine : I → Op)
    (frame frameInv : I → I → E → Op)
    (Oaxis : I → Set E2) (axisEmbed : I → E2 → E),
    (∀ i, IsOpen (Oaxis i) ∧ MapsTo (axisEmbed i) (Oaxis i) (Z i) ∧
      ContDiffOn ℝ ∞ (axisEmbed i) (Oaxis i)) →
    (∀ i, ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (fromChart i) (U i)) →
    (∀ i x, x ∈ K i → fromChart i x ∈ physicalCore) →
    (∀ i j x, x ∈ U i → fromChart i x ∈ physicalCover j → x ∈ overlap i j) →
    (∀ i j x, x ∈ K i → x ∈ overlap i j →
      fromChart j (rechart i j x) = fromChart i x) →
    (∀ i, IsCompact (K i) ∧ IsOpen (U i) ∧ K i ⊆ U i ∧ Z i ⊆ K i ∧ F i ⊆ K i) →
    (∀ i, ContinuousOn (log i) (U i) ∧ ContDiff ℝ ∞ (retract i) ∧
      ContDiff ℝ ∞ (χ i) ∧ ContDiff ℝ ∞ (η i)) →
    (∀ i z, z ∈ Z i → retract i z = z ∧ χ i z = 1) →
    (∀ i x, x ∈ K i → χ i x ≠ 0 → retract i x ∈ Z i) →
    (∀ i x, x ∈ K i → 0 ≤ χ i x ∧ χ i x ≤ 1 ∧ 0 ≤ η i x ∧ η i x ≤ 1) →
    (∀ i x, x ∈ F i → η i x = 0) →
    (∀ i x, x ∈ K i → η i x • log i x = log i x) →
    (∀ i a, cartan i (cartan i a) = cartan i a) →
    (∀ i z, z ∈ Z i → cartan i (log i z) = log i z) →
    (∀ i j, IsOpen (overlap i j) ∧ ContDiffOn ℝ ∞ (rechart i j) (overlap i j) ∧
      ContDiffOn ℝ ∞ (changeFrame i j) (overlap i j)) →
    (∀ i j x, x ∈ K i → x ∈ overlap i j →
      rechart i j x ∈ K j ∧
      changeFrame i j x (log j (rechart i j x)) = log i x ∧
      ∀ a : A, ‖changeFrame i j x a‖ = ‖a‖) →
    (∀ i j k x, x ∈ K i → x ∈ overlap i j → fromChart i x ∈ physicalCover k →
      rechart j k (rechart i j x) = rechart i k x ∧
      (changeFrame i j x).comp (changeFrame j k (rechart i j x)) = changeFrame i k x) →
    (∀ i j z, z ∈ Z i → fromChart i z ∈ physicalCover j → rechart i j z ∈ Z j ∧
      ∀ a : A, cartan i (changeFrame i j z a) = changeFrame i j z (cartan j a)) →
    (∀ i j x, x ∈ F i → fromChart i x ∈ physicalCover j → rechart i j x ∈ F j) →
    0 < ε → ε ≤ radius / 2 → (∀ i x, x ∈ K i → ‖log i x‖ ≤ radius / 2) →
    (∀ i v, firstLine i v = EuclideanSpace.single (0 : Fin 2) (v 0)) →
    (∀ i a, cartan i a = a → Commute (firstLine i) (toOp a)) →
    (∀ i, SU (c i) ∧ Commute (firstLine i) (c i)) →
    (∀ i x, x ∈ K i → original i x = c i * NormedSpace.exp (toOp (log i x))) →
    (∀ i j x, x ∈ K i → x ∈ overlap i j →
      SU (frame i j x) ∧ frame i j x * frameInv i j x = 1 ∧
      frameInv i j x * frame i j x = 1 ∧
      SemiconjBy (frame i j x) (c j) (c i) ∧
      ∀ a, SemiconjBy (frame i j x) (toOp a) (toOp (changeFrame i j x a))) →
    ∃ (ρ : SmoothPartitionOfUnity I (𝓘(ℝ, E)) M physicalCore)
      (localSmooth smooth : I → E → A),
      ρ.IsSubordinate physicalCover ∧
      let weight := fun i j x => ρ j (fromChart i x)
      (∀ i j, ContDiffOn ℝ ∞ (weight i j) (U i) ∧
        tsupport (weight i j) ∩ U i ⊆ overlap i j) ∧
      (∀ i x, x ∈ K i → (∀ j, 0 ≤ weight i j x) ∧ (∑ j : I, weight i j x) = 1) ∧
      (∀ i j k x, x ∈ K i → x ∈ overlap i j →
        weight i k x = weight j k (rechart i j x)) ∧
      (∀ i x, x ∈ U i → fromChart i x ∈ interior physicalCore →
        (∑ j : I, fderiv ℝ (weight i j) x) = 0) ∧
      (∀ i, ContDiff ℝ ∞ (localSmooth i)) ∧
      (∀ i x, smooth i x =
        ∑ j : I, weight i j x • changeFrame i j x (localSmooth j (rechart i j x))) ∧
      (∀ i, ContDiffOn ℝ ∞ (smooth i) (U i)) ∧
      (∀ i x, x ∈ K i → ‖smooth i x - log i x‖ < ε) ∧
      let path := fun i (p : ℝ × E) => (1 - p.1) • log i p.2 + p.1 • smooth i p.2
      let H := fun i (p : ℝ × E) => c i * NormedSpace.exp (toOp (path i p))
      let smoothGauge := fun i x => c i * NormedSpace.exp (toOp (smooth i x))
      (∀ i, ContDiffOn ℝ ∞ (smoothGauge i) (U i)) ∧
      (∀ i, ContinuousOn (H i) (Icc (0 : ℝ) 1 ×ˢ K i)) ∧
      (∀ i x, x ∈ K i → H i (0, x) = original i x ∧ H i (1, x) = smoothGauge i x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i x, x ∈ K i → SU (H i (t,x)) ∧ ‖path i (t,x)‖ < radius) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i j x, x ∈ K i → x ∈ overlap i j →
        H i (t,x) = frame i j x * H j (t,rechart i j x) * frameInv i j x) ∧
      (∀ i j x, x ∈ K i → x ∈ overlap i j →
        smoothGauge i x = frame i j x * smoothGauge j (rechart i j x) * frameInv i j x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i z, z ∈ Z i →
        Commute (firstLine i) (H i (t,z)) ∧
        ∀ v : V, H i (t,z) (EuclideanSpace.single (0 : Fin 2) (v 0)) =
          EuclideanSpace.single (0 : Fin 2) ((H i (t,z)) v 0)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i x, x ∈ F i → H i (t,x) = c i) ∧
      (∀ i x, SU (smoothGauge i x)) ∧
      ∃ (matrix : Op →L[ℝ] Mat) (axisPhase : I → E2 → Circle),
        (∀ f i j, matrix f i j = f (b j) i) ∧
        matrix 1 = 1 ∧ (∀ f g : Op, matrix (f * g) = matrix f * matrix g) ∧
        let g := fun i x => matrix (smoothGauge i x)
        let h := fun i x => (g i x)ᴴ
        (∀ i, ContDiffOn ℝ ∞ (g i) (U i) ∧ ContDiffOn ℝ ∞ (h i) (U i) ∧
          ∀ x ∈ U i, g i x * h i x = 1 ∧ h i x * g i x = 1 ∧ (g i x).det = 1) ∧
        (∀ i j x, x ∈ K i → x ∈ overlap i j →
          g i x = matrix (frame i j x) * g j (rechart i j x) * matrix (frameInv i j x)) ∧
        (∀ i x, x ∈ F i → g i x = matrix (c i)) ∧
        (∀ i, ContDiffOn ℝ ∞ (fun z => (axisPhase i z : ℂ)) (Oaxis i) ∧
          (∀ z ∈ Oaxis i,
            (axisPhase i z : ℂ) = g i (axisEmbed i z) 0 0 ∧
            g i (axisEmbed i z) = Matrix.diagonal ![(axisPhase i z : ℂ), (axisPhase i z : ℂ)⁻¹]) ∧
          (∀ z ∈ Oaxis i, ∀ w : E2, fderiv ℝ (fun y => (axisPhase i y : ℂ)) z w =
            fderiv ℝ (fun y => g i (axisEmbed i y) 0 0) z w) ∧
          ∀ z ∈ Oaxis i, axisEmbed i z ∈ F i → (axisPhase i z : ℂ) = matrix (c i) 0 0) ∧
        let gauge4 := g
        let inverse4 := h
        let gauge2 := axisPhase
        ∃ form : RelativeRankForm,
        (
            let E4 := EuclideanSpace ℝ (Fin 4);
            let K := Matrix (Fin 2) (Fin 2) ℂ;
            let OneForm := Fin 4 → E4 → K;
            let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4);
            let d := fun (i : Fin 4) (f : E4 → K) (x : E4) => fderiv ℝ f x (b i);
            let dc := fun (i : Fin 4) (f : E4 → ℂ) (x : E4) => fderiv ℝ f x (b i);
            let da := fun (A : OneForm) (i j : Fin 4) (x : E4) => d i (A j) x - d j (A i) x;
            let F := fun (A : OneForm) (i j : Fin 4) (x : E4) =>
              da A i j x + A i x * A j x - A j x * A i x;
            let cyc := fun (C : OneForm) (Q : Fin 4 → Fin 4 → E4 → K) (i j k : Fin 4) (x : E4) =>
              C i x * Q j k x + C j x * Q k i x + C k x * Q i j x;
            let sq := fun (A : OneForm) (i j : Fin 4) (x : E4) =>
              A i x * A j x - A j x * A i x;
            let CS := fun (A : OneForm) (i j k : Fin 4) (x : E4) =>
              Matrix.trace (cyc A (da A) i j k x + (2 / 3 : ℂ) • cyc A (sq A) i j k x);
            let a := fun (A B : OneForm) (i : Fin 4) (x : E4) => A i x - B i x;
            let Da := fun (A B : OneForm) (i j : Fin 4) (x : E4) =>
              da (a A B) i j x + B i x * a A B j x - a A B j x * B i x
                - B j x * a A B i x + a A B i x * B j x;
            let T := fun (A B : OneForm) (i j k : Fin 4) (x : E4) =>
              Matrix.trace (2 • cyc (a A B) (F B) i j k x +
                cyc (a A B) (Da A B) i j k x + (2 / 3 : ℂ) • cyc (a A B) (sq (a A B)) i j k x);
            let Q := fun (A B : OneForm) (i j : Fin 4) (x : E4) =>
              Matrix.trace (B i x * a A B j x - B j x * a A B i x);
            let dQ := fun (A B : OneForm) (i j k : Fin 4) (x : E4) =>
              dc i (Q A B j k) x - dc j (Q A B i k) x + dc k (Q A B i j) x;
            let dT := fun (A B : OneForm) (x : E4) =>
              dc 0 (T A B 1 2 3) x - dc 1 (T A B 0 2 3) x + dc 2 (T A B 0 1 3) x - dc 3 (T A B 0 1 2) x;
            let wedge := fun (A : OneForm) (x : E4) => (2 : ℂ) * Matrix.trace
              (F A 0 1 x * F A 2 3 x - F A 0 2 x * F A 1 3 x + F A 0 3 x * F A 1 2 x);
            let E3 := EuclideanSpace ℝ (Fin 3);
            let e := fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : E3);
            let normChar := fun z : ℂ => z.re / (8 * Real.pi ^ 2);
            let density := fun (A B : OneForm) (x : E4) => normChar (wedge A x - wedge B x);
              (∀ (A B : OneForm) (x : E4) (i j k : Fin 4), form A B x ![b i, b j, b k] = T A B i j k x) ∧
              ∀ (c : I) (V : Set E4) (q : E4 → E4) (A B Acommon Bcommon : OneForm) (χ η : E4 → ℝ),
                let O := U c
                let g := gauge4 c
                let h := inverse4 c
                IsOpen V → MapsTo q O V → ContDiffOn ℝ ∞ q O →
                (∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V) →
                (∀ i : Fin 4, ContDiffOn ℝ ∞ (Acommon i) V ∧ ContDiffOn ℝ ∞ (Bcommon i) V) →
                ContDiffOn ℝ ∞ χ V → ContDiffOn ℝ ∞ η V →
                let pull := fun (C : OneForm) (i : Fin 4) (x : E4) =>
                  ∑ j : Fin 4, (fderiv ℝ q x (b i)) j • C j (q x);
                let transform := fun (C : OneForm) (i : Fin 4) (x : E4) =>
                  g x * pull C i x * h x - d i g x * h x;
                let patch := fun (C D : OneForm) i x => (1 - χ x) • C i x + χ x • D i x;
                let patchSrc := fun (C D : OneForm) i x =>
                  (1 - χ (q x)) • transform C i x + χ (q x) • transform D i x;
                let A₀ := patch A Acommon;
                let B₀ := patch B Bcommon;
                let A' := patchSrc A Acommon;
                let B' := patchSrc B Bcommon;
                (∀ (C D : OneForm), patchSrc C D = transform (patch C D)) ∧
                (∀ x, χ (q x) = 1 → ∀ i, A' i x = transform Acommon i x ∧ B' i x = transform Bcommon i x) ∧
                (∀ x, χ (q x) = 0 → ∀ i, A' i x = transform A i x ∧ B' i x = transform B i x) ∧
                (∀ x ∈ O, density A' B' x = (LinearMap.det (fderiv ℝ q x).toLinearMap) * density A₀ B₀ (q x)) ∧
                (∀ x ∈ O, ∀ v : Fin 3 → E4,
                  η (q x) * normChar (form A' B' x v) =
                    η (q x) * normChar (form A₀ B₀ (q x) (fun i => fderiv ℝ q x (v i)))) ∧
                (∀ (D : Set E4) (sign : ℝ), MeasurableSet D → D ⊆ O → InjOn q D →
                  (sign = 1 ∨ sign = -1) →
                  (∀ x ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ q x).toLinearMap) →
                  (∫ x in D, η (q x) * density A' B' x) =
                    sign * (∫ y in q '' D, η y * density A₀ B₀ y)) ∧
                ∀ (U W : Set E3) (src dst : E3 → E4) (ψ : E3 → E3),
                  IsOpen U → IsOpen W → MapsTo src U O → MapsTo dst W V → MapsTo ψ U W →
                  ContDiffOn ℝ ∞ src U → ContDiffOn ℝ ∞ dst W → ContDiffOn ℝ ∞ ψ U →
                  EqOn (q ∘ src) (dst ∘ ψ) U →
                  let left := fun z : E3 => η (q (src z)) *
                    normChar (form A' B' (src z) (fun i => fderiv ℝ src z (e i)));
                  let right := fun z : E3 => η (dst z) *
                    normChar (form A₀ B₀ (dst z) (fun i => fderiv ℝ dst z (e i)));
                  (∀ z ∈ U, left z = LinearMap.det (fderiv ℝ ψ z).toLinearMap * right (ψ z)) ∧
                  ∀ (D : Set E3) (sign : ℝ), MeasurableSet D → D ⊆ U → InjOn ψ D →
                    (sign = 1 ∨ sign = -1) →
                    (∀ z ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ ψ z).toLinearMap) →
                    (∫ z in D, left z) = sign * (∫ y in ψ '' D, right y)
        ) ∧ (
            let E2 := EuclideanSpace ℝ (Fin 2)
            let OneForm := Fin 2 → E2 → ℂ
            let e := fun i : Fin 2 => (EuclideanSpace.single i (1 : ℝ) : E2)
            let d := fun (i : Fin 2) (f : E2 → ℂ) (x : E2) => fderiv ℝ f x (e i)
            let curv := fun (A : OneForm) (x : E2) => d 0 (A 1) x - d 1 (A 0) x
            let firstChern := fun z : ℂ => (Complex.I * z).re / (2 * Real.pi)
            let E1 := EuclideanSpace ℝ (Fin 1)
            let b := fun i : Fin 1 => (EuclideanSpace.single i (1 : ℝ) : E1)
            let density := fun (A B : OneForm) (x : E2) => firstChern (curv A x - curv B x)
            let rel := fun (A B : OneForm) (x : E2) (v : E2) =>
              firstChern (∑ i : Fin 2, (v i) • (A i x - B i x))
            ∀ (c : I) (V : Set E2) (q : E2 → E2) (A B Acommon Bcommon : OneForm) (χ η : E2 → ℝ),
              let O := Oaxis c
              let g := gauge2 c
              IsOpen V → MapsTo q O V → ContDiffOn ℝ ∞ q O →
              (∀ i : Fin 2, ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V) →
              (∀ i : Fin 2, ContDiffOn ℝ ∞ (Acommon i) V ∧ ContDiffOn ℝ ∞ (Bcommon i) V) →
              ContDiffOn ℝ ∞ χ V → ContDiffOn ℝ ∞ η V →
              let pull := fun (C : OneForm) (i : Fin 2) (x : E2) =>
                ∑ j : Fin 2, (fderiv ℝ q x (e i)) j • C j (q x)
              let transform := fun (C : OneForm) (i : Fin 2) (x : E2) =>
                (g x : ℂ) * pull C i x * (g x : ℂ)⁻¹ -
                  d i (fun y => (g y : ℂ)) x * (g x : ℂ)⁻¹
              let patch := fun (C D : OneForm) i x => (1 - χ x) • C i x + χ x • D i x
              let patchSrc := fun (C D : OneForm) i x =>
                (1 - χ (q x)) • transform C i x + χ (q x) • transform D i x
              let A₀ := patch A Acommon
              let B₀ := patch B Bcommon
              let A' := patchSrc A Acommon
              let B' := patchSrc B Bcommon
              (∀ (C D : OneForm), patchSrc C D = transform (patch C D)) ∧
              (∀ x, χ (q x) = 1 → ∀ i, A' i x = transform Acommon i x ∧ B' i x = transform Bcommon i x) ∧
              (∀ x, χ (q x) = 0 → ∀ i, A' i x = transform A i x ∧ B' i x = transform B i x) ∧
              (∀ x ∈ O, density A' B' x = LinearMap.det (fderiv ℝ q x).toLinearMap * density A₀ B₀ (q x)) ∧
              (∀ x ∈ O, ∀ v : E2,
                η (q x) * rel A' B' x v = η (q x) * rel A₀ B₀ (q x) (fderiv ℝ q x v)) ∧
              (∀ (D : Set E2) (sign : ℝ), MeasurableSet D → D ⊆ O → InjOn q D →
                (sign = 1 ∨ sign = -1) →
                (∀ x ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ q x).toLinearMap) →
                (∫ x in D, η (q x) * density A' B' x) =
                  sign * (∫ y in q '' D, η y * density A₀ B₀ y)) ∧
              ∀ (U W : Set E1) (src dst : E1 → E2) (ψ : E1 → E1),
                IsOpen U → IsOpen W → MapsTo src U O → MapsTo dst W V → MapsTo ψ U W →
                ContDiffOn ℝ ∞ src U → ContDiffOn ℝ ∞ dst W → ContDiffOn ℝ ∞ ψ U →
                EqOn (q ∘ src) (dst ∘ ψ) U →
                let left := fun z : E1 => η (q (src z)) * rel A' B' (src z) (fderiv ℝ src z (b 0))
                let right := fun z : E1 => η (dst z) * rel A₀ B₀ (dst z) (fderiv ℝ dst z (b 0))
                (∀ z ∈ U, left z = LinearMap.det (fderiv ℝ ψ z).toLinearMap * right (ψ z)) ∧
                ∀ (D : Set E1) (sign : ℝ), MeasurableSet D → D ⊆ U → InjOn ψ D →
                  (sign = 1 ∨ sign = -1) →
                  (∀ z ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ ψ z).toLinearMap) →
                  (∫ z in D, left z) = sign * (∫ y in ψ '' D, right y)
        ) ∧
        (∀ (c : I) (O : Set E), IsOpen O → O ⊆ K c →
          ActualRankTwoPartitionBoundary I O (weight c)) ∧
        (∀ c : I,
          ActualOrderedLinePartitionBoundary I (Oaxis c) (fun j => weight c j ∘ axisEmbed c)) ∧
        (∀ (ι : Type) [Fintype ι] (nParts nFaces : ℕ)
          (left right : Fin nFaces → Fin nParts) (part : ι → Fin nParts)
          (T₃ T₁ : Fin nFaces → ℝ) (k m : ι → ℤ)
          (kb kr mb mr : Fin nParts → ℤ)
          (cells₄ paired₄ outside₄ cells₂ paired₂ outside₂ : Fin nParts → ℕ)
          (chart₄ : ∀ p, Fin (cells₄ p) → I) (chart₂ : ∀ p, Fin (cells₂ p) → I)
          (O₄ : ∀ p, Fin (cells₄ p) → Set E)
          (bulk₄ : ∀ p, Fin (cells₄ p) → ℝ) (bulk₂ : ∀ p, Fin (cells₂ p) → ℝ)
          (face₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → ℝ)
          (face₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → ℝ),
          (∀ p c, IsOpen (O₄ p c) ∧ O₄ p c ⊆ K (chart₄ p c) ∧
            ActualRankTwoBoxRead (O₄ p c) (bulk₄ p c) (face₄ p c)) →
          (∀ p c, ActualOrderedLineBoxRead (Oaxis (chart₂ p c)) (bulk₂ p c) (face₂ p c)) →
          OrientedPartFaceRead cells₄ paired₄ outside₄ left right part T₃ k face₄ →
          OrientedPartFaceRead cells₂ paired₂ outside₂ left right part T₁ m face₂ →
          (∀ p, (kb p : ℝ) - (kr p : ℝ) = ∑ c, bulk₄ p c) →
          (∀ p, (mb p : ℝ) - (mr p : ℝ) = ∑ c, bulk₂ p c) →
          (∀ p, (kb p : ℝ) - (kr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (k b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₃ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₃ f)) ∧
          (∀ p, (mb p : ℝ) - (mr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (m b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₁ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₁ f))) ∧
        (∀ (ι : Type) [Fintype ι] (nParts nFaces : ℕ)
          (left right : Fin nFaces → Fin nParts) (part : ι → Fin nParts)
          (T₃ T₁ : Fin nFaces → ℝ) (k m : ι → ℤ)
          (kb kr mb mr : Fin nParts → ℤ)
          (cells₄ paired₄ outside₄ cells₂ paired₂ outside₂ : Fin nParts → ℕ)
          (chart₄ : ∀ p, Fin (cells₄ p) → I) (chart₂ : ∀ p, Fin (cells₂ p) → I)
          (O₄ : ∀ p, Fin (cells₄ p) → Set E)
          (bulk₄ : ∀ p, Fin (cells₄ p) → ℝ) (bulk₂ : ∀ p, Fin (cells₂ p) → ℝ)
          (face₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → ℝ)
          (face₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → ℝ)
          (marked₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → Prop)
          (marked₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → Prop),
          (∀ p c, IsOpen (O₄ p c) ∧ O₄ p c ⊆ K (chart₄ p c) ∧
            ActualRankTwoBoxReadWithOuterAgreement (O₄ p c) (bulk₄ p c) (face₄ p c) (marked₄ p c)) →
          (∀ p c, ActualOrderedLineBoxReadWithOuterAgreement (Oaxis (chart₂ p c)) (bulk₂ p c) (face₂ p c) (marked₂ p c)) →
          OrientedPartFaceReadWithOuterMarks cells₄ paired₄ outside₄ left right part T₃ k face₄ marked₄ →
          OrientedPartFaceReadWithOuterMarks cells₂ paired₂ outside₂ left right part T₁ m face₂ marked₂ →
          (∀ p, (kb p : ℝ) - (kr p : ℝ) = ∑ c, bulk₄ p c) →
          (∀ p, (mb p : ℝ) - (mr p : ℝ) = ∑ c, bulk₂ p c) →
          (∀ p, (kb p : ℝ) - (kr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (k b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₃ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₃ f)) ∧
          (∀ p, (mb p : ℝ) - (mr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (m b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₁ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₁ f))) ∧
        (∀ (ι : Type) [Fintype ι] (nParts nFaces : ℕ)
          (left right : Fin nFaces → Fin nParts) (part : ι → Fin nParts)
          (T₃ T₁ : Fin nFaces → ℝ) (k m : ι → ℤ)
          (kb kr mb mr : Fin nParts → ℤ)
          (cells₄ paired₄ outside₄ cells₂ paired₂ outside₂ : Fin nParts → ℕ)
          (lo₄ hi₄ : ∀ p, Fin (cells₄ p) → Fin 4 → ℝ)
          (lo₂ hi₂ : ∀ p, Fin (cells₂ p) → Fin 2 → ℝ)
          (chart₄ : ∀ p, Fin (cells₄ p) → I) (chart₂ : ∀ p, Fin (cells₂ p) → I)
          (O₄ : ∀ p, Fin (cells₄ p) → Set E)
          (bulk₄ : ∀ p, Fin (cells₄ p) → ℝ) (bulk₂ : ∀ p, Fin (cells₂ p) → ℝ)
          (face₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → ℝ)
          (face₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → ℝ)
          (marked₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → Prop)
          (marked₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → Prop)
          (domain₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → Set (Fin 3 → ℝ))
          (domain₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → Set (Fin 1 → ℝ))
          (trace₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → (Fin 3 → ℝ) → ℝ)
          (trace₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → (Fin 1 → ℝ) → ℝ),
          let P₄ := fun p (x y : Fin (cells₄ p) × Fin 4 × Bool) =>
            ActualRegularRechartedFace U gauge4 inverse4 form fromChart rechart
              (chart₄ p x.1) (chart₄ p y.1)
              (boxFacePoint (lo₄ p x.1) (hi₄ p x.1) x.2.1 x.2.2)
              (boxFacePoint (lo₄ p y.1) (hi₄ p y.1) y.2.1 y.2.2)
              (domain₄ p x.1 x.2.1 x.2.2) (domain₄ p y.1 y.2.1 y.2.2)
              (signedRead trace₄ p x) (signedRead trace₄ p y)
          let P₂ := fun p (x y : Fin (cells₂ p) × Fin 2 × Bool) =>
            ActualAxisRechartedFace Oaxis axisEmbed gauge2 fromChart rechart
              (chart₂ p x.1) (chart₂ p y.1)
              (boxFacePoint (lo₂ p x.1) (hi₂ p x.1) x.2.1 x.2.2)
              (boxFacePoint (lo₂ p y.1) (hi₂ p y.1) y.2.1 y.2.2)
              (domain₂ p x.1 x.2.1 x.2.2) (domain₂ p y.1 y.2.1 y.2.2)
              (signedRead trace₂ p x) (signedRead trace₂ p y)
          (∀ p c, IsOpen (O₄ p c) ∧ O₄ p c ⊆ K (chart₄ p c) ∧
            ActualLocatedRankTwoBoxReadWithTrace (O₄ p c) (bulk₄ p c) (face₄ p c) (marked₄ p c)
              (domain₄ p c) (trace₄ p c) (lo₄ p c) (hi₄ p c)) →
          (∀ p c, ActualLocatedOrderedLineBoxReadWithTrace (Oaxis (chart₂ p c)) (bulk₂ p c) (face₂ p c)
              (marked₂ p c) (domain₂ p c) (trace₂ p c) (lo₂ p c) (hi₂ p c)) →
          PhysicalReparametrizedPartFaces cells₄ paired₄ outside₄ left right part T₃ k face₄ marked₄ P₄ →
          PhysicalReparametrizedPartFaces cells₂ paired₂ outside₂ left right part T₁ m face₂ marked₂ P₂ →
          (∀ p, (kb p : ℝ) - (kr p : ℝ) = ∑ c, bulk₄ p c) →
          (∀ p, (mb p : ℝ) - (mr p : ℝ) = ∑ c, bulk₂ p c) →
          (∀ p, (kb p : ℝ) - (kr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (k b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₃ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₃ f)) ∧
          (∀ p, (mb p : ℝ) - (mr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (m b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₁ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₁ f))) ∧
        (∀ (knot : Representative) (disk : ImmersedDisk knot)
          (G : Completion.Geometry disk) (Ωb Ωr : SurfaceCurvature G)
          (ι : Type) [Fintype ι] (nParts nFaces : ℕ)
          (left right : Fin nFaces → Fin nParts) (part : ι → Fin nParts)
          (T₃ T₁ : Fin nFaces → ℝ) (k m : ι → ℤ)
          (kb kr mb mr : Fin nParts → ℤ)
          (cells₄ paired₄ outside₄ cells₂ paired₂ outside₂ : Fin nParts → ℕ)
          (lo₄ hi₄ : ∀ p, Fin (cells₄ p) → Fin 4 → ℝ)
          (lo₂ hi₂ : ∀ p, Fin (cells₂ p) → Fin 2 → ℝ)
          (chart₄ : ∀ p, Fin (cells₄ p) → I) (chart₂ : ∀ p, Fin (cells₂ p) → I)
          (O₄ : ∀ p, Fin (cells₄ p) → Set E)
          (bulk₄ : ∀ p, Fin (cells₄ p) → ℝ) (bulk₂ : ∀ p, Fin (cells₂ p) → ℝ)
          (face₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → ℝ)
          (face₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → ℝ)
          (marked₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → Prop)
          (marked₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → Prop)
          (domain₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → Set (Fin 3 → ℝ))
          (domain₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → Set (Fin 1 → ℝ))
          (trace₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → (Fin 3 → ℝ) → ℝ)
          (trace₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → (Fin 1 → ℝ) → ℝ)
          (toW : PuncturedSource disk → M) (Waxis : Fin nParts → Set (PuncturedSource disk))
          (capAxis : Fin nParts → ℝ) (canA canB : AxisForm)
          (axisQ : ∀ p, Fin (cells₂ p) → Plane 2 → Plane 2)
          (axisV : ∀ p, Fin (cells₂ p) → Set (Plane 2)),
          let P₄ := fun p (x y : Fin (cells₄ p) × Fin 4 × Bool) =>
            ActualRegularRechartedFace U gauge4 inverse4 form fromChart rechart
              (chart₄ p x.1) (chart₄ p y.1)
              (boxFacePoint (lo₄ p x.1) (hi₄ p x.1) x.2.1 x.2.2)
              (boxFacePoint (lo₄ p y.1) (hi₄ p y.1) y.2.1 y.2.2)
              (domain₄ p x.1 x.2.1 x.2.2) (domain₄ p y.1 y.2.1 y.2.2)
              (signedRead trace₄ p x) (signedRead trace₄ p y)
          let P₂ := fun p (x y : Fin (cells₂ p) × Fin 2 × Bool) =>
            ActualAxisRechartedFace Oaxis axisEmbed gauge2 fromChart rechart
              (chart₂ p x.1) (chart₂ p y.1)
              (boxFacePoint (lo₂ p x.1) (hi₂ p x.1) x.2.1 x.2.2)
              (boxFacePoint (lo₂ p y.1) (hi₂ p y.1) y.2.1 y.2.2)
              (domain₂ p x.1 x.2.1 x.2.2) (domain₂ p y.1 y.2.1 y.2.2)
              (signedRead trace₂ p x) (signedRead trace₂ p y)
          SurfaceIntegrability G Ωb → SurfaceIntegrability G Ωr →
          (∀ x : PuncturedSource disk, cAxis canA (x : Plane 2) = -monopoleDensity G Ωb x / 2) →
          (∀ x : PuncturedSource disk, cAxis canB (x : Plane 2) = -monopoleDensity G Ωr x / 2) →
          (∀ p c, IsOpen (O₄ p c) ∧ O₄ p c ⊆ K (chart₄ p c) ∧
            ActualLocatedRankTwoBoxReadWithTrace (O₄ p c) (bulk₄ p c) (face₄ p c) (marked₄ p c)
              (domain₄ p c) (trace₄ p c) (lo₄ p c) (hi₄ p c)) →
          (∀ p c, IsOpen (axisV p c) ∧ MapsTo (axisQ p c) (Oaxis (chart₂ p c)) (axisV p c) ∧
            ContDiffOn ℝ ∞ (axisQ p c) (Oaxis (chart₂ p c)) ∧
            (∀ i, ContDiffOn ℝ ∞ (canA i) (axisV p c) ∧ ContDiffOn ℝ ∞ (canB i) (axisV p c)) ∧
            InjOn (axisQ p c) (pack '' Icc (lo₂ p c) (hi₂ p c)) ∧
            (∀ z ∈ pack '' Icc (lo₂ p c) (hi₂ p c), 0 ≤ (fderiv ℝ (axisQ p c) z).toLinearMap.det) ∧
            axisCell (axisQ p c) (lo₂ p c) (hi₂ p c) ⊆ PuncturedSource disk ∧
            (∀ z ∈ pack '' Icc (lo₂ p c) (hi₂ p c), ∃ hz : axisQ p c z ∈ PuncturedSource disk,
              fromChart (chart₂ p c) (axisEmbed (chart₂ p c) z) = toW ⟨axisQ p c z, hz⟩) ∧
            ActualLocatedAxisBulkWithPair (Oaxis (chart₂ p c)) (bulk₂ p c) (face₂ p c)
              (marked₂ p c) (domain₂ p c) (trace₂ p c) (lo₂ p c) (hi₂ p c)
              (localAxisConnection (axisQ p c) (gauge2 (chart₂ p c)) canA)
              (localAxisConnection (axisQ p c) (gauge2 (chart₂ p c)) canB)) →
          PhysicalReparametrizedPartFaces cells₄ paired₄ outside₄ left right part T₃ k face₄ marked₄ P₄ →
          PhysicalReparametrizedPartFaces cells₂ paired₂ outside₂ left right part T₁ m face₂ marked₂ P₂ →
          (∀ p, (kb p : ℝ) - (kr p : ℝ) = ∑ c, bulk₄ p c) →
          (∀ p, Waxis p = ⋃ c, sourceCell disk (axisQ p c) (lo₂ p c) (hi₂ p c)) →
          (∀ p, Pairwise (AEDisjoint (properSourceAreaMeasure disk) on
            (fun c => sourceCell disk (axisQ p c) (lo₂ p c) (hi₂ p c)))) →
          (∀ p, (mb p : ℝ) = capAxis p + ∫ x in Waxis p, -monopoleDensity G Ωb x / 2
            ∂properSourceAreaMeasure disk) →
          (∀ p, (mr p : ℝ) = capAxis p + ∫ x in Waxis p, -monopoleDensity G Ωr x / 2
            ∂properSourceAreaMeasure disk) →
          (∀ p c, Measure.map (axisQ p c)
              ((volume.restrict (pack '' Icc (lo₂ p c) (hi₂ p c))).withDensity
                (fun z => ENNReal.ofReal |(fderiv ℝ (axisQ p c) z).toLinearMap.det|)) =
            Measure.map (Subtype.val : PuncturedSource disk → Plane 2)
              ((properSourceAreaMeasure disk).restrict (sourceCell disk (axisQ p c) (lo₂ p c) (hi₂ p c)))) ∧
          (
          (∀ p, (kb p : ℝ) - (kr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (k b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₃ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₃ f)) ∧
          (∀ p, (mb p : ℝ) - (mr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (m b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₁ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₁ f))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
theorem the_same_original_proper_source_axis_boxes_supply_their_actual_physical_bulk :
    ExpectedWholeB2742.{u} := by
  delta ExpectedWholeB2742
  intro E E2 A V Op Mat b toOp twoDet SU M _ _ _ _ _ I _ physicalCore physicalCover fromChart
    hCoreCompact hCoverOpen hCover K U Z F retract log cartan χ η overlap rechart changeFrame
    radius ε original c firstLine frame frameInv Oaxis axisEmbed hAxis
    hFrom hFromCore hIntoOverlap hPhysicalRead
    hSets hInputs hRetAxis hRetInto hRange hEtaZero hEtaLog hIdem hAxisLog
    hOverlap hRead hCocycle hAxisTransport hOuterTransport hε hεRadius hRadius
    hFirst hCartComm hSUc hOriginal hFrame
  obtain ⟨ρ, localSmooth, smooth, hSubordinate, hWeightSupport, hWeightSum, hWeightOverlap,
    hWeightDeriv, hLocalSmooth, hSmoothFormula, hSmooth, hApproximation,
    hSmoothGauge, hHomotopy, hEndpoints, hHomotopySU, hHomotopyOverlap, hGaugeOverlap,
    hHomotopyLine, hHomotopyOuter, hGaugeSU, matrix, axisPhase, hMatrix, hMatrixOne, hMatrixMul,
    hMatrixGauge, hMatrixOverlap, hMatrixOuter, hAxisPhase, form, hPatch4, hPatch2, hBox4, hBox2,
    hStokes, hStokesOuter, hStokesSigned⟩ :=
    the_same_original_atlas_boxes_supply_their_actual_signed_reparametrized_faces.{u}
      M I physicalCore physicalCover fromChart hCoreCompact hCoverOpen hCover
      K U Z F retract log cartan χ η overlap rechart changeFrame
      radius ε original c firstLine frame frameInv Oaxis axisEmbed hAxis
      hFrom hFromCore hIntoOverlap hPhysicalRead
      hSets hInputs hRetAxis hRetInto hRange hEtaZero hEtaLog hIdem hAxisLog
      hOverlap hRead hCocycle hAxisTransport hOuterTransport hε hεRadius hRadius
      hFirst hCartComm hSUc hOriginal hFrame
  refine ⟨ρ, localSmooth, smooth, hSubordinate, hWeightSupport, hWeightSum, hWeightOverlap,
    hWeightDeriv, hLocalSmooth, hSmoothFormula, hSmooth, hApproximation,
    hSmoothGauge, hHomotopy, hEndpoints, hHomotopySU, hHomotopyOverlap, hGaugeOverlap,
    hHomotopyLine, hHomotopyOuter, hGaugeSU, matrix, axisPhase, hMatrix, hMatrixOne, hMatrixMul,
    hMatrixGauge, hMatrixOverlap, hMatrixOuter, hAxisPhase, form, hPatch4, hPatch2,
    hBox4, hBox2, hStokes, hStokesOuter, hStokesSigned, ?_⟩
  intro knot disk G Ωb Ωr ι _ nParts nFaces left right part T₃ T₁ k m kb kr mb mr
    cells₄ paired₄ outside₄ cells₂ paired₂ outside₂ lo₄ hi₄ lo₂ hi₂
    chart₄ chart₂ O₄ bulk₄ bulk₂ face₄ face₂ marked₄ marked₂ domain₄ domain₂ trace₄ trace₂
    toW Waxis capAxis canA canB axisQ axisV P₄ P₂
    hΩb hΩr hCanonicalBefore hCanonicalResidual hRankTwo hAxisData hFaces4 hFaces2 hRankTwoBulk
    hUnionAxis hSeparateAxis hMb hMr
  have hAxisActual (p : Fin nParts) (cell : Fin (cells₂ p)) := by
    obtain ⟨hV, hMap, hq, hAB, hInj, hPos, hSheet, _hSamePhysicalW, hBox⟩ := hAxisData p cell
    exact same_original_axis_box_has_its_actual_restricted_source_bulk disk
      (hAxis (chart₂ p cell)).1 hV hMap hq hAB (hAxisPhase (chart₂ p cell)).1
      hInj hPos hSheet hBox
  have hAxisBulk p : (mb p : ℝ) - (mr p : ℝ) = ∑ cell, bulk₂ p cell :=
    same_capped_axis_bulk_sum G Ωb Ωr hΩb hΩr
      (fun cell => sourceCell disk (axisQ p cell) (lo₂ p cell) (hi₂ p cell))
      (hUnionAxis p) (fun cell => (hAxisActual p cell).2.1) (hSeparateAxis p)
      canA canB (bulk₂ p) hCanonicalBefore hCanonicalResidual
      (fun cell => (hAxisActual p cell).2.2.2) _ _ (capAxis p) (hMb p) (hMr p)
  refine ⟨fun p cell => (hAxisActual p cell).2.2.1, ?_⟩
  exact hStokesSigned ι nParts nFaces left right part T₃ T₁ k m kb kr mb mr
    cells₄ paired₄ outside₄ cells₂ paired₂ outside₂ lo₄ hi₄ lo₂ hi₂
    chart₄ chart₂ O₄ bulk₄ bulk₂ face₄ face₂ marked₄ marked₂ domain₄ domain₂ trace₄ trace₂
    hRankTwo (fun p cell => (hAxisActual p cell).1) hFaces4 hFaces2 hRankTwoBulk hAxisBulk

end KnotHolonomy.ProofExecution20261113.OriginalProperSourceAxisBoxesSupplyTheirActualPhysicalBulk
