import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFullAxisSobolev
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientRegionalH1L4Slabs

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct

universe u

open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement
open _root_.Topology
open scoped Matrix

private def recordBoundary (label : String) : Lean.Elab.Command.CommandElabM Unit := do
  let time ← IO.monoMsNow
  let err ← IO.getStderr
  err.putStrLn s!"B1005_BOUNDARY {label} {time}"
  err.flush

run_cmd recordBoundary "SOURCE_BEGIN"

private abbrev Time := ↥(Set.Ioi (1 : ℝ))
private abbrev timeVolume := (volume : Measure ℝ).comap (Subtype.val : Time → ℝ)
private instance timeVolumeSigmaFinite : SigmaFinite timeVolume :=
  SigmaFinite.of_map timeVolume measurable_subtype_coe.aemeasurable (by
    rw [map_comap_subtype_coe isOpen_Ioi.measurableSet]
    infer_instance)

private abbrev Boundary (K : Representative) (e : Bool) :=
  KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e)

private def positiveTime (t : Time) : Completion.PositiveTime :=
  ⟨t.val, lt_trans (by norm_num : (0 : ℝ) < 1) t.property⟩

private def cylinderInput {K : Representative} (e : Bool)
    (p : Boundary K e × Time) : UnitS3 × Completion.PositiveTime :=
  (p.1.val, positiveTime p.2)

private theorem cylinderInput_off {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (e : Bool) (p : Boundary K e × Time) :
    ASDGeometry.openEndMap (d := disk) e (cylinderInput e p) ∉
      Set.range (Completion.surfaceMap disk) := by
  cases e
  · change cylinderInput false p ∉ Completion.innerOpenEnd disk ⁻¹' Set.range (Completion.surfaceMap disk)
    rw [G.innerOpenEnd_surface_preimage]
    exact p.1.property
  · change cylinderInput true p ∉ Completion.outerOpenEnd disk ⁻¹' Set.range (Completion.surfaceMap disk)
    rw [G.outerOpenEnd_surface_preimage]
    exact p.1.property

private def cylinderPoint {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (e : Bool) (p : Boundary K e × Time) :
    ASDGeometry.Complement G :=
  ASDGeometry.endPoint G e (cylinderInput e p) (cylinderInput_off G e p)

private theorem cylinderPoint_isEmbedding {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (e : Bool) :
    IsEmbedding (cylinderPoint G e) := by
  have hTime : IsEmbedding positiveTime := by
    apply (IsEmbedding.of_comp_iff
      (g := (Subtype.val : Completion.PositiveTime → ℝ)) IsEmbedding.subtypeVal).mp
    exact IsEmbedding.subtypeVal
  have hInput : IsEmbedding (cylinderInput (K := K) e) :=
    IsEmbedding.subtypeVal.prodMap hTime
  have hEnd : IsEmbedding (ASDGeometry.openEndMap (d := disk) e) := by
    cases e
    · exact G.innerOpenEnd_openEmbedding.isEmbedding
    · exact G.outerOpenEnd_openEmbedding.isEmbedding
  exact IsEmbedding.subtypeVal.of_comp_iff.mp (hEnd.comp hInput)

private theorem cylinderPoint_range {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (e : Bool) (region : Set (ASDGeometry.Complement G))
    (hr : ∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) :
    Set.range (cylinderPoint G e) = region := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    exact (hr _).mpr ⟨cylinderInput e p, cylinderInput_off G e p, p.2.property, rfl⟩
  · intro hq
    obtain ⟨z, hz, ht, rfl⟩ := (hr _).mp hq
    let p : Boundary K e × Time := (ASDGeometry.endBoundaryPoint G e z hz, ⟨z.2.val, ht⟩)
    have hp : cylinderInput e p = z := Prod.ext rfl (Subtype.ext rfl)
    exact ⟨p, Subtype.ext (congrArg (ASDGeometry.openEndMap (d := disk) e) hp)⟩

private def cylinderHomeomorph {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (e : Bool) (region : Set (ASDGeometry.Complement G))
    (hr : ∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) :
    Boundary K e × Time ≃ₜ region :=
  (cylinderPoint_isEmbedding G e).toHomeomorph.trans
    (Homeomorph.setCongr (cylinderPoint_range G e region hr))

private theorem cylinderHomeomorph_point {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (e : Bool) (region : Set (ASDGeometry.Complement G))
    (hr : ∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q)
    (p : Boundary K e × Time) :
    (cylinderHomeomorph G e region hr p).val = cylinderPoint G e p := rfl

run_cmd recordBoundary "ACTUAL_CYLINDER_HOMEOMORPHISM_END"

private theorem timeVolume_interval {a b : ℝ} (ha : 1 < a) :
    timeVolume ((Subtype.val : Time → ℝ) ⁻¹' Set.Icc a b) =
      (volume : Measure ℝ) (Set.Icc a b) := by
  rw [(MeasurableEmbedding.subtype_coe isOpen_Ioi.measurableSet).comap_apply]
  congr 1
  ext t
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro ht
    exact ⟨⟨t, ha.trans_le ht.1⟩, ht, rfl⟩

private theorem shell_volume {X : Type u} {E : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (m : Measure X) (base : Measure E) [SFinite base]
    (region : Set X) (ho : IsOpen region) (read : X → ℝ)
    (cyl : E × Time ≃ₜ region)
    (hread : ∀ p, read (cyl p).val = p.2.val)
    (hmap : Measure.map (fun p => (cyl p).val) (base.prod timeVolume) = m.restrict region)
    {a b : ℝ} (ha : 1 < a) :
    m {q | q ∈ region ∧ read q ∈ Set.Icc a b} =
      base Set.univ * (volume : Measure ℝ) (Set.Icc a b) := by
  let I := (Subtype.val : Time → ℝ) ⁻¹' Set.Icc a b
  let C : Set (E × Time) := Set.univ ×ˢ I
  let f := fun p => (cyl p).val
  have hf : MeasurableEmbedding f :=
    (MeasurableEmbedding.subtype_coe ho.measurableSet).comp cyl.toMeasurableEquiv.measurableEmbedding
  have hC : MeasurableSet C :=
    MeasurableSet.univ.prod (measurable_subtype_coe isClosed_Icc.measurableSet)
  have heq : f '' C = {q | q ∈ region ∧ read q ∈ Set.Icc a b} := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(cyl p).property, by rw [hread p]; exact hp.2⟩
    · intro hq
      obtain ⟨p, hp⟩ := cyl.surjective ⟨q,hq.1⟩
      have hpq : f p = q := congrArg Subtype.val hp
      have ht : p.2.val ∈ Set.Icc a b := by rw [← hread p, hp]; exact hq.2
      exact ⟨p, ⟨Set.mem_univ _, ht⟩, hpq⟩
  have hsub : f '' C ⊆ region := by
    rintro q ⟨p, hp, rfl⟩
    exact (cyl p).property
  rw [← heq, ← Set.inter_eq_left.mpr hsub, ← Measure.restrict_apply (hf.measurableSet_image' hC), ← hmap,
    hf.map_apply, Set.preimage_image_eq _ hf.injective]
  exact (Measure.prod_prod _ _).trans (congrArg (base Set.univ * ·) (timeVolume_interval ha))

run_cmd recordBoundary "EXACT_SHELL_PRODUCT_EVALUATION_END"

private def splitCoordinates : Model 4 ≃L[ℝ] R3 × ℝ :=
  (show Model 4 ≃ₗ[ℝ] R3 × ℝ from
    { toFun := fun v => (fun i => v i.castSucc, v (Fin.last 3))
      invFun := fun p => WithLp.toLp 2 (Fin.lastCases p.2 p.1)
      left_inv := by
        intro v
        apply PiLp.ext
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · change Fin.lastCases (v (Fin.last 3)) (fun i : Fin 3 => v i.castSucc)
              (Fin.last 3) = v (Fin.last 3)
          exact Fin.lastCases_last
        · change Fin.lastCases (v (Fin.last 3)) (fun i : Fin 3 => v i.castSucc)
              j.castSucc = v j.castSucc
          exact Fin.lastCases_castSucc j
      right_inv := by
        intro p
        apply Prod.ext
        · funext i
          change Fin.lastCases p.2 p.1 i.castSucc = p.1 i
          exact Fin.lastCases_castSucc i
        · change Fin.lastCases p.2 p.1 (Fin.last 3) = p.2
          exact Fin.lastCases_last
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

private theorem splitCoordinates_apply (v : Model 4) :
    splitCoordinates v = (fun i => v i.castSucc, v (Fin.last 3)) := rfl

private theorem splitCoordinates_preserves_volume :
    MeasurePreserving splitCoordinates
      (volume : Measure (Model 4)) ((volume : Measure R3).prod volume) := by
  have h := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure R3))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)).comp
      (PiLp.volume_preserving_ofLp (Fin 4)))
  convert h using 1
  funext v
  rw [splitCoordinates_apply]
  apply Prod.ext
  · funext i
    change v i.castSucc = v ((Fin.last 3).succAbove i)
    rw [Fin.succAbove_last]
  · rfl

private theorem splitCoordinates_spatial (i : Fin 3) :
    splitCoordinates (EuclideanSpace.basisFun (Fin 4) ℝ i.castSucc) = (Pi.single i 1, 0) := by
  rw [splitCoordinates_apply, EuclideanSpace.basisFun_apply]
  apply Prod.ext
  · funext j
    simp [EuclideanSpace.single, Pi.single_apply, Fin.castSucc_inj]
  · change (PiLp.single 2 i.castSucc (1 : ℝ) : Model 4) (Fin.last 3) = 0
    exact PiLp.single_eq_of_ne 2 (Fin.castSucc_ne_last i).symm _

private theorem splitCoordinates_time :
    splitCoordinates (EuclideanSpace.basisFun (Fin 4) ℝ (Fin.last 3)) = (0, 1) := by
  rw [splitCoordinates_apply, EuclideanSpace.basisFun_apply]
  apply Prod.ext
  · funext j
    change (PiLp.single 2 (Fin.last 3) (1 : ℝ) : Model 4) j.castSucc = 0
    exact PiLp.single_eq_of_ne 2 (Fin.castSucc_ne_last j) _
  · simp [EuclideanSpace.single]

private abbrev firstCoordinate : Model 4 →L[ℝ] R3 :=
  (ContinuousLinearMap.fst ℝ R3 ℝ).comp splitCoordinates.toContinuousLinearMap

private abbrev lastCoordinate : Model 4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ R3 ℝ).comp splitCoordinates.toContinuousLinearMap

private def chartProduct (K : Representative) (z₀ : Circle) : Set (R3 × ℝ) :=
  (complementCoordinateOpen K z₀ : Set R3) ×ˢ Set.Ioi 1

private theorem chartProduct_open (K : Representative) (z₀ : Circle) :
    IsOpen (chartProduct K z₀) := (complementCoordinateOpen K z₀).isOpen.prod isOpen_Ioi

private def chartSource (K : Representative) (z₀ : Circle) : TopologicalSpace.Opens (Model 4) :=
  ⟨splitCoordinates ⁻¹' chartProduct K z₀,
   (chartProduct_open K z₀).preimage splitCoordinates.continuous⟩

private def chartCylinder (K : Representative) (z₀ : Circle) :
    chartSource K z₀ ≃ₜ KnotHolonomy.Family.KnotComplement.Complement K × Time :=
  (splitCoordinates.toHomeomorph.subtype (fun _ => Iff.rfl)).trans
    ((Homeomorph.Set.prod _ _).trans
      (((complementCoordinateDiffeomorph K z₀).toHomeomorph).symm.prodCongr (Homeomorph.refl _)))

private abbrev boundaryCoordinate (K : Representative) (z₀ : Circle)
    (z : Model 4) (hz : z ∈ chartSource K z₀) :
    KnotHolonomy.Family.KnotComplement.Complement K :=
  (complementCoordinateDiffeomorph K z₀).symm ⟨(splitCoordinates z).1,hz.1⟩

private theorem chartCylinder_apply (K : Representative) (z₀ : Circle)
    (z : Model 4) (hz : z ∈ chartSource K z₀) :
    chartCylinder K z₀ ⟨z,hz⟩ =
      (boundaryCoordinate K z₀ z hz, ⟨(splitCoordinates z).2,hz.2⟩) := rfl

private def cylCoordinates (K : Representative) (z₀ : Circle) :
    (KnotHolonomy.Family.KnotComplement.Complement K × Time) → R3 × ℝ :=
  Prod.map (complementCoordinates K z₀) Subtype.val

private theorem cylCoordinates_chartCylinder (K : Representative) (z₀ : Circle)
    (z : Model 4) (hz : z ∈ chartSource K z₀) :
    cylCoordinates K z₀ (chartCylinder K z₀ ⟨z,hz⟩) = splitCoordinates z := by
  rw [chartCylinder_apply]
  apply Prod.ext
  · exact congrArg Subtype.val ((complementCoordinateDiffeomorph K z₀).apply_symm_apply
      (⟨(splitCoordinates z).1,hz.1⟩ : complementCoordinateOpen K z₀))
  · rfl

private theorem cylinder_coordinates_measure (K : Representative) (nu : ℝ) (z₀ : Circle)
    (hnu : 0 < nu) :
    Measure.map (cylCoordinates K z₀) ((patchedConeMeasure K nu).prod timeVolume) =
      (((volume : Measure R3).prod (volume : Measure ℝ)).withDensity
        (fun z => patchedConeCoordinateVolumeDensity K nu z₀ z.1)).restrict
        (Set.univ ×ˢ Set.Ioi 1) := by
  let : IsFiniteMeasure (patchedConeMeasure K nu) := patchedConeMeasure_isFinite K hnu
  have hbase := (complementCoordinates_contMDiff K z₀).continuous.measurable
  rw [cylCoordinates, ← Measure.map_prod_map _ _ hbase measurable_subtype_coe,
    patchedConeMeasure_map_coordinates, map_comap_subtype_coe isOpen_Ioi.measurableSet]
  rw [← Measure.restrict_univ (μ := (volume : Measure R3).withDensity
    (patchedConeCoordinateVolumeDensity K nu z₀)) , Measure.prod_restrict,
    prod_withDensity_left (patchedConeCoordinateVolumeDensity_measurable K nu z₀)]

run_cmd recordBoundary "ACTUAL_COORDINATE_PRODUCT_HAAR_END"

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

private def chartOfOpenSubsets {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (U : TopologicalSpace.Opens X) (V : TopologicalSpace.Opens Y) (h : U ≃ₜ V) (x₀ : U) :
    OpenPartialHomeomorph X Y :=
  let a := (U.openPartialHomeomorphSubtypeCoe ⟨x₀⟩).symm
  let b := h.toOpenPartialHomeomorph
  let c := V.openPartialHomeomorphSubtypeCoe ⟨h x₀⟩
  (a.trans' b rfl).trans' c rfl

private theorem chartOfOpenSubsets_source {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (U : TopologicalSpace.Opens X) (V : TopologicalSpace.Opens Y) (h : U ≃ₜ V) (x₀ : U) :
    (chartOfOpenSubsets U V h x₀).source = U := by
  simp [chartOfOpenSubsets]

private theorem chartOfOpenSubsets_target {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (U : TopologicalSpace.Opens X) (V : TopologicalSpace.Opens Y) (h : U ≃ₜ V) (x₀ : U) :
    (chartOfOpenSubsets U V h x₀).target = V := by
  simp [chartOfOpenSubsets]

private theorem chartOfOpenSubsets_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (U : TopologicalSpace.Opens X) (V : TopologicalSpace.Opens Y) (h : U ≃ₜ V) (x₀ : U)
    (x : X) (hx : x ∈ U) :
    chartOfOpenSubsets U V h x₀ x = (h ⟨x,hx⟩).val := by
  let a := U.openPartialHomeomorphSubtypeCoe ⟨x₀⟩
  have ha : a.symm x = ⟨x,hx⟩ :=
    a.left_inv (x := ⟨x,hx⟩) (by simp [a])
  change (h (a.symm x)).val = _
  rw [ha]
private def physicalChart {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (side : Bool) (z₀ : Circle)
    (region : Set (ASDGeometry.Complement G)) (ho : IsOpen region)
    (cyl : Boundary K side × Time ≃ₜ region) :
    OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G) :=
  let B := ASDGeometry.endKnot (K := K) side
  let pt : Boundary K side := Classical.choice (complement_nonempty B)
  let x₀ := (chartCylinder B z₀).symm (pt, ⟨2,by norm_num⟩)
  chartOfOpenSubsets (chartSource B z₀) ⟨region,ho⟩ ((chartCylinder B z₀).trans cyl) x₀

private theorem physicalChart_apply {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (side : Bool) (z₀ : Circle)
    (region : Set (ASDGeometry.Complement G)) (ho : IsOpen region)
    (cyl : Boundary K side × Time ≃ₜ region)
    (z : Model 4) (hz : z ∈ chartSource (ASDGeometry.endKnot (K := K) side) z₀) :
    physicalChart G side z₀ region ho cyl z =
      (cyl (chartCylinder (ASDGeometry.endKnot (K := K) side) z₀ ⟨z,hz⟩)).val :=
  by
    unfold physicalChart
    exact chartOfOpenSubsets_apply _ _ _ _ z hz

private theorem boundaryInclusion_invertible (B : Representative)
    (p : KnotHolonomy.Family.KnotComplement.Complement B) :
    (mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement B → UnitS3) p).IsInvertible := by
  classical
  let U := complementOpen B
  let inc : U → UnitS3 := Subtype.val
  let q : U := p
  let lift : UnitS3 → U := fun y => if hy : y ∈ U then ⟨y,hy⟩ else q
  have hNear : inc ∘ lift =ᶠ[𝓝 q.val] id := by
    filter_upwards [U.isOpen.mem_nhds q.property] with y hy
    change inc (if hy' : y ∈ U then ⟨y,hy'⟩ else q) = y
    have hyU : y ∈ U := hy
    rw [dite_eq_left hyU]
  have hL : ContMDiffAt (𝓡 3) (𝓡 3) ∞ lift q.val :=
    (ContMDiffAt.subtypeVal_comp_iff U lift q.val).mp
      (contMDiffAt_id.congr_of_eventuallyEq hNear)
  have hInc : MDifferentiableAt (𝓡 3) (𝓡 3) inc q :=
    ((contMDiff_subtype_val (I := 𝓡 3) (U := U)).contMDiffAt (x := q) :
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ inc q).mdifferentiableAt (by simp)
  have hLeft : lift ∘ inc = id := by
    funext y
    change (if hy : y.val ∈ U then ⟨y.val,hy⟩ else q) = y
    have hy : y.val ∈ U := y.property
    rw [dite_eq_left hy]
  have hComp := mfderiv_comp q (hL.mdifferentiableAt (by simp)) hInc
  rw [hLeft, mfderiv_id] at hComp
  have hInjective : Function.Injective (mfderiv (𝓡 3) (𝓡 3) inc q) := by
    intro v w heq
    have hv := congrArg (fun L => L v) hComp
    have hw := congrArg (fun L => L w) hComp
    change v = mfderiv (𝓡 3) (𝓡 3) lift q.val (mfderiv (𝓡 3) (𝓡 3) inc q v) at hv
    change w = mfderiv (𝓡 3) (𝓡 3) lift q.val (mfderiv (𝓡 3) (𝓡 3) inc q w) at hw
    exact hv.trans ((congrArg (fun t : Model 3 => mfderiv (𝓡 3) (𝓡 3) lift q.val t) heq).trans hw.symm)
  exact ⟨(LinearMap.linearEquivOfInjective (mfderiv (𝓡 3) (𝓡 3) inc q).toLinearMap
    hInjective rfl).toContinuousLinearEquiv, rfl⟩

private def endDirection (B : Representative) (z₀ : Circle) (z : Model 4)
    (hz : z ∈ chartSource B z₀) (v : Model 4) : Model 3 × ℝ :=
  (mfderiv (𝓡 3) (𝓡 3)
    (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement B → UnitS3)
    (boundaryCoordinate B z₀ z hz)
    (complementCoordinateFrame B z₀ (boundaryCoordinate B z₀ z hz) (firstCoordinate v)),
    lastCoordinate v)

private theorem rawCylinderLocal {K : Representative} (side : Bool) (z₀ : Circle)
    (z : Model 4) (hz : z ∈ chartSource (ASDGeometry.endKnot (K := K) side) z₀) :
    let B := ASDGeometry.endKnot (K := K) side
    ∃ l : Model 4 → UnitS3 × Completion.PositiveTime,
      (∀ w (hw : w ∈ chartSource B z₀), l w = cylinderInput side (chartCylinder B z₀ ⟨w,hw⟩)) ∧
      ContMDiffAt 𝓘(ℝ,Model 4) Completion.ambientEndModel ∞ l z ∧
      ∀ v : Model 4, mfderiv 𝓘(ℝ,Model 4) Completion.ambientEndModel l z v =
        endDirection B z₀ z hz v := by
  classical
  intro B
  let sp : Model 4 → complementCoordinateOpen B z₀ := fun w =>
    if hw : w ∈ chartSource B z₀ then ⟨firstCoordinate w,hw.1⟩ else ⟨firstCoordinate z,hz.1⟩
  let b : Model 4 → Boundary K side := (complementCoordinateDiffeomorph B z₀).symm ∘ sp
  let t : Model 4 → Completion.PositiveTime := fun w =>
    if hw : w ∈ chartSource B z₀ then positiveTime ⟨lastCoordinate w,hw.2⟩
      else positiveTime ⟨lastCoordinate z,hz.2⟩
  let l : Model 4 → UnitS3 × Completion.PositiveTime := fun w => ((b w).val,t w)
  have hNear : ∀ᶠ w in 𝓝 z, w ∈ chartSource B z₀ := (chartSource B z₀).isOpen.mem_nhds hz
  have hsEq : (Subtype.val ∘ sp : Model 4 → R3) =ᶠ[𝓝 z] firstCoordinate := by
    filter_upwards [hNear] with w hw
    change (if hw' : w ∈ chartSource B z₀ then (⟨firstCoordinate w,hw'.1⟩ : complementCoordinateOpen B z₀)
      else ⟨firstCoordinate z,hz.1⟩).val = firstCoordinate w
    rw [dite_eq_left hw]
  have hSEq : (complementCoordinates B z₀ ∘ b) =ᶠ[𝓝 z] firstCoordinate := by
    filter_upwards [hsEq] with w hw
    exact (congrArg Subtype.val ((complementCoordinateDiffeomorph B z₀).apply_symm_apply (sp w))).trans hw
  have hT : (Subtype.val ∘ t : Model 4 → ℝ) =ᶠ[𝓝 z] lastCoordinate := by
    filter_upwards [hNear] with w hw
    change (if hw' : w ∈ chartSource B z₀ then positiveTime ⟨lastCoordinate w,hw'.2⟩
      else positiveTime ⟨lastCoordinate z,hz.2⟩).val = lastCoordinate w
    rw [dite_eq_left hw]
    rfl
  have hs : ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,R3) ∞ sp z :=
    (ContMDiffAt.subtypeVal_comp_iff (complementCoordinateOpen B z₀) sp z).mp
      (firstCoordinate.contDiff.contMDiff.contMDiffAt.congr_of_eventuallyEq hsEq)
  have hb : ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 3) ∞ b z :=
    (complementCoordinateDiffeomorph B z₀).symm.contMDiff.contMDiffAt.comp z hs
  have ht : ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,ℝ) ∞ t z :=
    (ContMDiffAt.subtypeVal_comp_iff Completion.positiveTimeOpen t z).mp
      (lastCoordinate.contDiff.contMDiff.contMDiffAt.congr_of_eventuallyEq hT)
  let inc : Boundary K side → UnitS3 := Subtype.val
  have hInc : ContMDiff (𝓡 3) (𝓡 3) ∞ inc :=
    contMDiff_subtype_val (I := 𝓡 3) (U := complementOpen B)
  have hl : ContMDiffAt 𝓘(ℝ,Model 4) Completion.ambientEndModel ∞ l z :=
    (hInc.contMDiffAt.comp z hb).prodMk ht
  refine ⟨l,?_,hl,?_⟩
  · intro w hw
    rw [chartCylinder_apply]
    change ((b w).val,t w) = _
    simp only [b, Function.comp_apply, sp, t, dite_eq_left hw, cylinderInput]
    rfl
  · intro v
    have hbz : b z = boundaryCoordinate B z₀ z hz := by
      have hzB : z ∈ chartSource B z₀ := hz
      change (complementCoordinateDiffeomorph B z₀).symm (sp z) = _
      rw [show sp z = ⟨firstCoordinate z,hzB.1⟩ by exact dite_eq_left hzB]
      rfl
    have hbd := hSEq.mfderiv_eq (I := 𝓘(ℝ,Model 4)) (I' := 𝓘(ℝ,R3))
    rw [mfderiv_comp z ((complementCoordinates_contMDiff B z₀).contMDiffAt.mdifferentiableAt (by simp))
      (hb.mdifferentiableAt (by simp)), firstCoordinate.hasFDerivAt.hasMFDerivAt.mfderiv] at hbd
    have hbVec :
        mfderiv 𝓘(ℝ,Model 4) (𝓡 3) b z v =
          complementCoordinateFrame B z₀ (b z) (firstCoordinate v) := by
      apply (complementCoordinateDerivative_injective B z₀ (b z))
      rw [complementCoordinateFrame_velocity]
      exact congrArg (fun L => L v) hbd
    have htd := hT.mfderiv_eq (I := 𝓘(ℝ,Model 4)) (I' := 𝓘(ℝ,ℝ))
    rw [mfderiv_comp z (original_open_real_inclusion_has_native_derivative Completion.positiveTimeOpen (t z)).mdifferentiableAt
      (ht.mdifferentiableAt (by simp)),
      (original_open_real_inclusion_has_native_derivative Completion.positiveTimeOpen (t z)).mfderiv,
      lastCoordinate.hasFDerivAt.hasMFDerivAt.mfderiv] at htd
    have hLast : mfderiv 𝓘(ℝ,Model 4) 𝓘(ℝ,ℝ) t z v = lastCoordinate v :=
      congrArg (fun L => L v) htd
    have hsComp := congrArg (fun L => L v) (mfderiv_comp z
      (hInc.contMDiffAt.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp)))
    change (mfderiv 𝓘(ℝ,Model 4) ((𝓡 3).prod 𝓘(ℝ,ℝ))
      (fun w => ((inc ∘ b) w, t w)) z) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) = _
    rw [mfderiv_prodMk ((hInc.contMDiffAt.comp z hb).mdifferentiableAt (by simp))
      (ht.mdifferentiableAt (by simp))]
    apply Prod.ext
    · change mfderiv 𝓘(ℝ,Model 4) (𝓡 3) (inc ∘ b) z v = _
      rw [hsComp]
      change mfderiv (𝓡 3) (𝓡 3) inc (b z) (mfderiv 𝓘(ℝ,Model 4) (𝓡 3) b z v) = _
      rw [hbVec]
      exact congrArg (fun q : Boundary K side => (show Model 3 from
        mfderiv (𝓡 3) (𝓡 3) inc q
          (complementCoordinateFrame B z₀ q (firstCoordinate v)))) hbz
    · exact hLast

run_cmd recordBoundary "ACTUAL_END_LOCAL_COORDINATE_DIFFERENTIAL_END"

private theorem physicalChart_differential {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) : letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (z₀ : Circle) (region : Set (ASDGeometry.Complement G)) (ho : IsOpen region)
    (cyl : Boundary K side × Time ≃ₜ region),
    (∀ p, (cyl p).val = cylinderPoint G side p) →
    ∀ (z : Model 4) (hz : z ∈ chartSource (ASDGeometry.endKnot (K := K) side) z₀),
    let B := ASDGeometry.endKnot (K := K) side;
    let p := chartCylinder B z₀ ⟨z,hz⟩;
    let c := physicalChart G side z₀ region ho cyl;
    ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ c z ∧
    ∀ v : Model 4,
      (show Model 4 from mfderiv 𝓘(ℝ,Model 4) (𝓡 4) c z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) =
      ASDGeometry.endVector G side (cylinderInput side p) (cylinderInput_off G side p)
        (endDirection B z₀ z hz v) := by
  let := G.ambientCharts
  let := G.ambientManifold
  intro side z₀ region ho cyl hcyl z hz B p c
  let w := cylinderInput side p
  let hw := cylinderInput_off G side p
  obtain ⟨l,hlV,hl,hlD⟩ := rawCylinderLocal (K := K) side z₀ z hz
  have hlz : l z = w := hlV z hz
  obtain ⟨U,f,hU,hwU,hfV,hf,hfD⟩ :=
    original_actual_end_has_same_complement_smooth_local_map G side w hw
  have hLNear : ∀ᶠ x in 𝓝 z, l x ∈ U :=
    hl.continuousAt.eventually (hU.mem_nhds (hlz ▸ hwU))
  have hEq : c =ᶠ[𝓝 z] f ∘ l := by
    filter_upwards [(chartSource B z₀).isOpen.mem_nhds hz,hLNear] with x hx hxU
    rw [physicalChart_apply G side z₀ region ho cyl x hx,hcyl]
    apply Subtype.ext
    exact (congrArg (ASDGeometry.openEndMap (d := disk) side) (hlV x hx).symm).trans (hfV (l x) hxU).symm
  have hfAt : ContMDiffAt Completion.ambientEndModel (𝓡 4) ∞ f (l z) := by
    rw [hlz]
    exact hf w hwU
  refine ⟨(hfAt.comp z hl).congr_of_eventuallyEq hEq,?_⟩
  intro v
  have hD := hEq.mfderiv_eq (I := 𝓘(ℝ,Model 4)) (I' := 𝓡 4)
  rw [mfderiv_comp z (hfAt.mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp))] at hD
  have hv := congrArg (fun L => (show Model 4 from L
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v))) hD
  have hTransport (a : Model 3 × ℝ) :
      (show Model 4 from mfderiv Completion.ambientEndModel (𝓡 4) f (l z) a) =
        (show Model 4 from mfderiv Completion.ambientEndModel (𝓡 4) f w a) :=
    congrArg (fun y : UnitS3 × Completion.PositiveTime =>
      (show Model 4 from mfderiv Completion.ambientEndModel (𝓡 4) f y a)) hlz
  change (show Model 4 from mfderiv 𝓘(ℝ,Model 4) (𝓡 4) c z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) =
    (show Model 4 from mfderiv Completion.ambientEndModel (𝓡 4) f (l z)
      (mfderiv 𝓘(ℝ,Model 4) Completion.ambientEndModel l z v)) at hv
  rw [hlD v,hTransport,hfD] at hv
  exact hv

private theorem det_spatial_time_block (M : Matrix (Fin 4) (Fin 4) ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : ∀ i j : Fin 3, M i.castSucc j.castSucc = A i j)
    (hB : ∀ i : Fin 3, M i.castSucc (Fin.last 3) = 0)
    (hC : ∀ j : Fin 3, M (Fin.last 3) j.castSucc = 0)
    (hD : M (Fin.last 3) (Fin.last 3) = 1) :
    M.det = A.det := by
  let e : Fin 3 ⊕ Fin 1 ≃ Fin 4 := finSumFinEquiv
  have hinl (i : Fin 3) : e (.inl i) = i.castSucc := Fin.ext rfl
  have hinr (i : Fin 1) : e (.inr i) = Fin.last 3 := by
    rw [Subsingleton.elim i 0]
    rfl
  have hEq : M.submatrix e e = Matrix.fromBlocks A 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    apply Matrix.ext
    rintro (i | i) (j | j)
    · simpa only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, hinl] using hA i j
    · simpa only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, hinl, hinr] using hB i
    · simpa only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, hinl, hinr] using hC j
    · rw [Subsingleton.elim j i]
      simpa only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq, hinr] using hD
  have hd := congrArg Matrix.det hEq
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one] at hd
  exact hd

private theorem coneInner_zero_left (B : Representative) (nu : ℝ)
    (q : KnotHolonomy.Family.KnotComplement.Complement B) (v : TangentSpace (𝓡 3) q) :
    patchedConeInner B nu q 0 v = 0 := by
  simpa only [zero_smul, zero_mul] using patchedConeInner_smul_left B nu 0 q v v

private theorem coneInner_zero_right (B : Representative) (nu : ℝ)
    (q : KnotHolonomy.Family.KnotComplement.Complement B) (v : TangentSpace (𝓡 3) q) :
    patchedConeInner B nu q v 0 = 0 := by
  simpa only [zero_smul, zero_mul] using patchedConeInner_smul_right B nu 0 q v v

private theorem physicalChart_density {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (ν : ℕ) (D : ASDGeometry.MetricData G)
    (hProduct : ASDGeometry.ProductEndNormalForm G ν D) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (z₀ : Circle) (region : Set (ASDGeometry.Complement G)) (ho : IsOpen region)
    (cyl : Boundary K side × Time ≃ₜ region),
    (∀ p, (cyl p).val = cylinderPoint G side p) →
    ∀ (z : Model 4) (_ : z ∈ chartSource (ASDGeometry.endKnot (K := K) side) z₀),
    ENNReal.ofReal (Real.sqrt (originalModelMapMetricGram D.metric
      (physicalChart G side z₀ region ho cyl) z).det) =
      patchedConeCoordinateVolumeDensity (ASDGeometry.endKnot (K := K) side) (ν : ℝ) z₀
        (splitCoordinates z).1 := by
  let := G.ambientCharts
  let := G.ambientManifold
  intro side z₀ region ho cyl hcyl z hz
  let B := ASDGeometry.endKnot (K := K) side
  let p := chartCylinder B z₀ ⟨z,hz⟩
  let b := boundaryCoordinate B z₀ z hz
  let w := cylinderInput side p
  let hw := cylinderInput_off G side p
  let c := physicalChart G side z₀ region ho cyl
  have hBdy : ASDGeometry.endBoundaryPoint G side w hw = b :=
    Subtype.ext (congrArg (fun p : Boundary K side × Time => p.1.val) (chartCylinder_apply B z₀ z hz))
  have hPoint : c z = ASDGeometry.endPoint G side w hw :=
    (physicalChart_apply G side z₀ region ho cyl z hz).trans (hcyl p)
  have hD := (physicalChart_differential G side z₀ region ho cyl hcyl z hz).2
  have hSpatial (v : Model 4) :
      (show Model 3 from ASDGeometry.endSpatialVector G side w hw (endDirection B z₀ z hz v)) =
        complementCoordinateFrame B z₀ b (firstCoordinate v) := by
    change (mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : Boundary K side → UnitS3) (ASDGeometry.endBoundaryPoint G side w hw)).inverse
        (endDirection B z₀ z hz v).1 = _
    rw [hBdy]
    exact (boundaryInclusion_invertible B b).inverse_apply_eq.mpr rfl
  let E := fun i : Fin 4 => EuclideanSpace.basisFun (Fin 4) ℝ i
  let M := originalModelMapMetricGram D.metric c z
  have hEntry (i j : Fin 4) : M i j =
      (splitCoordinates (E i)).2 * (splitCoordinates (E j)).2 +
      patchedConeInner B (ν : ℝ) b
        (complementCoordinateFrame B z₀ b (splitCoordinates (E i)).1)
        (complementCoordinateFrame B z₀ b (splitCoordinates (E j)).1) := by
    have hTensor := hProduct side w (show 1 < w.2.val from p.2.property) hw
      (endDirection B z₀ z hz (E i)) (endDirection B z₀ z hz (E j))
    change D.metric.tensor (c z)
      (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) c z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E i)))
      (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) c z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E j))) = _
    calc
      _ = D.metric.tensor (c z)
          (ASDGeometry.endVector G side w hw (endDirection B z₀ z hz (E i)))
          (ASDGeometry.endVector G side w hw (endDirection B z₀ z hz (E j))) :=
        congrArg₂ (fun a b : Model 4 => D.metric.tensor (c z) a b) (hD (E i)) (hD (E j))
      _ = D.metric.tensor (ASDGeometry.endPoint G side w hw)
          (ASDGeometry.endVector G side w hw (endDirection B z₀ z hz (E i)))
          (ASDGeometry.endVector G side w hw (endDirection B z₀ z hz (E j))) :=
        congrArg (fun q => D.metric.tensor q
          (show Model 4 from ASDGeometry.endVector G side w hw (endDirection B z₀ z hz (E i)))
          (show Model 4 from ASDGeometry.endVector G side w hw (endDirection B z₀ z hz (E j)))) hPoint
      _ = _ := by
        change _ = lastCoordinate (E i) * lastCoordinate (E j) + _
        rw [hTensor]
        have hi : ASDGeometry.endSpatialVector G side w hw (endDirection B z₀ z hz (E i)) =
            complementCoordinateFrame B z₀ b (firstCoordinate (E i)) := hSpatial (E i)
        have hj : ASDGeometry.endSpatialVector G side w hw (endDirection B z₀ z hz (E j)) =
            complementCoordinateFrame B z₀ b (firstCoordinate (E j)) := hSpatial (E j)
        rw [hi,hj,hBdy]
        rfl
  have hdet : M.det = (patchedConeCoordinateGram B (ν : ℝ) z₀ b).det := by
    apply det_spatial_time_block
    · intro i j
      rw [hEntry]
      change (splitCoordinates (EuclideanSpace.basisFun (Fin 4) ℝ i.castSucc)).2 * _ + _ = _
      rw [splitCoordinates_spatial,splitCoordinates_spatial]
      change 0 * 0 + _ = _
      rw [mul_zero,zero_add]
      rfl
    · intro i
      rw [hEntry]
      simp only [E, splitCoordinates_spatial, splitCoordinates_time, zero_mul, zero_add, map_zero,
        coneInner_zero_right]
    · intro j
      rw [hEntry]
      simp only [E, splitCoordinates_spatial, splitCoordinates_time, mul_zero, zero_add, map_zero,
        coneInner_zero_left]
    · rw [hEntry]
      simp only [E, splitCoordinates_time, one_mul, map_zero, coneInner_zero_left, add_zero]
  change ENNReal.ofReal (Real.sqrt M.det) = patchedConeCoordinateVolumeDensity B (ν : ℝ) z₀ _
  rw [hdet,patchedConeCoordinateVolumeDensity]
  have hDomain : (splitCoordinates z).1 ∈ complementCoordinateOpen B z₀ := hz.1
  rw [dite_eq_left hDomain]

run_cmd recordBoundary "LITERAL_PRODUCT_END_GRAM_AND_DENSITY_END"

private theorem physicalCylinder_measure {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (ν : ℕ) (D : ASDGeometry.MetricData G)
    (hMetric : ASDGeometry.MetricConditions G ν D) (μ : ASDGeometry.VolumeMeasure G)
    (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ) :
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ (side : Bool) (region : Set (ASDGeometry.Complement G)) (_ : IsOpen region)
      (cyl : Boundary K side × Time ≃ₜ region),
      (∀ p, (cyl p).val = cylinderPoint G side p) →
      Measure.map (fun p => (cyl p).val)
        ((patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (ν : ℝ)).prod timeVolume) =
          μ.restrict region := by
  let := G.ambientCharts
  let := G.ambientManifold
  let : MeasurableSpace (ASDGeometry.Complement G) := borel _
  let : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro side region ho cyl hcyl
  let B := ASDGeometry.endKnot (K := K) side
  let z₀ : Circle := 1
  let c := physicalChart G side z₀ region ho cyl
  let f := fun p => (cyl p).val
  let j := cylCoordinates B z₀
  let m := (patchedConeMeasure B (ν : ℝ)).prod timeVolume
  let ρ := fun x : R3 × ℝ => patchedConeCoordinateVolumeDensity B (ν : ℝ) z₀ x.1
  have hν : 0 < (ν : ℝ) := by exact_mod_cast hMetric.1
  have hs : c.source = chartSource B z₀ := by
    unfold c physicalChart
    exact chartOfOpenSubsets_source _ _ _ _
  have ht : c.target = region := by
    unfold c physicalChart
    exact chartOfOpenSubsets_target _ _ _ _
  have hSmooth : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ c c.source := by
    intro z hz
    have hz' : z ∈ chartSource B z₀ := by rwa [hs] at hz
    exact (physicalChart_differential G side z₀ region ho cyl hcyl z hz').1.contMDiffWithinAt
  have hf : Measurable f := (continuous_subtype_val.comp cyl.continuous).measurable
  have hj : Measurable j :=
    (complementCoordinates_contMDiff B z₀).continuous.measurable.prodMap measurable_subtype_coe
  have hSplit : MeasurableEmbedding (splitCoordinates : Model 4 → R3 × ℝ) :=
    splitCoordinates.toHomeomorph.measurableEmbedding
  apply Measure.ext
  intro A hA
  let Q := A ∩ region
  let U := c.symm '' Q
  let T := splitCoordinates '' U
  have hQ : MeasurableSet Q := hA.inter ho.measurableSet
  have hQt : Q ⊆ c.target := ht ▸ Set.inter_subset_right
  have hU : MeasurableSet U :=
    original_partial_equiv_measurable_image c.symm.toPartialEquiv c.open_source
      c.continuousOn Q hQ hQt
  have hUs : U ⊆ c.source := by
    rintro z ⟨q,hq,rfl⟩
    exact c.map_target (hQt hq)
  have hImage : c '' U = Q := by
    ext q
    constructor
    · rintro ⟨z,⟨q',hq,rfl⟩,rfl⟩
      rwa [c.right_inv (hQt hq)]
    · intro hq
      exact ⟨c.symm q,⟨q,hq,rfl⟩,c.right_inv (hQt hq)⟩
  have hT : MeasurableSet T := hSplit.measurableSet_image' hU
  have hTime : T ⊆ (Set.univ : Set R3) ×ˢ Set.Ioi 1 := by
    rintro x ⟨z,hz,rfl⟩
    have hz' : z ∈ chartSource B z₀ := by
      change z ∈ (chartSource B z₀ : Set (Model 4))
      rw [← hs]
      exact hUs hz
    exact ⟨Set.mem_univ _,hz'.2⟩
  have hPre : j ⁻¹' T = f ⁻¹' A := by
    ext p
    let z := (chartCylinder B z₀).symm p
    have hz : z.val ∈ c.source := hs.symm ▸ z.property
    have hC : c z.val = f p := by
      rw [physicalChart_apply G side z₀ region ho cyl z.val z.property]
      exact congrArg f ((chartCylinder B z₀).apply_symm_apply p)
    have hJ : j p = splitCoordinates z.val := by
      have he := cylCoordinates_chartCylinder B z₀ z.val z.property
      exact (congrArg j ((chartCylinder B z₀).apply_symm_apply p)).symm.trans he
    constructor
    · change j p ∈ T → f p ∈ A
      rintro ⟨z',hz',hEq⟩
      have hSame : z' = z.val := splitCoordinates.injective (hEq.trans hJ)
      obtain ⟨q,hq,hqz⟩ := hz'
      have hzc : c z.val = q := by rw [← hSame,← hqz,c.right_inv (hQt hq)]
      rw [← hC,hzc]
      exact hq.1
    · change f p ∈ A → j p ∈ T
      intro hp
      have hpQ : f p ∈ Q := ⟨hp,(cyl p).property⟩
      refine ⟨z.val,⟨f p,hpQ,?_⟩,hJ.symm⟩
      rw [← hC,c.left_inv hz]
  have hMapU : Measure.map splitCoordinates ((volume : Measure (Model 4)).restrict U) =
      ((volume : Measure R3).prod (volume : Measure ℝ)).restrict T := by
    rw [← splitCoordinates_preserves_volume.map_eq,hSplit.restrict_map,
      Set.preimage_image_eq _ splitCoordinates.injective]
  have hNativeDensity :
      μ Q = ∫⁻ z in U, ρ (splitCoordinates z) := by
    rw [← hImage]
    rw [original_metric_volume_smooth_chart_borel_image G D.metric μ hμ c hSmooth U hU hUs]
    apply setLIntegral_congr_fun hU
    intro z hz
    have hz' : z ∈ chartSource B z₀ := by
      change z ∈ (chartSource B z₀ : Set (Model 4))
      rw [← hs]
      exact hUs hz
    exact physicalChart_density G ν D hMetric.2.2 side z₀ region ho cyl hcyl z hz'
  change Measure.map f m A = μ.restrict region A
  rw [Measure.map_apply hf hA, ← hPre, ← Measure.map_apply hj hT, Measure.restrict_apply hA]
  calc
    Measure.map j m T = ∫⁻ x in T, ρ x ∂((volume : Measure R3).prod (volume : Measure ℝ)) := by
      rw [cylinder_coordinates_measure B (ν : ℝ) z₀ hν, Measure.restrict_apply hT,
        Set.inter_eq_left.mpr hTime, withDensity_apply _ hT]
    _ = ∫⁻ z in U, ρ (splitCoordinates z) := by
      rw [← hMapU]
      exact hSplit.lintegral_map ρ
    _ = μ Q := hNativeDensity.symm

run_cmd recordBoundary "SAME_ORIGINAL_CYLINDER_MEASURE_END"

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

theorem same_physical_end_measure_is_the_actual_boundary_cone_times_Lebesgue :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let timeSet : Set ℝ := Set.Ioi 1;
  let Time := ↥timeSet;
  let E := fun e : Bool =>
    KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e);
  let Cyl := fun e => E e × Time;
  let baseVol := fun e : Bool =>
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
      (ASDGeometry.endKnot (K := K) e) (ν : ℝ);
  let timeVol := (volume : Measure ℝ).comap (Subtype.val : Time → ℝ);
  let cylVol := fun e : Bool => (baseVol e).prod timeVol;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  S.GeometryConditions →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      ∃ cyl : ∀ e : Bool, Cyl e ≃ₜ (region e : Set P),
        (∀ e (p : Cyl e),
          (((cyl e p).val : P).val : Completion.Ambient disk) =
            endMap e (p.1.val,⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
        (∀ e (p : Cyl e), readTime e (cyl e p).val = p.2.val) ∧
        (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) =
          S.measure.restrict (region e)) ∧
        (∀ (e : Bool) (a b : ℝ), 1 < a → a ≤ b →
          S.measure {q | q ∈ region e ∧ readTime e q ∈ Set.Icc a b} =
            (baseVol e) Set.univ * (volume : Measure ℝ) (Set.Icc a b)) ∧
        ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ (e : Bool) (n : ℕ),
          S.measure {q | q ∈ region e ∧
            readTime e q ∈ Set.Icc (3+(n : ℝ)) (4+(n : ℝ))} ≤ M
:= by
  intro K disk ν omega S G P timeSet Time' E Cyl baseVol timeVol cylVol endMap hS region readTime hOpen hRegion hTime
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  let cyl : ∀ e : Bool, Cyl e ≃ₜ region e :=
    fun e => cylinderHomeomorph G e (region e) (hRegion e)
  have hCyl (e : Bool) (p : Cyl e) : (cyl e p).val = cylinderPoint G e p :=
    cylinderHomeomorph_point G e (region e) (hRegion e) p
  have hRead (e : Bool) (p : Cyl e) : readTime e (cyl e p).val = p.2.val := by
    rw [hCyl e p]
    exact hTime e (cylinderInput e p) (cylinderInput_off G e p) p.2.property
  have hMeasures (e : Bool) :
      Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) = S.measure.restrict (region e) :=
    physicalCylinder_measure G ν S.metricData hS.metric S.measure hS.volume
      e (region e) (hOpen e) (cyl e) (hCyl e)
  have hν : 0 < (ν : ℝ) := by exact_mod_cast hS.metric.1
  have hFinite (e : Bool) : IsFiniteMeasure (baseVol e) :=
    patchedConeMeasure_isFinite (ASDGeometry.endKnot (K := K) e) hν
  have hShell (e : Bool) (a b : ℝ) (ha : 1 < a) :
      S.measure {q | q ∈ region e ∧ readTime e q ∈ Set.Icc a b} =
        (baseVol e) Set.univ * (volume : Measure ℝ) (Set.Icc a b) := by
    let : IsFiniteMeasure (baseVol e) := hFinite e
    exact shell_volume S.measure (baseVol e) (region e) (hOpen e) (readTime e)
      (cyl e) (hRead e) (hMeasures e) ha
  refine ⟨cyl,?_,hRead,hMeasures,fun e a b ha _ => hShell e a b ha,?_⟩
  · intro e p
    exact congrArg Subtype.val (hCyl e p)
  · have hMass (e : Bool) : (baseVol e) Set.univ < ⊤ := by
      let : IsFiniteMeasure (baseVol e) := hFinite e
      exact measure_lt_top _ _
    refine ⟨(baseVol false) Set.univ + (baseVol true) Set.univ, ?_, ?_⟩
    · exact ENNReal.add_lt_top.mpr ⟨hMass false,hMass true⟩
    · intro e n
      have hn : 1 < 3 + (n : ℝ) :=
        lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) (le_add_of_nonneg_right (Nat.cast_nonneg n))
      have hlen : (volume : Measure ℝ) (Set.Icc (3+(n : ℝ)) (4+(n : ℝ))) = 1 := by
        rw [Real.volume_Icc,show (4 + (n : ℝ)) - (3 + (n : ℝ)) = 1 by ring,ENNReal.ofReal_one]
      rw [hShell e _ _ hn,hlen,mul_one]
      cases e
      · exact le_add_of_nonneg_right zero_le
      · exact le_add_of_nonneg_left zero_le

run_cmd recordBoundary "EXACT_ORIGINAL_CYLINDER_PRODUCT_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct
