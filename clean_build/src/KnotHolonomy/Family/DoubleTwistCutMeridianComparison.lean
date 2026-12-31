import KnotHolonomy.Family.DoubleTwistCutMeridianLocalWinding

/-!
# Actual based cut-meridian comparison

The frozen original planar generator is retained. All changes of basepoint use
literal traces of actual cut-disk, punctured-tube and boundary homotopies.
The final class equality is derived from these homotopies and the already-proved
actual inverse-normal winding, without peripheral data assumptions.
-/
noncomputable section
open Set Function Filter Topology Manifold CategoryTheory
open scoped unitInterval Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace KnotHolonomy.Family.DoubleTwistCutMeridianComparison
open KnotHolonomy.Unknotting KnotHolonomy.Geometry KnotHolonomy.Topology
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistComplementCover
open DoubleTwistCutOrientation DoubleTwistCutMeridians DoubleTwistCutMeridianLocalWinding DoubleTwistOverlapRetraction
open KnotNormalFrame KnotNormalTwoFrame KnotTubeMap KnotTubularNeighborhood
open KnotExterior KnotBoundaryTorus KnotExteriorRetraction KnotExteriorPeripheralLoops
open ComplexLinearLocalWinding CircleFundamentalGroup FourPuncturedPlane

/-- Actual closed tube coordinates with the actual zero section removed. -/
abbrev PuncturedClosedTube (K : KnotType.Representative) :=
  {p : ClosedTubeSource K // (p : Source).2 ≠ 0}

/-- Literal actual punctured-tube inclusion into the existing complement. -/
def puncturedTubeMap (K : KnotType.Representative) : C(PuncturedClosedTube K, KnotComplement.Complement K) :=
  ⟨fun p => ⟨closedTubeMap K p.1, fun hk => p.2 ((closedTubeMap_mem_knotImage_iff K p.1).mp hk)⟩,
    Continuous.subtype_mk ((closedTubeMap_continuous K).comp continuous_subtype_val) _⟩

/-- Actual nonzero normal coordinates of the fixed selected cut circle. -/
def normalCircleCoordinates (m : ℕ) (j : Fin 4) (z : Circle) : E2 :=
  inverseNormalCoordinates m j (windingRadius m j • (z : ℂ))

theorem normalCircleCoordinates_nonzero (m : ℕ) (j : Fin 4) (z : Circle) :
    normalCircleCoordinates m j z ≠ 0 :=
  inverseNormalCoordinates_circle_ne_zero m j (windingRadius m j) (windingRadius_pos m j)
    (windingRadius_le_quarter m j) (windingRadius_lt_tube_disk m j) z

theorem normalCircleCoordinates_norm_lt (m : ℕ) (j : Fin 4) (z : Circle) :
    ‖normalCircleCoordinates m j z‖ < tubeRadius (positiveRepresentative m) :=
  inverseNormalCoordinates_norm_lt m j _ (by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos (windingRadius_pos m j)] using windingRadius_lt_tube_disk m j)

theorem normalCircleCoordinates_continuous (m : ℕ) (j : Fin 4) :
    Continuous (normalCircleCoordinates m j) :=
  (inverseNormalCoordinates_continuousOn m j).comp_continuous
    (by fun_prop : Continuous (fun z : Circle => windingRadius m j • (z : ℂ)))
    (fun z => by simpa [norm_smul, Real.norm_eq_abs, abs_of_pos (windingRadius_pos m j)]
      using windingRadius_lt_tube_disk m j)

/-- The actual first inverse-tube coordinate extends over the actual small disk. -/
def diskLongitude (m : ℕ) (j : Fin 4) (z : ℂ) : Circle :=
  ((tubularHomeomorph (positiveRepresentative m)).symm (cutDiskComplex m j z)).1

@[simp] theorem diskLongitude_zero (m : ℕ) (j : Fin 4) : diskLongitude m j 0 = cutSource m j := by
  have hs : (cutSource m j, (0 : E2)) ∈ (tubularHomeomorph (positiveRepresentative m)).source := by
    change ‖(0 : E2)‖ < tubeRadius (positiveRepresentative m)
    simpa using tubeRadius_pos (positiveRepresentative m)
  have hi := (tubularHomeomorph (positiveRepresentative m)).left_inv hs
  rw [tubularHomeomorph_apply, tubeMap_zero] at hi
  unfold diskLongitude
  rw [cutDiskComplex_zero]
  exact congrArg Prod.fst hi

theorem diskLongitude_continuousOn (m : ℕ) (j : Fin 4) :
    ContinuousOn (diskLongitude m j) (Metric.ball (0 : ℂ) (tubeDiskRadius m j)) :=
  continuous_fst.comp_continuousOn
    ((tubularHomeomorph (positiveRepresentative m)).continuousOn_symm.comp
      (cutDiskComplex_continuous m j).continuousOn
      (fun z hz => cutDiskComplex_mem_tube m j z (by simpa using hz)))

/-- Literal contraction argument in the already-proved actual disk neighborhood. -/
def longitudeDiskArgument (m : ℕ) (j : Fin 4) (q : I × Circle) : ℂ :=
  (1 - (q.1 : ℝ)) • (windingRadius m j • (q.2 : ℂ))

theorem longitudeDiskArgument_mem (m : ℕ) (j : Fin 4) (q : I × Circle) :
    longitudeDiskArgument m j q ∈ Metric.ball (0 : ℂ) (tubeDiskRadius m j) := by
  have ht0 : 0 ≤ 1 - (q.1 : ℝ) := sub_nonneg.mpr q.1.2.2
  have ht1 : 1 - (q.1 : ℝ) ≤ 1 := by linarith [q.1.2.1]
  rw [Metric.mem_ball, dist_zero_right]
  calc
    _ = (1 - (q.1 : ℝ)) * windingRadius m j := by
      simp only [longitudeDiskArgument, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_nonneg ht0,
        abs_of_pos (windingRadius_pos m j)]
    _ ≤ windingRadius m j := mul_le_of_le_one_left (windingRadius_pos m j).le ht1
    _ < tubeDiskRadius m j := windingRadius_lt_tube_disk m j

theorem longitudeDiskArgument_continuous (m : ℕ) (j : Fin 4) :
    Continuous (longitudeDiskArgument m j) := by unfold longitudeDiskArgument; fun_prop

/-- Only the actual source longitude is contracted; the actual nonzero normal loop is retained. -/
def longitudeTubeCoordinates (m : ℕ) (j : Fin 4) (q : I × Circle) : PuncturedClosedTube (positiveRepresentative m) :=
  ⟨⟨(diskLongitude m j (longitudeDiskArgument m j q), normalCircleCoordinates m j q.2),
    (normalCircleCoordinates_norm_lt m j q.2).le⟩, normalCircleCoordinates_nonzero m j q.2⟩

theorem longitudeTubeCoordinates_continuous (m : ℕ) (j : Fin 4) :
    Continuous (longitudeTubeCoordinates m j) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact ((diskLongitude_continuousOn m j).comp_continuous
    (longitudeDiskArgument_continuous m j) (longitudeDiskArgument_mem m j)).prodMk
      ((normalCircleCoordinates_continuous m j).comp continuous_snd)

/-- The actual selected small cut circle, via the frozen actual planar inclusion. -/
def actualSmallCircleMap (m : ℕ) (j : Fin 4) : C(Circle, KnotComplement.Complement (positiveRepresentative m)) :=
  (positivePlaneMap m).comp
    (circleAtRadiusMap j (windingRadius m j) (windingRadius_pos m j) (windingRadius_le_quarter m j))

/-- Actual fixed-longitude punctured-tube loop. -/
def fixedLongitudeNormalMap (m : ℕ) (j : Fin 4) : C(Circle, KnotComplement.Complement (positiveRepresentative m)) :=
  (puncturedTubeMap (positiveRepresentative m)).comp
    ⟨fun z => ⟨⟨(cutSource m j, normalCircleCoordinates m j z),
      (normalCircleCoordinates_norm_lt m j z).le⟩, normalCircleCoordinates_nonzero m j z⟩,
      ((continuous_const.prodMk (normalCircleCoordinates_continuous m j)).subtype_mk _).subtype_mk _⟩

/-- Actual zero-avoiding longitude contraction, with its literal based trace. -/
def longitudeContraction (m : ℕ) (j : Fin 4) :
    (actualSmallCircleMap m j).Homotopy (fixedLongitudeNormalMap m j) where
  toFun q := puncturedTubeMap (positiveRepresentative m) (longitudeTubeCoordinates m j q)
  continuous_toFun := (puncturedTubeMap _).continuous.comp (longitudeTubeCoordinates_continuous m j)
  map_zero_left z := by
    apply Subtype.ext
    have hy := cutDiskComplex_mem_tube m j (windingRadius m j • (z : ℂ)) (by
      simpa [norm_smul, Real.norm_eq_abs, abs_of_pos (windingRadius_pos m j)] using windingRadius_lt_tube_disk m j)
    have hi := (tubularHomeomorph (positiveRepresentative m)).right_inv hy
    change tubeMap (positiveRepresentative m)
      (diskLongitude m j (longitudeDiskArgument m j (0, z)), normalCircleCoordinates m j z) = _
    have hz : longitudeDiskArgument m j (0, z) = windingRadius m j • (z : ℂ) := by
      simp [longitudeDiskArgument]
    rw [hz]
    have hp : (diskLongitude m j (windingRadius m j • (z : ℂ)), normalCircleCoordinates m j z) =
        (tubularHomeomorph (positiveRepresentative m)).symm
          (cutDiskComplex m j (windingRadius m j • (z : ℂ))) :=
      Prod.eta _
    exact (congrArg (tubeMap (positiveRepresentative m)) hp).trans
      (hi.trans (cutDiskComplex_on_circle m j (windingRadius m j) (windingRadius_pos m j)
        (windingRadius_le_quarter m j) z))
  map_one_left z := by
    apply Subtype.ext
    change tubeMap (positiveRepresentative m)
      (diskLongitude m j (longitudeDiskArgument m j (1, z)), normalCircleCoordinates m j z) = _
    simp [longitudeDiskArgument, fixedLongitudeNormalMap, puncturedTubeMap, closedTubeMap]

/-- Native based transport by the literal actual longitude contraction trace. -/
theorem longitudeContraction_transports (m : ℕ) (j : Fin 4) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath ((longitudeContraction m j).evalAt 1)
      (FundamentalGroup.map (actualSmallCircleMap m j) 1 positiveClass) =
        FundamentalGroup.map (fixedLongitudeNormalMap m j) 1 positiveClass :=
  homotopy_based_transport (longitudeContraction m j) 1 positiveClass

/-- The actual normal direction on the actual boundary torus, retaining its actual phase. -/
def boundaryNormalMap (m : ℕ) (j : Fin 4) : C(Circle, KnotComplement.Complement (positiveRepresentative m)) :=
  (boundaryComplementMap (positiveRepresentative m)).comp
    ⟨fun z => (cutSource m j, unitDirection (cutNormalCircleMap m j z)),
      continuous_const.prodMk (unitDirection_continuous.comp (cutNormalCircleMap m j).continuous)⟩

/-- Actual radial expansion in the punctured closed tube. -/
def radialTubeCoordinates (m : ℕ) (j : Fin 4) (q : I × Circle) : PuncturedClosedTube (positiveRepresentative m) :=
  ⟨⟨(cutSource m j, radialVector (tubeRadius (positiveRepresentative m)) q.1 (normalCircleCoordinates m j q.2)), by
    change ‖radialVector (tubeRadius (positiveRepresentative m)) q.1 (normalCircleCoordinates m j q.2)‖ ≤ _
    rw [radialVector_norm (tubeRadius_pos _) q.1 (normalCircleCoordinates_nonzero m j q.2)]
    exact radialLength_le q.1 (normalCircleCoordinates_norm_lt m j q.2).le⟩,
    radialVector_nonzero (tubeRadius_pos _) q.1 (normalCircleCoordinates_nonzero m j q.2)⟩

theorem radialTubeCoordinates_continuous (m : ℕ) (j : Fin 4) :
    Continuous (radialTubeCoordinates m j) := by
  have hv : Continuous (fun q : I × Circle => normalCircleCoordinates m j q.2) :=
    (normalCircleCoordinates_continuous m j).comp continuous_snd
  have ht : Continuous (fun q : I × Circle => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hl : Continuous (fun q : I × Circle =>
      radialLength (tubeRadius (positiveRepresentative m)) q.1 (normalCircleCoordinates m j q.2)) :=
    ((continuous_const.sub ht).mul hv.norm).add (ht.mul continuous_const)
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact continuous_const.prodMk
    ((hl.div hv.norm (fun q => (norm_pos_iff.mpr (normalCircleCoordinates_nonzero m j q.2)).ne')).smul hv)

/-- Actual normal-vector radial homotopy ending at the actual existing boundary map. -/
def normalRadialHomotopy (m : ℕ) (j : Fin 4) :
    (fixedLongitudeNormalMap m j).Homotopy (boundaryNormalMap m j) where
  toFun q := puncturedTubeMap (positiveRepresentative m) (radialTubeCoordinates m j q)
  continuous_toFun := (puncturedTubeMap _).continuous.comp (radialTubeCoordinates_continuous m j)
  map_zero_left z := by
    apply Subtype.ext
    change tubeMap (positiveRepresentative m)
      (cutSource m j, radialVector (tubeRadius (positiveRepresentative m)) 0 (normalCircleCoordinates m j z)) = _
    rw [radialVector_zero (normalCircleCoordinates_nonzero m j z)]
    rfl
  map_one_left z := by
    apply Subtype.ext
    change tubeMap (positiveRepresentative m)
      (cutSource m j, radialVector (tubeRadius (positiveRepresentative m)) 1 (normalCircleCoordinates m j z)) =
        boundaryTorus (positiveRepresentative m) (cutSource m j, unitDirection (cutNormalCircleMap m j z))
    rw [boundaryTorus_apply, cutNormalCircleMap_direction, KnotExteriorPolarCoordinates.circleCoordinates_polarAngle]
    simp [radialVector, radialLength, normalCircleCoordinates, div_eq_mul_inv, smul_smul]

/-- Native based transport by the literal actual radial trace. -/
theorem normalRadialHomotopy_transports (m : ℕ) (j : Fin 4) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath ((normalRadialHomotopy m j).evalAt 1)
      (FundamentalGroup.map (fixedLongitudeNormalMap m j) 1 positiveClass) =
        FundamentalGroup.map (boundaryNormalMap m j) 1 positiveClass :=
  homotopy_based_transport (normalRadialHomotopy m j) 1 positiveClass
/-- Native transport composes along the literal concatenated paths. -/
theorem basedTransport_trans {X : Type} [TopologicalSpace X] {a b c : X}
    (p : Path a b) (q : Path b c) (g : FundamentalGroup X a) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (p.trans q) g =
      FundamentalGroup.fundamentalGroupMulEquivOfPath q
        (FundamentalGroup.fundamentalGroupMulEquivOfPath p g) := by
  let ep : FundamentalGroupoid.mk a ≅ FundamentalGroupoid.mk b := (Groupoid.isoEquivHom _ _).symm ⟦p⟧
  let eq : FundamentalGroupoid.mk b ≅ FundamentalGroupoid.mk c := (Groupoid.isoEquivHom _ _).symm ⟦q⟧
  have he : (Groupoid.isoEquivHom (FundamentalGroupoid.mk a) (FundamentalGroupoid.mk c)).symm ⟦p.trans q⟧ = ep.trans eq := by
    apply Iso.ext
    rfl
  change ((Groupoid.isoEquivHom (FundamentalGroupoid.mk a) (FundamentalGroupoid.mk c)).symm ⟦p.trans q⟧).conj g = eq.conj (ep.conj g)
  rw [he]
  exact Iso.trans_conj ep eq g

/-- Equality casts use only proved actual endpoint equalities of an actual homotopy. -/
theorem basedHomotopyTransportOfEq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : f.Homotopy g) (x : X) {b c : Y} (hf : f x = b) (hg : g x = c)
    (a : FundamentalGroup X x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath ((H.evalAt x).cast hf.symm hg.symm)
      (FundamentalGroup.mapOfEq f hf a) = FundamentalGroup.mapOfEq g hg a := by
  subst b
  subst c
  simpa [FundamentalGroup.mapOfEq, MonoidHom.comp_apply] using homotopy_based_transport H x a

def boundaryPhasePoint (m : ℕ) (j : Fin 4) : KnotComplement.Complement (positiveRepresentative m) :=
  boundaryToComplement (positiveRepresentative m) (cutSource m j, cutNormalPhase m j)

def boundaryLongitudePoint (m : ℕ) (j : Fin 4) : KnotComplement.Complement (positiveRepresentative m) :=
  boundaryToComplement (positiveRepresentative m) (cutSource m j, 1)

/-- The actual boundary meridian circle retaining the literal initial normal phase. -/
def phasedMeridianMap (m : ℕ) (j : Fin 4) : C(Circle, KnotComplement.Complement (positiveRepresentative m)) :=
  (boundaryComplementMap (positiveRepresentative m)).comp
    ⟨fun z => (cutSource m j, cutNormalPhase m j * z), continuous_const.prodMk (continuous_const.mul continuous_id)⟩

@[simp] theorem phasedMeridianMap_base (m : ℕ) (j : Fin 4) : phasedMeridianMap m j 1 = boundaryPhasePoint m j := by
  simp [phasedMeridianMap, boundaryPhasePoint, boundaryComplementMap]

def sourceMeridianMap (m : ℕ) (j : Fin 4) : C(Circle, KnotComplement.Complement (positiveRepresentative m)) :=
  (boundaryComplementMap (positiveRepresentative m)).comp ⟨fun z => (cutSource m j, z), continuous_const.prodMk continuous_id⟩

@[simp] theorem sourceMeridianMap_base (m : ℕ) (j : Fin 4) : sourceMeridianMap m j 1 = boundaryLongitudePoint m j := rfl

def canonicalMeridianMap (m : ℕ) : C(Circle, KnotComplement.Complement (positiveRepresentative m)) :=
  (boundaryComplementMap (positiveRepresentative m)).comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩

@[simp] theorem canonicalMeridianMap_base (m : ℕ) : canonicalMeridianMap m 1 =
    exteriorInclusion (positiveRepresentative m) (boundaryPoint (positiveRepresentative m)) := rfl

/-- Actual boundary phase homotopy along the literal phase path already constructed. -/
def boundaryPhaseHomotopy (m : ℕ) (j : Fin 4) : (phasedMeridianMap m j).Homotopy (sourceMeridianMap m j) where
  toFun q := boundaryToComplement (positiveRepresentative m) (cutSource m j, normalPhasePath m j q.1 * q.2)
  continuous_toFun := (boundaryToComplement_continuous _).comp
    (continuous_const.prodMk (((normalPhasePath m j).continuous.comp continuous_fst).mul continuous_snd))
  map_zero_left z := by simp [phasedMeridianMap, boundaryComplementMap]
  map_one_left z := by simp [sourceMeridianMap, boundaryComplementMap]

/-- Actual boundary longitude homotopy along the literal source-clock path already constructed. -/
def boundaryLongitudeHomotopy (m : ℕ) (j : Fin 4) : (sourceMeridianMap m j).Homotopy (canonicalMeridianMap m) where
  toFun q := boundaryToComplement (positiveRepresentative m) (sourceLongitudePath m j q.1, q.2)
  continuous_toFun := (boundaryToComplement_continuous _).comp
    (((sourceLongitudePath m j).continuous.comp continuous_fst).prodMk continuous_snd)
  map_zero_left z := by simp [sourceMeridianMap, boundaryComplementMap]
  map_one_left z := by simp [canonicalMeridianMap, boundaryComplementMap]

def boundaryPhaseTrace (m : ℕ) (j : Fin 4) : Path (boundaryPhasePoint m j) (boundaryLongitudePoint m j) :=
  ((boundaryPhaseHomotopy m j).evalAt 1).cast (phasedMeridianMap_base m j).symm (sourceMeridianMap_base m j).symm

def boundaryLongitudeTrace (m : ℕ) (j : Fin 4) : Path (boundaryLongitudePoint m j)
    (exteriorInclusion (positiveRepresentative m) (boundaryPoint (positiveRepresentative m))) :=
  ((boundaryLongitudeHomotopy m j).evalAt 1).cast (sourceMeridianMap_base m j).symm (canonicalMeridianMap_base m).symm

theorem boundaryPhaseTrace_eq (m : ℕ) (j : Fin 4) : boundaryPhaseTrace m j =
    ((Path.refl (cutSource m j)).prod (normalPhasePath m j)).map (boundaryToComplement_continuous (positiveRepresentative m)) := by
  apply Path.ext
  funext t
  apply Subtype.ext
  change boundaryTorus (positiveRepresentative m) (cutSource m j, normalPhasePath m j t * 1) =
    boundaryTorus (positiveRepresentative m) (cutSource m j, normalPhasePath m j t)
  rw [mul_one]

theorem boundaryLongitudeTrace_eq (m : ℕ) (j : Fin 4) : boundaryLongitudeTrace m j =
    ((sourceLongitudePath m j).prod (Path.refl (1 : Circle))).map (boundaryToComplement_continuous (positiveRepresentative m)) := by
  apply Path.ext
  funext t
  rfl

theorem canonicalBoundaryAccess_eq_traces (m : ℕ) (j : Fin 4) :
    canonicalBoundaryAccess m j = (boundaryPhaseTrace m j).trans (boundaryLongitudeTrace m j) := by
  rw [boundaryPhaseTrace_eq, boundaryLongitudeTrace_eq]
  exact Path.map_trans _ _ _

def phasedMeridianClass (m : ℕ) (j : Fin 4) : FundamentalGroup
    (KnotComplement.Complement (positiveRepresentative m)) (boundaryPhasePoint m j) :=
  FundamentalGroup.mapOfEq (phasedMeridianMap m j) (phasedMeridianMap_base m j) positiveClass

/-- The actual canonical circle map gives exactly the existing actual complement meridian. -/
theorem canonicalMeridianMap_class (m : ℕ) :
    FundamentalGroup.mapOfEq (canonicalMeridianMap m) (canonicalMeridianMap_base m) positiveClass =
      complementMeridian (positiveRepresentative m) := by
  rw [FundamentalGroup.mapOfEq_apply]
  rfl

/-- Actual canonical boundary access transports the retained-phase meridian to the frozen meridian. -/
theorem canonicalBoundaryAccess_transports_phasedMeridian (m : ℕ) (j : Fin 4) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (canonicalBoundaryAccess m j) (phasedMeridianClass m j) =
      complementMeridian (positiveRepresentative m) := by
  rw [canonicalBoundaryAccess_eq_traces, basedTransport_trans]
  have hp := basedHomotopyTransportOfEq (boundaryPhaseHomotopy m j) 1
    (phasedMeridianMap_base m j) (sourceMeridianMap_base m j) positiveClass
  have hl := basedHomotopyTransportOfEq (boundaryLongitudeHomotopy m j) 1
    (sourceMeridianMap_base m j) (canonicalMeridianMap_base m) positiveClass
  change FundamentalGroup.fundamentalGroupMulEquivOfPath (boundaryLongitudeTrace m j)
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (boundaryPhaseTrace m j)
      (FundamentalGroup.mapOfEq (phasedMeridianMap m j) (phasedMeridianMap_base m j) positiveClass)) = _
  rw [boundaryPhaseTrace, boundaryLongitudeTrace, hp, hl, canonicalMeridianMap_class]
@[simp] theorem mapOfEq_rfl_apply {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) (a : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq f rfl a = FundamentalGroup.map f x a := by
  rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  rfl

@[simp] theorem boundaryNormalMap_base (m : ℕ) (j : Fin 4) : boundaryNormalMap m j 1 = boundaryPhasePoint m j := rfl

/-- Exact factorization retains the actual phase while normalizing the source basepoint. -/
theorem boundaryNormalMap_factor (m : ℕ) (j : Fin 4) :
    boundaryNormalMap m j = (phasedMeridianMap m j).comp (cutNormalDirectionMap m j) := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  change boundaryTorus (positiveRepresentative m) (cutSource m j, unitDirection (cutNormalCircleMap m j z)) =
    boundaryTorus (positiveRepresentative m) (cutSource m j, cutNormalPhase m j * cutNormalDirectionMap m j z)
  congr 1
  apply Prod.ext
  · rfl
  change unitDirection (cutNormalCircleMap m j z) =
    unitDirection (cutNormalCircleMap m j 1) *
      (unitDirection (cutNormalCircleMap m j z) * (unitDirection (cutNormalCircleMap m j 1))⁻¹)
  simp [mul_comm, mul_left_comm]

def boundaryNormalClass (m : ℕ) (j : Fin 4) : FundamentalGroup
    (KnotComplement.Complement (positiveRepresentative m)) (boundaryPhasePoint m j) :=
  FundamentalGroup.mapOfEq (boundaryNormalMap m j) (boundaryNormalMap_base m j) positiveClass

/-- The actual unnormalized boundary normal loop is the signed phased meridian. -/
theorem boundaryNormalClass_eq_phased_power (m : ℕ) (j : Fin 4) :
    boundaryNormalClass m j = phasedMeridianClass m j ^ cutExponent j := by
  have hc := FourPuncturedPlaneBasedMaps.mapOfEq_comp
    (b := (1 : Circle)) (c := (1 : Circle)) (f := cutNormalDirectionMap m j)
    (hf := cutNormalDirectionMap_one m j) (d := boundaryPhasePoint m j)
    (k := phasedMeridianMap m j) (hk := phasedMeridianMap_base m j)
  have hc' : FundamentalGroup.mapOfEq (boundaryNormalMap m j) (boundaryNormalMap_base m j) =
      (FundamentalGroup.mapOfEq (phasedMeridianMap m j) (phasedMeridianMap_base m j)).comp
        (FundamentalGroup.mapOfEq (cutNormalDirectionMap m j) (cutNormalDirectionMap_one m j)) := by
    simpa only [← boundaryNormalMap_factor] using hc
  unfold boundaryNormalClass
  rw [hc', MonoidHom.comp_apply]
  change (FundamentalGroup.mapOfEq (phasedMeridianMap m j) (phasedMeridianMap_base m j))
    (cutNormalWindingClass m j) = _
  rw [cutNormalWindingClass_eq, map_zpow]
  rfl

/-- Actual small-circle access to its retained-phase boundary point. -/
def normalBoundaryAccess (m : ℕ) (j : Fin 4) : Path (actualSmallCircleMap m j 1) (boundaryPhasePoint m j) :=
  ((longitudeContraction m j).evalAt 1).trans
    (((normalRadialHomotopy m j).evalAt 1).cast rfl (boundaryNormalMap_base m j).symm)

/-- Every step in this based equality is the trace of an actual zero-avoiding homotopy. -/
theorem normalBoundaryAccess_transports_smallCircle (m : ℕ) (j : Fin 4) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (normalBoundaryAccess m j)
      (FundamentalGroup.map (actualSmallCircleMap m j) 1 positiveClass) = boundaryNormalClass m j := by
  unfold normalBoundaryAccess
  rw [basedTransport_trans, longitudeContraction_transports]
  have h := basedHomotopyTransportOfEq (normalRadialHomotopy m j) 1 rfl (boundaryNormalMap_base m j) positiveClass
  rw [mapOfEq_rfl_apply] at h
  exact h

/-- The actual complete access from the selected small circle to the frozen canonical boundary point. -/
def smallCircleCanonicalAccess (m : ℕ) (j : Fin 4) : Path (actualSmallCircleMap m j 1)
    (exteriorInclusion (positiveRepresentative m) (boundaryPoint (positiveRepresentative m))) :=
  (normalBoundaryAccess m j).trans (canonicalBoundaryAccess m j)

/-- Actual selected small CCW circle: the explicit access identifies its signed actual meridian. -/
theorem smallCircleCanonicalAccess_transports (m : ℕ) (j : Fin 4) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (smallCircleCanonicalAccess m j)
      (FundamentalGroup.map (actualSmallCircleMap m j) 1 positiveClass) =
        complementMeridian (positiveRepresentative m) ^ cutExponent j := by
  unfold smallCircleCanonicalAccess
  rw [basedTransport_trans, normalBoundaryAccess_transports_smallCircle,
    boundaryNormalClass_eq_phased_power, map_zpow]
  exact congrArg (fun g => g ^ cutExponent j) (canonicalBoundaryAccess_transports_phasedMeridian m j)
/-- Naturality with explicit actual endpoint equalities, using the frozen native theorem. -/
theorem basedPathTransport_mapOfEq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b : X} (p : Path a b) {c d : Y} (hf : f a = c) (hg : f b = d)
    (u : FundamentalGroup X a) :
    FundamentalGroup.mapOfEq f hg (FundamentalGroup.fundamentalGroupMulEquivOfPath p u) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath ((p.map f.continuous).cast hf.symm hg.symm)
        (FundamentalGroup.mapOfEq f hf u) := by
  subst c
  subst d
  rw [mapOfEq_rfl_apply, mapOfEq_rfl_apply, Path.cast_rfl_rfl]
  exact DoubleTwistComplementInfinity.basedPathTransport_map f p u

/-- The frozen original plane access removes exactly the frozen original conjugating whisker. -/
theorem originalPlaneMeridian_transport (j : Fin 4) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (baseWhisker j) (meridianClass j) =
      FundamentalGroup.map (circleAroundMap j) 1 positiveClass := by
  let e : FundamentalGroupoid.mk planeBasePoint ≅ FundamentalGroupoid.mk (meridianPoint j) :=
    (Groupoid.isoEquivHom _ _).symm ⟦baseWhisker j⟧
  have hm : meridianClass j = e.symm.conj (FundamentalGroup.map (circleAroundMap j) 1 positiveClass) := by
    change ⟦(baseWhisker j).trans ((smallCircleLoop j).trans (baseWhisker j).symm)⟧ = _
    let b : FundamentalGroupoid.mk planeBasePoint ⟶ FundamentalGroupoid.mk (meridianPoint j) := ⟦baseWhisker j⟧
    let c : FundamentalGroupoid.mk (meridianPoint j) ⟶ FundamentalGroupoid.mk (meridianPoint j) := ⟦smallCircleLoop j⟧
    let bi : FundamentalGroupoid.mk (meridianPoint j) ⟶ FundamentalGroupoid.mk planeBasePoint := ⟦(baseWhisker j).symm⟧
    change b ≫ (c ≫ bi) = b ≫ (c ≫ bi)
    rfl
  change e.conj (meridianClass j) = _
  rw [hm, Iso.self_symm_conj]

/-- Actual original quarter-circle map, without changing the frozen loop. -/
def actualQuarterCircleMap (m : ℕ) (j : Fin 4) : C(Circle, KnotComplement.Complement (positiveRepresentative m)) :=
  (positivePlaneMap m).comp (circleAroundMap j)

@[simp] theorem actualQuarterCircleMap_base (m : ℕ) (j : Fin 4) :
    actualQuarterCircleMap m j 1 = positivePlaneMap m (meridianPoint j) := rfl

/-- The exact frozen horizontal-then-vertical original access, mapped into the actual positive complement. -/
def originalSphereAccess (m : ℕ) (j : Fin 4) :
    Path (DoubleTwistComplementInfinity.positiveChartComplementMap m (coverBasePoint m)) (actualQuarterCircleMap m j 1) :=
  ((baseWhisker j).map (positivePlaneMap m).continuous).cast (positivePlaneMap_base m).symm (actualQuarterCircleMap_base m j)

theorem originalSphereAccess_transports (m : ℕ) (j : Fin 4) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (originalSphereAccess m j) (positivePlanarMeridianClass m j) =
      FundamentalGroup.map (actualQuarterCircleMap m j) 1 positiveClass := by
  have h := basedPathTransport_mapOfEq (positivePlaneMap m) (baseWhisker j)
    (positivePlaneMap_base m) (actualQuarterCircleMap_base m j).symm (meridianClass j)
  rw [originalPlaneMeridian_transport] at h
  change (FundamentalGroup.mapOfEq (positivePlaneMap m) (actualQuarterCircleMap_base m j).symm)
    (FundamentalGroup.map (circleAroundMap j) 1 positiveClass) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (originalSphereAccess m j) (positivePlanarMeridianClass m j) at h
  have hc : (FundamentalGroup.mapOfEq (positivePlaneMap m) (actualQuarterCircleMap_base m j).symm)
      (FundamentalGroup.map (circleAroundMap j) 1 positiveClass) =
        FundamentalGroup.map (actualQuarterCircleMap m j) 1 positiveClass := by
    rw [FundamentalGroup.mapOfEq_apply]
    rfl
  exact h.symm.trans hc

/-- The actual original quarter circle shrinks through the frozen literal planar circles. -/
def actualShrinkingHomotopy (m : ℕ) (j : Fin 4) :
    (actualQuarterCircleMap m j).Homotopy (actualSmallCircleMap m j) :=
  (ContinuousMap.Homotopy.refl (positivePlaneMap m)).comp
    (circleShrinkingHomotopy j (windingRadius m j) (windingRadius_pos m j) (windingRadius_le_quarter m j))

/-- Its based trace is exactly the frozen actual planar radial access mapped into the positive sphere complement. -/
theorem actualShrinkingHomotopy_trace (m : ℕ) (j : Fin 4) : (actualShrinkingHomotopy m j).evalAt 1 =
    (radialAccess j (windingRadius m j) (windingRadius_pos m j) (windingRadius_le_quarter m j)).map (positivePlaneMap m).continuous := by
  apply Path.ext
  funext t
  rfl

theorem actualShrinkingHomotopy_transports (m : ℕ) (j : Fin 4) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath ((actualShrinkingHomotopy m j).evalAt 1)
      (FundamentalGroup.map (actualQuarterCircleMap m j) 1 positiveClass) =
        FundamentalGroup.map (actualSmallCircleMap m j) 1 positiveClass :=
  homotopy_based_transport (actualShrinkingHomotopy m j) 1 positiveClass

/-- Complete literal access: original frozen whisker, planar shrinking, tube longitude/radius, boundary phase/source. -/
def cutPeripheralWhisker (m : ℕ) (j : Fin 4) :
    Path (DoubleTwistComplementInfinity.positiveChartComplementMap m (coverBasePoint m))
      (exteriorInclusion (positiveRepresentative m) (boundaryPoint (positiveRepresentative m))) :=
  (originalSphereAccess m j).trans
    (((actualShrinkingHomotopy m j).evalAt 1).trans (smallCircleCanonicalAccess m j))

/-- The original fixed CCW cut generator equals the correctly signed actual knot meridian after the explicit access. -/
theorem positivePlanarMeridianClass_eq_actual_meridian (m : ℕ) (j : Fin 4) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (cutPeripheralWhisker m j) (positivePlanarMeridianClass m j) =
      complementMeridian (positiveRepresentative m) ^ cutExponent j := by
  unfold cutPeripheralWhisker
  rw [basedTransport_trans, originalSphereAccess_transports,
    basedTransport_trans, actualShrinkingHomotopy_transports, smallCircleCanonicalAccess_transports]

/-- Exact signs in the frozen original cut-point order [1,-1,-3,4]. -/
theorem positivePlanarMeridianClass_sign_table (m : ℕ) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (cutPeripheralWhisker m 0) (positivePlanarMeridianClass m 0) = complementMeridian (positiveRepresentative m) ∧
    FundamentalGroup.fundamentalGroupMulEquivOfPath (cutPeripheralWhisker m 1) (positivePlanarMeridianClass m 1) = (complementMeridian (positiveRepresentative m))⁻¹ ∧
    FundamentalGroup.fundamentalGroupMulEquivOfPath (cutPeripheralWhisker m 2) (positivePlanarMeridianClass m 2) = complementMeridian (positiveRepresentative m) ∧
    FundamentalGroup.fundamentalGroupMulEquivOfPath (cutPeripheralWhisker m 3) (positivePlanarMeridianClass m 3) = (complementMeridian (positiveRepresentative m))⁻¹ := by
  exact ⟨by simpa [cutExponent] using positivePlanarMeridianClass_eq_actual_meridian m 0,
    by simpa [cutExponent] using positivePlanarMeridianClass_eq_actual_meridian m 1,
    by simpa [cutExponent] using positivePlanarMeridianClass_eq_actual_meridian m 2,
    by simpa [cutExponent] using positivePlanarMeridianClass_eq_actual_meridian m 3⟩
end KnotHolonomy.Family.DoubleTwistCutMeridianComparison









