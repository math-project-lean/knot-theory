import KnotHolonomy.Handoff20261011.TargetCanonicalMeridian

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
open scoped Manifold ContDiff InnerProductSpace unitInterval

namespace KnotHolonomy.ProofExecution20261018.Task0204.ReflectionPeripheral
open KnotHolonomy.Unknotting
open KnotHolonomy.Family
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotExterior
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.TargetCanonicalMeridian
open KnotHolonomy.Handoff20261011.TargetCanonicalMeridian.Frame
open KnotHolonomy.Handoff20261011.TargetCanonicalMeridian.Annular
open KnotHolonomy.Topology.CircleFundamentalGroup
open TargetConvention

private theorem firstNormalCoordinates_zero_inner (m : ℕ) (s : Circle) :
    firstNormalCoordinates m s 0 =
      ⟪unitNormal (targetRepresentative m) s,
        TwoTermRationalNumerator.ambientPlaneMirror
          (unitNormal (sourceEndpointRepresentative m) s)⟫_ℝ := by
  rw [reflected_firstNormal_eq]
  simp [inner_add_right, inner_smul_right, unitNormal_norm]

private theorem firstNormalCoordinates_one_inner (m : ℕ) (s : Circle) :
    firstNormalCoordinates m s 1 =
      ⟪secondNormal (targetRepresentative m) s,
        TwoTermRationalNumerator.ambientPlaneMirror
          (unitNormal (sourceEndpointRepresentative m) s)⟫_ℝ := by
  rw [reflected_firstNormal_eq]
  simp [inner_add_right, inner_smul_right, real_inner_comm]

/-- Continuity is derived from the actual reflected normal fields, rather than assumed. -/
theorem reflectionPhase_continuous (m : ℕ) : Continuous (reflectionPhase m) := by
  have hmirror : Continuous (fun s : Circle =>
      TwoTermRationalNumerator.ambientPlaneMirror
        (unitNormal (sourceEndpointRepresentative m) s)) :=
    TwoTermRationalNumerator.ambientPlaneMirror.continuous.comp
      (unitNormal_contMDiff (sourceEndpointRepresentative m)).continuous
  have hzero : Continuous (fun s : Circle => firstNormalCoordinates m s 0) := by
    simp_rw [firstNormalCoordinates_zero_inner]
    exact (unitNormal_contMDiff (targetRepresentative m)).continuous.inner hmirror
  have hone : Continuous (fun s : Circle => firstNormalCoordinates m s 1) := by
    simp_rw [firstNormalCoordinates_one_inner]
    exact (secondNormal_contMDiff (targetRepresentative m)).continuous.inner hmirror
  have hcoordinates : Continuous (firstNormalCoordinates m) := by
    have hfun : firstNormalCoordinates m = fun s =>
        WithLp.toLp 2 ![firstNormalCoordinates m s 0, firstNormalCoordinates m s 1] := by
      funext s
      ext i
      fin_cases i <;> rfl
    rw [hfun]
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact hzero
    · exact hone
  exact (Complex.orthonormalBasisOneI.repr.symm.continuous.comp hcoordinates).subtype_mk _

/-- The actual normal tube with both longitudinal and meridional coordinates variable. -/
private def fullNormalAnnulusMap (K : KnotType.Representative) :
    C(PositiveTubeRadius K × TorusSource, Complement K) where
  toFun p := normalAnnulusMap K p.2.1 (p.1, p.2.2)
  continuous_toFun := by
    have hcoordinates : Continuous (fun p : PositiveTubeRadius K × TorusSource =>
        (normalAnnulusCoordinates K (p.1, p.2.2)).val) :=
      continuous_subtype_val.comp ((normalAnnulusCoordinates K).continuous.comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
    exact ((tubeMap_contMDiff K).continuous.comp
      ((continuous_fst.comp continuous_snd).prodMk hcoordinates)).subtype_mk _

/-- Longitude cylinder in the original source tube followed by literal reflection. -/
private def reflectedLongitudeAnnulusMap (m : ℕ) :
    C(PositiveTubeRadius (sourceEndpointRepresentative m) × Circle,
      Complement (targetRepresentative m)) where
  toFun p := sourceEndpointTargetComplementDiffeomorph m
    (normalAnnulusMap (sourceEndpointRepresentative m) p.2 (p.1, 1))
  continuous_toFun := by
    have hcoordinates : Continuous (fun p :
        PositiveTubeRadius (sourceEndpointRepresentative m) × Circle =>
        (normalAnnulusCoordinates (sourceEndpointRepresentative m) (p.1, (1 : Circle))).val) :=
      continuous_subtype_val.comp
        ((normalAnnulusCoordinates (sourceEndpointRepresentative m)).continuous.comp
          (continuous_fst.prodMk continuous_const))
    have hnormal : Continuous (fun p :
        PositiveTubeRadius (sourceEndpointRepresentative m) × Circle =>
        normalAnnulusMap (sourceEndpointRepresentative m) p.2 (p.1, (1 : Circle))) := by
      have hambient : Continuous (fun p :
          PositiveTubeRadius (sourceEndpointRepresentative m) × Circle =>
          tubeMap (sourceEndpointRepresentative m)
            (p.2, (normalAnnulusCoordinates (sourceEndpointRepresentative m)
              (p.1, (1 : Circle))).val)) :=
        (tubeMap_contMDiff (sourceEndpointRepresentative m)).continuous.comp
          (continuous_snd.prodMk hcoordinates)
      exact hambient.subtype_mk _
    exact (sourceEndpointTargetComplementDiffeomorph m).toHomeomorph.continuous.comp hnormal

/-- Actual phase normalized only at the frozen basepoint. Its winding is unrestricted. -/
private def normalizedReflectionPhase (m : ℕ) (s : Circle) : Circle :=
  reflectionPhase m s * (reflectionPhase m 1)⁻¹

private theorem normalizedReflectionPhase_one (m : ℕ) :
    normalizedReflectionPhase m 1 = 1 := by
  simp [normalizedReflectionPhase]

private theorem normalizedReflectionPhase_continuous (m : ℕ) :
    Continuous (normalizedReflectionPhase m) :=
  (reflectionPhase_continuous m).mul continuous_const

/-- A genuine torus loop with literal positive core projection, retaining any frame winding. -/
def reflectionLongitudeLoop (m : ℕ) : Path ((1, 1) : TorusSource) (1, 1) where
  toFun t := (positiveLoop t, normalizedReflectionPhase m (positiveLoop t))
  continuous_toFun := positiveLoop.continuous.prodMk
    ((normalizedReflectionPhase_continuous m).comp positiveLoop.continuous)
  source' := by simp [normalizedReflectionPhase_one]
  target' := by simp [normalizedReflectionPhase_one]

/-- The resulting target boundary class is made from the actual reflected framing. -/
def reflectionLongitudeClass (m : ℕ) : TorusGroup :=
  FundamentalGroup.fromPath ⟦reflectionLongitudeLoop m⟧

/-- Its longitudinal degree is computed from the literal projection, with no winding premise. -/
theorem reflectionLongitudeClass_core (m : ℕ) :
    (torusDeckEquiv (reflectionLongitudeClass m)).toAdd.2 = 1 := by
  have hprojection : Path.Homotopic.projLeft (reflectionLongitudeClass m).toPath =
      positiveClass := by
    change Path.Homotopic.Quotient.mk ((reflectionLongitudeLoop m).map continuous_fst) =
      Path.Homotopic.Quotient.mk positiveLoop
    congr 1
  change (circlePi1EquivInt
    (Path.Homotopic.projLeft (reflectionLongitudeClass m).toPath)).toAdd = 1
  rw [hprojection, positive_generator_normalization]
  rfl

private def normalizedTargetLongitudeMap (m : ℕ) :
    C(Circle, Complement (targetRepresentative m)) where
  toFun s := boundaryToComplement (targetRepresentative m)
    (s, normalizedReflectionPhase m s)
  continuous_toFun := (boundaryToComplement_continuous (targetRepresentative m)).comp
    (continuous_id.prodMk (normalizedReflectionPhase_continuous m))

private theorem normalizedTargetLongitudeMap_one (m : ℕ) :
    exteriorInclusion (targetRepresentative m) (boundaryPoint (targetRepresentative m)) =
      normalizedTargetLongitudeMap m 1 := by
  change boundaryToComplement (targetRepresentative m) (1, 1) =
    boundaryToComplement (targetRepresentative m) (1, normalizedReflectionPhase m 1)
  rw [normalizedReflectionPhase_one]

/-- The radius and phase cylinder has precisely the previously fixed basepoint motion. -/
private def reflectedLongitudeTargetHomotopy (m : ℕ) :
    (radiusCircleMap (reflectedLongitudeAnnulusMap m) (sourceCommonRadiusPoint m)).Homotopy
      (normalizedTargetLongitudeMap m) where
  toFun p := fullNormalAnnulusMap (targetRepresentative m)
    (radialPath (targetCommonRadiusPoint m)
      (canonicalTubeRadiusPoint (targetRepresentative m)) p.1,
      (p.2, Circle.path (reflectionPhase m 1) 1 p.1 * normalizedReflectionPhase m p.2))
  continuous_toFun := (fullNormalAnnulusMap (targetRepresentative m)).continuous.comp
    (((radialPath (targetCommonRadiusPoint m)
      (canonicalTubeRadiusPoint (targetRepresentative m))).continuous.comp continuous_fst).prodMk
        (continuous_snd.prodMk
          (((Circle.path (reflectionPhase m 1) 1).continuous.comp continuous_fst).mul
            ((normalizedReflectionPhase_continuous m).comp continuous_snd))))
  map_zero_left s := by
    simp only [Path.source]
    apply Subtype.ext
    change tubeMap (targetRepresentative m)
      (s, commonMeridianRadius m • circleCoordinates
        (reflectionPhase m 1 * normalizedReflectionPhase m s)) =
      TwoTermRationalNumerator.spherePlaneMirror
        (tubeMap (sourceEndpointRepresentative m)
          (s, commonMeridianRadius m • circleCoordinates (1 : Circle)))
    simpa [normalizedReflectionPhase, mul_comm, mul_left_comm, mul_assoc] using
      tube_circle_mirror m s 1 (commonMeridianRadius m)
  map_one_left s := by
    simp only [Path.target, one_mul]
    rfl

private theorem reflectedLongitudeTargetHomotopy_basepoint (m : ℕ) :
    ((reflectedLongitudeTargetHomotopy m).evalAt 1).cast rfl
      (normalizedTargetLongitudeMap_one m) = targetPhaseRadialPath m := by
  apply Path.ext
  funext t
  change normalAnnulusMap (targetRepresentative m) 1
      (radialPath (targetCommonRadiusPoint m)
        (canonicalTubeRadiusPoint (targetRepresentative m)) t,
        Circle.path (reflectionPhase m 1) 1 t * normalizedReflectionPhase m 1) =
    normalAnnulusMap (targetRepresentative m) 1
      (radialPath (targetCommonRadiusPoint m)
        (canonicalTubeRadiusPoint (targetRepresentative m)) t,
        Circle.path (reflectionPhase m 1) 1 t)
  rw [normalizedReflectionPhase_one, mul_one]

private theorem normalized_target_loop (m : ℕ) :
    (positiveLoop.map (normalizedTargetLongitudeMap m).continuous).cast
      (normalizedTargetLongitudeMap_one m) (normalizedTargetLongitudeMap_one m) =
    (reflectionLongitudeLoop m).map (boundaryToComplement_continuous (targetRepresentative m)) := by
  apply Path.ext
  funext t
  rfl

private theorem reflected_common_longitude_homotopic (m : ℕ) :
    (annularPositiveLoop (reflectedLongitudeAnnulusMap m) (sourceCommonRadiusPoint m)).Homotopic
      (((targetPhaseRadialPath m).trans
        ((reflectionLongitudeLoop m).map
          (boundaryToComplement_continuous (targetRepresentative m)))).trans
        (targetPhaseRadialPath m).symm) := by
  have h := (free_homotopy_loop_conjugation
    (reflectedLongitudeTargetHomotopy m) positiveLoop).pathCast rfl rfl
  rw [Path.cast_trans _ _ rfl (normalizedTargetLongitudeMap_one m) rfl,
    Path.cast_trans _ _ rfl (normalizedTargetLongitudeMap_one m)
      (normalizedTargetLongitudeMap_one m), Path.cast_symm] at h
  rw [reflectedLongitudeTargetHomotopy_basepoint, normalized_target_loop] at h
  exact h

private theorem reflected_longitude_boundary_loop (m : ℕ) :
    annularPositiveLoop (reflectedLongitudeAnnulusMap m)
      (canonicalTubeRadiusPoint (sourceEndpointRepresentative m)) =
    (complementFramedLongitudeLoop (sourceEndpointRepresentative m)).map
      (sourceEndpointTargetComplementDiffeomorph m).toHomeomorph.continuous := by
  apply Path.ext
  funext t
  rfl

private theorem reflected_longitude_joining_path (m : ℕ) :
    mappedAnnularJoiningPath (reflectedLongitudeAnnulusMap m)
      (canonicalTubeRadiusPoint (sourceEndpointRepresentative m)) (sourceCommonRadiusPoint m) 1 =
    reflectedSourceRadialPath m := by
  apply Path.ext
  funext t
  change sourceEndpointTargetComplementDiffeomorph m
      (normalAnnulusMap (sourceEndpointRepresentative m) ((Circle.path 1 1) t)
        (radialPath (canonicalTubeRadiusPoint (sourceEndpointRepresentative m))
          (sourceCommonRadiusPoint m) t, 1)) =
    sourceEndpointTargetComplementDiffeomorph m
      (normalAnnulusMap (sourceEndpointRepresentative m) 1
        (radialPath (canonicalTubeRadiusPoint (sourceEndpointRepresentative m))
          (sourceCommonRadiusPoint m) t, (Circle.path 1 1) t))
  rw [Circle.path_self]
  rfl

/-- The two actual cylinders use exactly the unchanged canonical joining path. -/
theorem canonical_reflected_longitude_homotopic (m : ℕ) :
    ((complementFramedLongitudeLoop (sourceEndpointRepresentative m)).map
      (sourceEndpointTargetComplementDiffeomorph m).toHomeomorph.continuous).Homotopic
      (((canonicalMeridianJoiningPath m).trans
        ((reflectionLongitudeLoop m).map
          (boundaryToComplement_continuous (targetRepresentative m)))).trans
        (canonicalMeridianJoiningPath m).symm) := by
  have hzero := annularPositiveLoop_radius_homotopic (reflectedLongitudeAnnulusMap m)
    (canonicalTubeRadiusPoint (sourceEndpointRepresentative m)) (sourceCommonRadiusPoint m)
  rw [reflected_longitude_joining_path] at hzero
  have h := glue_conjugation_homotopies
    (reflectedSourceRadialPath m) (targetPhaseRadialPath m) _ _
    ((reflectionLongitudeLoop m).map
      (boundaryToComplement_continuous (targetRepresentative m)))
    hzero (reflected_common_longitude_homotopic m)
  rw [reflected_longitude_boundary_loop] at h
  exact h

/-- Literal reflection sends the original framed longitude to this actual target boundary class. -/
theorem reflectionLongitudeClass_boundary (m : ℕ) :
    boundaryComplementHom (targetRepresentative m) (reflectionLongitudeClass m) =
      canonicalEndpointTargetGroupEquiv m
        (complementFramedLongitude (sourceEndpointRepresentative m)) := by
  symm
  change FundamentalGroup.fundamentalGroupMulEquivOfPath (canonicalMeridianJoiningPath m)
      (FundamentalGroup.fromPath ⟦(complementFramedLongitudeLoop (sourceEndpointRepresentative m)).map
        (sourceEndpointTargetComplementDiffeomorph m).toHomeomorph.continuous⟧) =
    FundamentalGroup.fromPath ⟦(reflectionLongitudeLoop m).map
      (boundaryToComplement_continuous (targetRepresentative m))⟧
  exact fundamental_group_transport_of_conjugation _ _ _
    (canonical_reflected_longitude_homotopic m)

/-- The required witness is produced from actual frames and the fixed canonical joining path. -/
theorem canonicalEndpointTargetGroupEquiv_framedLongitude_boundary (m : ℕ) :
    ∃ q : TorusGroup, (torusDeckEquiv q).toAdd.2 = 1 ∧
      boundaryComplementHom (targetRepresentative m) q =
        canonicalEndpointTargetGroupEquiv m
          (complementFramedLongitude (sourceEndpointRepresentative m)) := by
  exact ⟨reflectionLongitudeClass m, reflectionLongitudeClass_core m,
    reflectionLongitudeClass_boundary m⟩

/-- Every actual source endpoint boundary class has target boundary support with unchanged core.
The meridional twist is produced algebraically from the actual reflection, not assumed. -/
theorem canonicalEndpointTargetGroupEquiv_boundary (m : ℕ) (q : TorusGroup) :
    ∃ q' : TorusGroup,
      (torusDeckEquiv q').toAdd.2 = (torusDeckEquiv q).toAdd.2 ∧
      boundaryComplementHom (targetRepresentative m) q' =
        canonicalEndpointTargetGroupEquiv m
          (boundaryComplementHom (sourceEndpointRepresentative m) q) := by
  let a : ℤ := (torusDeckEquiv q).toAdd.1
  let b : ℤ := (torusDeckEquiv q).toAdd.2
  refine ⟨torusMeridianClass ^ (-a) * reflectionLongitudeClass m ^ b, ?_, ?_⟩
  · change (torusDeckEquiv
      (torusMeridianClass ^ (-a) * reflectionLongitudeClass m ^ b)).toAdd.2 = b
    rw [map_mul, map_zpow, map_zpow, torusDeckEquiv_meridian]
    change ((-a) • ((1 : ℤ), 0) +
      b • (torusDeckEquiv (reflectionLongitudeClass m)).toAdd).2 = b
    simp [reflectionLongitudeClass_core]
  · have hsource : boundaryComplementHom (sourceEndpointRepresentative m) q =
        complementMeridian (sourceEndpointRepresentative m) ^ a *
          complementFramedLongitude (sourceEndpointRepresentative m) ^ b := by
      have h := congrArg (boundaryComplementHom (sourceEndpointRepresentative m))
        (torusClass_eq_generator_powers q)
      simpa only [map_mul, map_zpow, complementMeridian, complementFramedLongitude, a, b] using h
    calc
      boundaryComplementHom (targetRepresentative m)
          (torusMeridianClass ^ (-a) * reflectionLongitudeClass m ^ b) =
        complementMeridian (targetRepresentative m) ^ (-a) *
          (canonicalEndpointTargetGroupEquiv m
            (complementFramedLongitude (sourceEndpointRepresentative m))) ^ b := by
        rw [map_mul, map_zpow, map_zpow, reflectionLongitudeClass_boundary]
        rfl
      _ = canonicalEndpointTargetGroupEquiv m
          (complementMeridian (sourceEndpointRepresentative m) ^ a *
            complementFramedLongitude (sourceEndpointRepresentative m) ^ b) := by
        rw [map_mul, map_zpow, map_zpow, canonicalEndpointTargetGroupEquiv_meridian]
        simp only [zpow_neg, inv_zpow]
      _ = canonicalEndpointTargetGroupEquiv m
          (boundaryComplementHom (sourceEndpointRepresentative m) q) :=
        congrArg (canonicalEndpointTargetGroupEquiv m) hsource.symm
#check reflectionPhase_continuous
#print axioms reflectionPhase_continuous
#print reflectionPhase_continuous
#check reflectionLongitudeClass_core
#print axioms reflectionLongitudeClass_core
#print reflectionLongitudeClass_core
#check canonical_reflected_longitude_homotopic
#print axioms canonical_reflected_longitude_homotopic
#print canonical_reflected_longitude_homotopic
#check reflectionLongitudeClass_boundary
#print axioms reflectionLongitudeClass_boundary
#print reflectionLongitudeClass_boundary
#check canonicalEndpointTargetGroupEquiv_framedLongitude_boundary
#print axioms canonicalEndpointTargetGroupEquiv_framedLongitude_boundary
#print canonicalEndpointTargetGroupEquiv_framedLongitude_boundary

#check canonicalEndpointTargetGroupEquiv_boundary
#print axioms canonicalEndpointTargetGroupEquiv_boundary
#print canonicalEndpointTargetGroupEquiv_boundary

end KnotHolonomy.ProofExecution20261018.Task0204.ReflectionPeripheral
