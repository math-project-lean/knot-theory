import KnotHolonomy.Handoff20261011.TargetActualMeridian
import KnotHolonomy.Family.KnotExteriorPolarCoordinates
import KnotHolonomy.ProofContracts20261013.RepresentationPreferredLongitude
import KnotHolonomy.ProofExecution20261018.Task0204ReflectionPeripheral
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
First core component of original 02.04 boundary transport.
This is the first nine existing declarations through the actual clock-loop
class. Six actual downstream APIs are exported;
all proof bodies are extracted unchanged. The original full Goal is not
claimed by this foundation. Relative diagnostic files are written only in
ROOT's fresh ownedrun/src working directory during its authorized compile.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
open scoped Manifold ContDiff

namespace KnotHolonomy.ProofExecution20261018.Task0204.PreferredBoundaryTransport
open KnotHolonomy.Unknotting
open KnotHolonomy.Family
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.TargetActualMeridian
open KnotHolonomy.Handoff20261011.TargetConvention

#eval do
  IO.FS.createDirAll "_tmp_boundary_geometry_core"
  IO.FS.writeFile "_tmp_boundary_geometry_core/stage_00.txt" "ELAB_STAGE_00_IMPORTS_AND_OPTIONS\n"
  IO.println "ELAB_STAGE_00_IMPORTS_AND_OPTIONS"
  (← IO.getStdout).flush

/-- Abstract typed geometric step: the actual wrapper below supplies its core action.
Keeping e abstract prevents unfolding the large movie while checking continuity. -/
private theorem uniform_tube_radius_of_core_action
    (K L : KnotType.Representative) (e : C(KnotType.S3, KnotType.S3))
    (σ : Circle → Circle) (hpoint : ∀ z : Circle, e (K z) = L (σ z))
    (b : ℝ) (hb : 0 < b) (hbK : b ≤ tubeRadius K) :
    ∃ r : ℝ, 0 < r ∧ r ≤ b ∧ r ≤ tubeRadius K ∧
      ∀ (z : Circle) (v : E2), ‖v‖ ≤ r →
        e (tubeMap K (z, v)) ∈ (tubeImageOpen L : Set KnotType.S3) := by
  let T : C(Source, KnotType.S3) := ⟨tubeMap K, (tubeMap_contMDiff K).continuous⟩
  let f : C(Source, KnotType.S3) := e.comp T
  let U : Set Source := f ⁻¹' (tubeImageOpen L : Set KnotType.S3)
  have hU : IsOpen U := (tubeImageOpen L).isOpen.preimage f.continuous
  have hzero : zeroSection ⊆ U := by
    rintro _ ⟨z, rfl⟩
    change e (tubeMap K (z, 0)) ∈ (tubeImageOpen L : Set KnotType.S3)
    rw [tubeMap_zero, hpoint]
    exact knotImage_subset_tubeImage L ⟨_, rfl⟩
  obtain ⟨a, ha, hgood⟩ := zeroSection_isCompact.exists_thickening_subset_open hU hzero
  let r : ℝ := min a b / 2
  have hmin : 0 < min a b := lt_min ha hb
  have hr : 0 < r := half_pos hmin
  have hra : r < a := (half_lt_self hmin).trans_le (min_le_left a b)
  have hrb : r ≤ b := (half_le_self hmin.le).trans (min_le_right a b)
  refine ⟨r, hr, hrb, hrb.trans hbK, ?_⟩
  intro z v hv
  exact hgood (mem_zeroSection_thickening (z, v) a (lt_of_le_of_lt hv hra))

#eval do
  IO.FS.createDirAll "_tmp_boundary_geometry_core"
  IO.FS.writeFile "_tmp_boundary_geometry_core/stage_01.txt" "ELAB_STAGE_01_TYPED_UNIFORM_GEOMETRY\n"
  IO.println "ELAB_STAGE_01_TYPED_UNIFORM_GEOMETRY"
  (← IO.getStdout).flush

/-- The only core-action instance here is the original actual movie and clock. -/
theorem exists_actual_movie_uniform_tube_radius (m : ℕ) (hm : 2 ≤ m) :
    ∃ r : ℝ, 0 < r ∧ r ≤ (actualComparisonSourceRadius m hm : ℝ) ∧
      r ≤ tubeRadius (OrientedDoubleTwistEmbedding.actualRepresentative m) ∧
      ∀ (s : Circle) (v : E2), ‖v‖ ≤ r →
        actualEndpointSphereDiffeomorph m hm
          (tubeMap (OrientedDoubleTwistEmbedding.actualRepresentative m) (s, v)) ∈
            (tubeImageOpen (sourceEndpointRepresentative m) : Set KnotType.S3) := by
  let e : C(KnotType.S3, KnotType.S3) :=
    ⟨actualEndpointSphereDiffeomorph m hm,
      (actualEndpointSphereDiffeomorph m hm).toHomeomorph.continuous⟩
  exact uniform_tube_radius_of_core_action _ _ e (TwoBoxSourceClock.sourceDiffeomorph m)
    (actualEndpointSphereDiffeomorph_pointwise m hm)
    (actualComparisonSourceRadius m hm) (actualComparisonSourceRadius m hm).property.1
    (actualComparisonSourceRadius m hm).property.2

#eval do
  IO.FS.createDirAll "_tmp_boundary_geometry_core"
  IO.FS.writeFile "_tmp_boundary_geometry_core/stage_02.txt" "ELAB_STAGE_02_ACTUAL_UNIFORM_WRAPPER\n"
  IO.println "ELAB_STAGE_02_ACTUAL_UNIFORM_WRAPPER"
  (← IO.getStdout).flush

open KnotHolonomy.Family.KnotExteriorRetraction
open KnotHolonomy.Family.KnotExteriorPolarCoordinates
open KnotHolonomy.Family.KnotExterior
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.Topology.CircleFundamentalGroup

/-- The existing actual polar inverse supplies the original torus parameters. -/
def tubeTorusMap (K : KnotType.Representative) : C(↥(tubePart K), TorusSource) where
  toFun p := (polarInverse K
    ⟨(tubeCoordinates K p : Source), tubeCoordinates_nonzero K p⟩).1
  continuous_toFun := by
    have hc : Continuous (fun p : ↥(tubePart K) => (tubeCoordinates K p : Source)) :=
      continuous_subtype_val.comp (tubeCoordinates_continuous K)
    have hp : Continuous (fun p : ↥(tubePart K) =>
        (⟨(tubeCoordinates K p : Source), tubeCoordinates_nonzero K p⟩ : PuncturedSource)) :=
      hc.subtype_mk _
    exact continuous_fst.comp ((polarInverse_contMDiff K).continuous.comp hp)

private theorem tubeTorusMap_core (K : KnotType.Representative) (p : ↥(tubePart K)) :
    (tubeTorusMap K p).1 = (tubeCoordinates K p : Source).1 := rfl

theorem tubeDeformation_one_eq_boundary (K : KnotType.Representative)
    (p : ↥(tubePart K)) :
    tubeDeformation K 1 p = boundaryToComplement K (tubeTorusMap K p) := by
  apply Subtype.ext
  change tubeMap K ((tubeCoordinates K p : Source).1,
      radialVector (tubeRadius K) 1 (tubeCoordinates K p : Source).2) =
    tubeMap K ((tubeCoordinates K p : Source).1,
      tubeRadius K • circleCoordinates
        (polarAngle ⟨(tubeCoordinates K p : Source).2, tubeCoordinates_nonzero K p⟩))
  apply congrArg (tubeMap K)
  apply Prod.ext
  · rfl
  · rw [circleCoordinates_polarAngle]
    have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    simp only [radialVector, radialLength, h1, sub_self, zero_mul, zero_add, one_mul,
      div_eq_mul_inv, smul_smul]

#eval do
  IO.FS.createDirAll "_tmp_boundary_geometry_core"
  IO.FS.writeFile "_tmp_boundary_geometry_core/stage_02A.txt" "ELAB_STAGE_02A_POLAR_CONVERTER\n"
  IO.println "ELAB_STAGE_02A_POLAR_CONVERTER"
  (← IO.getStdout).flush

theorem actual_sourceDiffeomorph_one (m : ℕ) :
    TwoBoxSourceClock.sourceDiffeomorph m 1 = 1 := by
  have hzero : TwoBoxSourceClock.angleClock m 0 = 0 := by
    simp [TwoBoxSourceClock.angleClock]
  simpa only [Circle.exp_zero, hzero] using TwoBoxSourceClock.sourceDiffeomorph_exp m 0

def actualClockLoop (m : ℕ) : Path (1 : Circle) 1 :=
  (positiveLoop.map (TwoBoxSourceClock.sourceDiffeomorph m).toHomeomorph.continuous).cast
    (actual_sourceDiffeomorph_one m).symm
    (actual_sourceDiffeomorph_one m).symm

/-- Explicit endpoint-fixed straightening of the actual positive angular lift. -/
theorem actualClockLoop_homotopic (m : ℕ) :
    (actualClockLoop m).Homotopic positiveLoop := by
  have hzero : TwoBoxSourceClock.angleClock m 0 = 0 := by
    simp [TwoBoxSourceClock.angleClock]
  have hperiod : TwoBoxSourceClock.angleClock m (2 * Real.pi) = 2 * Real.pi := by
    simpa only [zero_add, hzero] using TwoBoxSourceClock.angleClock_add_two_pi m 0
  have ha : Continuous (TwoBoxSourceClock.angleClock m) :=
    continuous_iff_continuousAt.mpr (fun x =>
      (TwoBoxSourceClock.angleClock_hasDerivAt m x).continuousAt)
  have htime : Continuous (fun q : unitInterval × unitInterval => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hloop : Continuous (fun q : unitInterval × unitInterval => (q.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  refine ⟨{
    toFun := fun q => Circle.exp ((1 - (q.1 : ℝ)) *
      TwoBoxSourceClock.angleClock m (2 * Real.pi * (q.2 : ℝ)) +
        (q.1 : ℝ) * (2 * Real.pi * (q.2 : ℝ)))
    continuous_toFun := Circle.exp.continuous.comp
      (((continuous_const.sub htime).mul (ha.comp (continuous_const.mul hloop))).add
        (htime.mul (continuous_const.mul hloop)))
    map_zero_left := fun t => by
      change Circle.exp ((1 - (0 : ℝ)) *
        TwoBoxSourceClock.angleClock m (2 * Real.pi * (t : ℝ)) +
          (0 : ℝ) * (2 * Real.pi * (t : ℝ))) =
        TwoBoxSourceClock.sourceDiffeomorph m (positiveLoop t)
      rw [positiveLoop_apply, TwoBoxSourceClock.sourceDiffeomorph_exp]
      simp only [sub_zero, one_mul, zero_mul, add_zero]
    map_one_left := fun t => by
      change Circle.exp ((1 - (1 : ℝ)) *
        TwoBoxSourceClock.angleClock m (2 * Real.pi * (t : ℝ)) +
          (1 : ℝ) * (2 * Real.pi * (t : ℝ))) = Circle.exp (2 * Real.pi * (t : ℝ))
      simp only [sub_self, zero_mul, zero_add, one_mul]
    prop' := fun time t ht => by
      rcases ht with ht | ht
      · subst t
        change Circle.exp ((1 - (time : ℝ)) *
          TwoBoxSourceClock.angleClock m (2 * Real.pi * (0 : ℝ)) +
            (time : ℝ) * (2 * Real.pi * (0 : ℝ))) = actualClockLoop m (0 : unitInterval)
        rw [(actualClockLoop m).source]
        simp only [mul_zero, hzero, add_zero, Circle.exp_zero]
      · have ht1 : t = 1 := Set.mem_singleton_iff.mp ht
        subst t
        change Circle.exp ((1 - (time : ℝ)) *
          TwoBoxSourceClock.angleClock m (2 * Real.pi * (1 : ℝ)) +
            (time : ℝ) * (2 * Real.pi * (1 : ℝ))) = actualClockLoop m (1 : unitInterval)
        rw [(actualClockLoop m).target]
        simp only [mul_one, hperiod]
        have hangle : (1 - (time : ℝ)) * (2 * Real.pi) +
            (time : ℝ) * (2 * Real.pi) = 2 * Real.pi := by ring
        rw [hangle]
        simp
  }⟩

private theorem actualClockLoop_class (m : ℕ) :
    FundamentalGroup.fromPath ⟦actualClockLoop m⟧ = positiveClass := by
  change Path.Homotopic.Quotient.mk (actualClockLoop m) =
    Path.Homotopic.Quotient.mk positiveLoop
  exact Path.Homotopic.Quotient.eq.mpr (actualClockLoop_homotopic m)

#eval do
  IO.FS.createDirAll "_tmp_boundary_geometry_core"
  IO.FS.writeFile "_tmp_boundary_geometry_core/stage_02B.txt" "ELAB_STAGE_02B_ACTUAL_CLOCK_POSITIVE_LOOP\n"
  IO.println "ELAB_STAGE_02B_ACTUAL_CLOCK_POSITIVE_LOOP"
  (← IO.getStdout).flush

#check exists_actual_movie_uniform_tube_radius
#check tubeTorusMap
#check tubeDeformation_one_eq_boundary
#check actualClockLoop
#check actual_sourceDiffeomorph_one
#check actualClockLoop_homotopic
#print axioms exists_actual_movie_uniform_tube_radius
#print axioms tubeTorusMap
#print axioms tubeDeformation_one_eq_boundary
#print axioms actualClockLoop
#print axioms actual_sourceDiffeomorph_one
#print axioms actualClockLoop_homotopic
#print exists_actual_movie_uniform_tube_radius
#print tubeTorusMap
#print tubeDeformation_one_eq_boundary
#print actualClockLoop
#print actual_sourceDiffeomorph_one
#print actualClockLoop_homotopic

end KnotHolonomy.ProofExecution20261018.Task0204.PreferredBoundaryTransport
