import KnotHolonomy.Topology.FourPuncturedPlane
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-! Actual topology of a single collinear puncture, for the leaves of the
recursive van Kampen decomposition. The circle equivalence is derived from
an actual polar-coordinate homeomorphism and contraction of positive radii. -/

noncomputable section
open Set Function
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Topology.FourPuncturedPlaneSinglePoint

open KnotHolonomy.Family.DoubleTwistOverlapRetraction
open FourPuncturedPlane CircleFundamentalGroup

def singlePuncture (a : ℝ) : Plane := ![a, 0]
abbrev SinglePlane (a : ℝ) := ↥(({singlePuncture a} : Set Plane)ᶜ)
abbrev NonzeroComplex := ↥(({0} : Set ℂ)ᶜ)
abbrev PositiveRadius := ↥(Ioi (0 : ℝ))

def displacement (a : ℝ) (p : SinglePlane a) : ℂ :=
  ((p.val 0 - a : ℝ) : ℂ) + (p.val 1 : ℂ) * Complex.I

theorem displacement_ne_zero (a : ℝ) (p : SinglePlane a) : displacement a p ≠ 0 := by
  intro h
  apply p.property
  apply mem_singleton_iff.mpr
  have hx := congrArg Complex.re h
  have hy := congrArg Complex.im h
  simp [displacement] at hx hy
  ext k
  fin_cases k <;> simp [singlePuncture] <;> linarith

def toNonzero (a : ℝ) (p : SinglePlane a) : NonzeroComplex :=
  ⟨displacement a p, by simpa using displacement_ne_zero a p⟩

def fromNonzero (a : ℝ) (z : NonzeroComplex) : SinglePlane a :=
  ⟨![a + z.val.re, z.val.im], by
    intro h
    have he := mem_singleton_iff.mp h
    have hx := congrFun he 0
    have hy := congrFun he 1
    apply z.property
    apply mem_singleton_iff.mpr
    apply Complex.ext
    · simpa [singlePuncture] using hx
    · simpa [singlePuncture] using hy⟩

/-- Actual translation and coordinate identification with the punctured complex plane. -/
def singlePlaneNonzeroHomeomorph (a : ℝ) : SinglePlane a ≃ₜ NonzeroComplex where
  toFun := toNonzero a
  invFun := fromNonzero a
  left_inv p := by
    apply Subtype.ext
    ext k
    fin_cases k <;> simp [fromNonzero, toNonzero, displacement]
  right_inv z := by
    apply Subtype.ext
    apply Complex.ext <;> simp [fromNonzero, toNonzero, displacement]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (Complex.continuous_ofReal.comp
      (((continuous_apply 0).comp continuous_subtype_val).sub continuous_const)).add
      ((Complex.continuous_ofReal.comp
        ((continuous_apply 1).comp continuous_subtype_val)).mul continuous_const)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    fin_cases k
    · change Continuous (fun z : NonzeroComplex => a + z.val.re)
      exact continuous_const.add (Complex.continuous_re.comp continuous_subtype_val)
    · change Continuous (fun z : NonzeroComplex => z.val.im)
      exact Complex.continuous_im.comp continuous_subtype_val

/-- The genuine single-puncture plane is circle times positive radial distance. -/
def polarHomeomorph (a : ℝ) : SinglePlane a ≃ₜ (Circle × PositiveRadius) :=
  (singlePlaneNonzeroHomeomorph a).trans (homeomorphUnitSphereProd ℂ)

def quarterRadius : PositiveRadius := ⟨meridianRadius, by norm_num [meridianRadius]⟩

def quarterInclusion : C(Circle, Circle × PositiveRadius) :=
  ⟨fun z => (z, quarterRadius), continuous_id.prodMk continuous_const⟩

def circleProjection : C(Circle × PositiveRadius, Circle) :=
  ⟨Prod.fst, continuous_fst⟩

/-- Actual radial interpolation preserves positive radius throughout. -/
def productDeformation (tp : unitInterval × (Circle × PositiveRadius)) :
    Circle × PositiveRadius :=
  (tp.2.1, ⟨(1 - (tp.1 : ℝ)) * tp.2.2.val + (tp.1 : ℝ) * meridianRadius, by
    exact (convex_Ioi (𝕜 := ℝ) (0 : ℝ)) tp.2.2.property quarterRadius.property
      (sub_nonneg.mpr tp.1.property.2) tp.1.property.1 (by ring)⟩)

def productDeformationHomotopy :
    (ContinuousMap.id (Circle × PositiveRadius)).Homotopy
      (quarterInclusion.comp circleProjection) where
  toFun := productDeformation
  continuous_toFun := by
    apply Continuous.prodMk
    · exact continuous_fst.comp continuous_snd
    · apply Continuous.subtype_mk
      have ht : Continuous (fun tp : unitInterval × (Circle × PositiveRadius) => (tp.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hr : Continuous (fun tp : unitInterval × (Circle × PositiveRadius) => tp.2.2.val) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
      exact ((continuous_const.sub ht).mul hr).add (ht.mul continuous_const)
  map_zero_left p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      simp [productDeformation]
  map_one_left p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      simp [productDeformation, quarterInclusion, circleProjection, quarterRadius]

theorem productDeformation_quarter_fixed (t : unitInterval) (z : Circle) :
    productDeformation (t, quarterInclusion z) = quarterInclusion z := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (1 - (t : ℝ)) * meridianRadius + (t : ℝ) * meridianRadius = meridianRadius
    ring

def productCircleHomotopyEquiv :
    ContinuousMap.HomotopyEquiv Circle (Circle × PositiveRadius) where
  toFun := quarterInclusion
  invFun := circleProjection
  left_inv := by
    have he : circleProjection.comp quarterInclusion = ContinuousMap.id Circle := rfl
    rw [he]
  right_inv := ⟨productDeformationHomotopy.symm⟩

/-- Actual small-circle inclusion in the actual singly punctured plane. -/
def singleCircleMap (a : ℝ) : C(Circle, SinglePlane a) :=
  ((polarHomeomorph a).symm : C(Circle × PositiveRadius, SinglePlane a)).comp quarterInclusion

@[simp] theorem singleCircleMap_val (a : ℝ) (z : Circle) :
    (singleCircleMap a z : Plane) =
      ![a + meridianRadius * (z : ℂ).re, meridianRadius * (z : ℂ).im] := by
  change ![a + (meridianRadius • (z : ℂ)).re, (meridianRadius • (z : ℂ)).im] = _
  ext k
  fin_cases k <;> simp

def singleBasePoint (a : ℝ) : SinglePlane a := singleCircleMap a 1

@[simp] theorem singleBasePoint_val (a : ℝ) :
    (singleBasePoint a : Plane) = ![a + meridianRadius, 0] := by
  simp [singleBasePoint]

/-- The actual single-puncture space is homotopy equivalent to its small circle. -/
def singleCircleHomotopyEquiv (a : ℝ) : ContinuousMap.HomotopyEquiv Circle (SinglePlane a) :=
  productCircleHomotopyEquiv.trans (polarHomeomorph a).symm.toHomotopyEquiv

def singleCircleGroupEquiv (a : ℝ) :
    FundamentalGroup Circle (1 : Circle) ≃* FundamentalGroup (SinglePlane a) (singleBasePoint a) :=
  (FundamentalGroupoidFunctor.equivOfHomotopyEquiv (singleCircleHomotopyEquiv a)).fullyFaithfulFunctor.mulEquivEnd
    (FundamentalGroupoid.mk (1 : Circle))

theorem singleCircleGroupEquiv_apply (a : ℝ) (p : FundamentalGroup Circle (1 : Circle)) :
    singleCircleGroupEquiv a p = FundamentalGroup.map (singleCircleMap a) (1 : Circle) p := rfl

/-- A genuine one-turn positive loop in the actual singly punctured plane. -/
def singlePositiveLoop (a : ℝ) : Path (singleBasePoint a) (singleBasePoint a) :=
  positiveLoop.map (singleCircleMap a).continuous

def singlePositiveClass (a : ℝ) : FundamentalGroup (SinglePlane a) (singleBasePoint a) :=
  FundamentalGroup.fromPath ⟦singlePositiveLoop a⟧

/-- Actual single-puncture fundamental group classification from proved topology. -/
def singlePi1EquivInt (a : ℝ) :
    FundamentalGroup (SinglePlane a) (singleBasePoint a) ≃* Multiplicative ℤ :=
  (singleCircleGroupEquiv a).symm.trans circlePi1EquivInt

/-- The genuine counterclockwise small circle is the positive integer generator. -/
theorem single_positive_normalization (a : ℝ) :
    singlePi1EquivInt a (singlePositiveClass a) = Multiplicative.ofAdd (1 : ℤ) := by
  change circlePi1EquivInt ((singleCircleGroupEquiv a).symm
    (singleCircleGroupEquiv a positiveClass)) = _
  rw [MulEquiv.symm_apply_apply]
  exact positive_generator_normalization


private theorem above_avoids (a x : ℝ) : ![x, 1] ∉ ({singlePuncture a} : Set Plane) := by
  intro h
  have hz := congrFun (mem_singleton_iff.mp h) 1
  norm_num [singlePuncture] at hz

private theorem shifted_avoids (a h : ℝ) :
    ![a + meridianRadius, h] ∉ ({singlePuncture a} : Set Plane) := by
  intro hp
  have hx := congrFun (mem_singleton_iff.mp hp) 0
  simp [singlePuncture] at hx
  have hr : 0 < meridianRadius := by norm_num [meridianRadius]
  linarith

/-- The same actual coordinate basepoint `(0,1)` used in the frozen overlap. -/
def singleAboveBasePoint (a : ℝ) : SinglePlane a := ⟨![0, 1], above_avoids a 0⟩

def singleUpperPoint (a : ℝ) : SinglePlane a :=
  ⟨![a + meridianRadius, 1], above_avoids a _⟩

/-- The actual height-one horizontal part of the single-puncture access path. -/
def singleUpperWhisker (a : ℝ) :
    Path (singleAboveBasePoint a) (singleUpperPoint a) where
  toFun t := ⟨![(t : ℝ) * (a + meridianRadius), 1], above_avoids a _⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    fin_cases k <;> simp <;> fun_prop
  source' := by
    apply Subtype.ext
    ext k
    fin_cases k <;> simp [singleAboveBasePoint]
  target' := by
    apply Subtype.ext
    ext k
    fin_cases k <;> simp [singleUpperPoint]

/-- The actual vertical part stays on the puncture-free radius-quarter line. -/
def singleDownWhisker (a : ℝ) : Path (singleUpperPoint a) (singleBasePoint a) where
  toFun t := ⟨![a + meridianRadius, 1 - (t : ℝ)], shifted_avoids a _⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    fin_cases k <;> simp <;> fun_prop
  source' := by
    apply Subtype.ext
    ext k
    fin_cases k <;> simp [singleUpperPoint]
  target' := by
    apply Subtype.ext
    rw [singleBasePoint_val]
    ext k
    fin_cases k <;> simp

def singleAccessWhisker (a : ℝ) : Path (singleAboveBasePoint a) (singleBasePoint a) :=
  (singleUpperWhisker a).trans (singleDownWhisker a)

/-- Access, genuine positive turn, then reverse access, based at actual `(0,1)`. -/
def singleAboveMeridianLoop (a : ℝ) : Path (singleAboveBasePoint a) (singleAboveBasePoint a) :=
  (singleAccessWhisker a).trans ((singlePositiveLoop a).trans (singleAccessWhisker a).symm)

def singleAboveMeridianClass (a : ℝ) :
    FundamentalGroup (SinglePlane a) (singleAboveBasePoint a) :=
  FundamentalGroup.fromPath ⟦singleAboveMeridianLoop a⟧

/-- Actual small-circle group equivalence, transported by the explicit access path. -/
def aboveCircleGroupEquiv (a : ℝ) :
    FundamentalGroup Circle (1 : Circle) ≃*
      FundamentalGroup (SinglePlane a) (singleAboveBasePoint a) :=
  (singleCircleGroupEquiv a).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (singleAccessWhisker a).symm)

theorem aboveCircleGroupEquiv_positive (a : ℝ) :
    aboveCircleGroupEquiv a positiveClass = singleAboveMeridianClass a := by
  change Path.Homotopic.Quotient.mk (((singleAccessWhisker a).symm.symm).trans
    ((singlePositiveLoop a).trans (singleAccessWhisker a).symm)) = _
  rw [Path.symm_symm]
  rfl

/-- Actual single-puncture fundamental group at `(0,1)`, with no unknown loop inputs. -/
def singleAbovePi1EquivInt (a : ℝ) :
    FundamentalGroup (SinglePlane a) (singleAboveBasePoint a) ≃* Multiplicative ℤ :=
  (aboveCircleGroupEquiv a).symm.trans circlePi1EquivInt

/-- The fully specified based meridian is exactly the positive generator. -/
theorem single_above_positive_normalization (a : ℝ) :
    singleAbovePi1EquivInt a (singleAboveMeridianClass a) = Multiplicative.ofAdd (1 : ℤ) := by
  rw [← aboveCircleGroupEquiv_positive]
  change circlePi1EquivInt ((aboveCircleGroupEquiv a).symm
    (aboveCircleGroupEquiv a positiveClass)) = _
  rw [MulEquiv.symm_apply_apply]
  exact positive_generator_normalization


/-- Integer powers of one group element form an actual homomorphism. -/
def integerPowerHom {G : Type*} [Group G] (g : G) : Multiplicative ℤ →* G where
  toFun n := g ^ n.toAdd
  map_one' := by simp
  map_mul' m n := by
    change g ^ (m.toAdd + n.toAdd) = g ^ m.toAdd * g ^ n.toAdd
    exact zpow_add g _ _

/-- The positive actual based meridian generates the actual single-puncture group. -/
theorem singleAbove_meridian_zpowers (a : ℝ)
    (p : FundamentalGroup (SinglePlane a) (singleAboveBasePoint a)) :
    ∃ n : ℤ, p = (singleAboveMeridianClass a) ^ n := by
  let n := (singleAbovePi1EquivInt a p).toAdd
  refine ⟨n, ?_⟩
  apply (singleAbovePi1EquivInt a).injective
  rw [map_zpow, single_above_positive_normalization, ← ofAdd_zsmul]
  simp only [zsmul_eq_mul, mul_one]
  exact (ofAdd_toAdd _).symm

/-- Genuine single-meridian universal property, obtained from actual topology. -/
theorem singleMeridianUniversal (a : ℝ) (G : Type*) [Group G] (g : G) :
    ∃! h : FundamentalGroup (SinglePlane a) (singleAboveBasePoint a) →* G,
      h (singleAboveMeridianClass a) = g := by
  let h := (integerPowerHom g).comp (singleAbovePi1EquivInt a).toMonoidHom
  have hh : h (singleAboveMeridianClass a) = g := by
    change g ^ (singleAbovePi1EquivInt a (singleAboveMeridianClass a)).toAdd = g
    rw [single_above_positive_normalization]
    simp
  refine ⟨h, hh, ?_⟩
  intro k hk
  apply MonoidHom.ext
  intro p
  obtain ⟨n, rfl⟩ := singleAbove_meridian_zpowers a p
  rw [map_zpow, hk, map_zpow, hh]


end KnotHolonomy.Topology.FourPuncturedPlaneSinglePoint







