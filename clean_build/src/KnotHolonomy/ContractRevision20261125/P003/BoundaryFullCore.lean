import KnotHolonomy.ContractRevision20261020.NativeTubeFullCartesianFrame
import KnotHolonomy.ContractRevision20261020.NativeConeCoreLinearCoordinates

/-!
P003/B01: the literal three-dimensional full native boundary core.

The regular component is a genuine smooth scalar plus native spatial covector
on the original complement. The cover component lives on the entire original
Circle x E2 source, is smooth on its FULL tube, and is identified with the
literal gauged native pullback on every punctured overlap. Its deck law acts
on both colour and covector arguments. No support condition on the punctured
complement is imposed: common compact support is in the original S3.

This is the literal native-manifold presentation of I01's four core
conditions. It does not assert a not-yet-constructed identification with an
abstract NativeAtlasData instance.

This file constructs the core only. No L2, derivative-integrability, completion,
density, domain, or isometry theorem is an input field or asserted here.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryFullCore
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis GaugeGeometry
open SU2HilbertTrace SU2OneForm FixedCone CompatibleCover ReferenceConnection
open KnotHolonomy.ContractRevision20261020.NativeFredholm

/-- Full native tube, including every point (s,0). -/
def fullDomain (K : Representative) : Set Source := {x | ‖x.2‖ < tubeRadius K}

theorem fullDomain_eq_radialDomain (K : Representative) :
    fullDomain K = radialDomain (tubeRadius K) := rfl

theorem fullDomain_isOpen (K : Representative) : IsOpen (fullDomain K) :=
  isOpen_lt continuous_snd.norm continuous_const

theorem axis_mem_fullDomain (K : Representative) (s : Circle) :
    (s, (0 : E2)) ∈ fullDomain K := by
  simpa [fullDomain] using tubeRadius_pos K

/-- The genuine normal deck rotation leaves the longitude unchanged. -/
def rotateSource (c : Circle) (x : Source) : Source := (x.1, normalRotation c x.2)

theorem rotateSource_mem (K : Representative) (c : Circle) (x : Source)
    (hx : x ∈ fullDomain K) : rotateSource c x ∈ fullDomain K := by
  simpa [fullDomain, rotateSource, normalRotation_norm] using hx

/-- Evaluate the three covector coefficients in the ORIGINAL order:
longitude, first Cartesian normal, second Cartesian normal. Slot zero of
RealForm is the separate scalar and is not used by this covector. -/
def coefficientCovector (u : RealForm) (v : ℝ × E2) : HilbertSU2 :=
  v.1 • u 1 + v.2 0 • u 2 + v.2 1 • u 3

@[simp] theorem coefficientCovector_zero (v : ℝ × E2) :
    coefficientCovector 0 v = 0 := by simp [coefficientCovector]

theorem coefficientCovector_add (u w : RealForm) (v : ℝ × E2) :
    coefficientCovector (u+w) v = coefficientCovector u v + coefficientCovector w v := by
  simp only [coefficientCovector, PiLp.add_apply, smul_add]
  abel

theorem coefficientCovector_smul (r : ℝ) (u : RealForm) (v : ℝ × E2) :
    coefficientCovector (r • u) v = r • coefficientCovector u v := by
  simp [coefficientCovector, smul_add, smul_smul, mul_comm]

/-- Exact full-source tangent readout in the already proved true-speed frame. -/
def fullTangentCoordinates (K : Representative) (x : Source)
    (v : TangentSpace sourceModel x) : ℝ × E2 :=
  (tubeLongitudinalSpeed K x.1 * tubeLongitudeForm x.1 v.1, v.2)

def fullCovector (K : Representative) (x : Source) (u : RealForm)
    (v : TangentSpace sourceModel x) : HilbertSU2 :=
  coefficientCovector u (fullTangentCoordinates K x v)

/-- The same reconstruction as an actual continuous linear covector on
the original full-source tangent carrier. -/
def fullCovectorCLM (K : Representative) (x : Source) (u : RealForm) :
    TangentSpace sourceModel x →L[ℝ] HilbertSU2 :=
  (tubeSourceLongitudeForm x).smulRight (tubeLongitudinalSpeed K x.1 • u 1) +
    ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).comp (tubeSourceNormalVelocity x)).smulRight (u 2) +
    ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).comp (tubeSourceNormalVelocity x)).smulRight (u 3)

theorem fullCovectorCLM_apply (K : Representative) (x : Source) (u : RealForm)
    (v : TangentSpace sourceModel x) :
    fullCovectorCLM K x u v = fullCovector K x u v := by
  simp [fullCovectorCLM, fullCovector, coefficientCovector, fullTangentCoordinates,
    tubeSourceLongitudeForm, tubeSourceNormalVelocity, NormedSpace.fromTangentSpace,
    smul_smul, mul_comm]
  rfl

theorem fullCovector_frame (K : Representative) (x : Source)
    (u : RealForm) (i : Fin 3) :
    fullCovector K x u (nativeTubeFullCartesianFrame K x i) = u i.succ := by
  have hs := (tubeLongitudinalSpeed_pos K x.1).ne'
  fin_cases i <;>
    simp [fullCovector, coefficientCovector, fullTangentCoordinates,
      nativeTubeFullCartesianFrame, tubeLongitudeForm_angularDirection, hs]

theorem fullCovectorCLM_frame (K : Representative) (x : Source)
    (u : RealForm) (i : Fin 3) :
    fullCovectorCLM K x u (nativeTubeFullCartesianFrame K x i) = u i.succ := by
  rw [fullCovectorCLM_apply, fullCovector_frame]

/-- Literal scalar-first Fin.cases representation, shared with FixedCone. -/
theorem scalar_first_order (u : RealForm) :
    u = WithLp.toLp 2 (Fin.cases (u 0) (fun i : Fin 3 => u i.succ)) := by
  apply PiLp.ext
  intro i
  exact Fin.cases rfl (fun _ => rfl) i

abbrev Raw (K : Representative) := SmoothExtended K × (Source → RealForm)

def regularCoverMap (K : Representative) (n ell : ℕ) :
    SmoothExtended K →ₗ[ℝ] (nativeTubeSourceOpen K → RealForm) where
  toFun u := regularCoverCoefficients K n ell (smoothNativeField K u)
  map_add' u v := by
    funext x
    apply PiLp.ext
    intro i
    fin_cases i <;>
      simp [regularCoverCoefficients, coveredExtendedCoefficients,
        nativeTubeCoveredPairCoefficients, smoothNativeField, map_add]
  map_smul' r u := by
    funext x
    apply PiLp.ext
    intro i
    fin_cases i <;>
      simp [regularCoverCoefficients, coveredExtendedCoefficients,
        nativeTubeCoveredPairCoefficients, smoothNativeField, map_smul]

def FullSmooth (K : Representative) (u : Raw K) : Prop :=
  ContMDiffOn sourceModel 𝓘(ℝ, RealForm) ∞ u.2 (fullDomain K)

/-- The full colour law and the full tangent covector law are separate;
in particular normal covectors are NOT treated as scalar colour copies. -/
def DeckCompatible (K : Representative) (n ell : ℕ) (u : Raw K) : Prop :=
  ∀ (c : Circle), c^n = 1 → ∀ x ∈ fullDomain K,
    (u.2 (rotateSource c x) 0 = gaugeLinear (deckGauge ell c) (u.2 x 0)) ∧
    (∀ v : ℝ × E2,
      coefficientCovector (u.2 (rotateSource c x)) (v.1, normalRotation c v.2) =
        gaugeLinear (deckGauge ell c) (coefficientCovector (u.2 x) v))

/-- Equality on every actual retained/punctured overlap, using the SAME
cover map, gauge, native covector pullback, and Cartesian frame. -/
def OverlapCompatible (K : Representative) (n ell : ℕ) (u : Raw K) : Prop :=
  ∀ x : nativeTubeSourceOpen K,
    u.2 x.val = regularCoverMap K n ell u.1 x

def Compatible (K : Representative) (n ell : ℕ) (u : Raw K) : Prop :=
  DeckCompatible K n ell u ∧ OverlapCompatible K n ell u

/-- I01's single support witness lies in the ORIGINAL full boundary S3,
not in its deleted-axis complement. -/
def CommonCompactSupport (K : Representative) (n : ℕ) (u : Raw K) : Prop :=
  ∃ C : Set S3, IsCompact C ∧
    (∀ p : Complement K, p.val ∉ C → smoothNativeField K u.1 p = 0) ∧
    (∀ x ∈ fullDomain K, tubeMap K (tubeSourceCover n x) ∉ C → u.2 x = 0)

/-- S3 itself is compact. Thus the support convention excludes no smooth
full-boundary field and imposes no artificial zero condition near the axis. -/
theorem commonCompactSupport (K : Representative) (n : ℕ) (u : Raw K) :
    CommonCompactSupport K n u := by
  refine ⟨Set.univ, isCompact_univ, ?_, ?_⟩
  · intro p hp
    exact False.elim (hp (Set.mem_univ _))
  · intro x hx hC
    exact False.elim (hC (Set.mem_univ _))

def ZeroOutside (K : Representative) (u : Raw K) : Prop :=
  ∀ x, x ∉ fullDomain K → u.2 x = 0

theorem compatible_zero (K : Representative) (n ell : ℕ) :
    Compatible K n ell (0 : Raw K) := by
  constructor
  · intro c hc x hx
    constructor
    · simp
    · intro v
      simp
  · intro x
    change 0 = regularCoverMap K n ell 0 x
    rw [map_zero]
    rfl

theorem compatible_add (K : Representative) (n ell : ℕ)
    {u v : Raw K} (hu : Compatible K n ell u) (hv : Compatible K n ell v) :
    Compatible K n ell (u+v) := by
  constructor
  · intro c hc x hx
    obtain ⟨hu0, hu1⟩ := hu.1 c hc x hx
    obtain ⟨hv0, hv1⟩ := hv.1 c hc x hx
    constructor
    · change u.2 (rotateSource c x) 0 + v.2 (rotateSource c x) 0 =
        gaugeLinear (deckGauge ell c) (u.2 x 0 + v.2 x 0)
      rw [hu0, hv0, map_add]
    · intro w
      change coefficientCovector (u.2 (rotateSource c x) + v.2 (rotateSource c x)) _ = _
      rw [coefficientCovector_add, hu1, hv1]
      change _ = gaugeLinear (deckGauge ell c) (coefficientCovector (u.2 x + v.2 x) w)
      rw [coefficientCovector_add, map_add]
  · intro x
    change u.2 x.val + v.2 x.val = regularCoverMap K n ell (u.1+v.1) x
    rw [hu.2 x, hv.2 x, map_add]
    rfl

theorem compatible_smul (K : Representative) (n ell : ℕ) (r : ℝ)
    {u : Raw K} (hu : Compatible K n ell u) : Compatible K n ell (r • u) := by
  constructor
  · intro c hc x hx
    obtain ⟨hu0, hu1⟩ := hu.1 c hc x hx
    constructor
    · change r • u.2 (rotateSource c x) 0 =
        gaugeLinear (deckGauge ell c) (r • u.2 x 0)
      rw [hu0, map_smul]
    · intro w
      change coefficientCovector (r • u.2 (rotateSource c x)) _ = _
      rw [coefficientCovector_smul, hu1]
      change _ = gaugeLinear (deckGauge ell c) (coefficientCovector (r • u.2 x) w)
      rw [coefficientCovector_smul, map_smul]
  · intro x
    change r • u.2 x.val = regularCoverMap K n ell (r • u.1) x
    rw [hu.2 x, map_smul]
    rfl

/-- The exact full invariant 0+1 core. Support is propositional and hence
never creates duplicate elements with different support witnesses. -/
def submodule (K : Representative) (n ell : ℕ) : Submodule ℝ (Raw K) where
  carrier := {u | FullSmooth K u ∧ Compatible K n ell u ∧
    CommonCompactSupport K n u ∧ ZeroOutside K u}
  zero_mem' := ⟨contMDiffOn_const, compatible_zero K n ell,
    commonCompactSupport K n 0, by intro x hx; rfl⟩
  add_mem' := by
    intro u v hu hv
    refine ⟨hu.1.add hv.1, compatible_add K n ell hu.2.1 hv.2.1,
      commonCompactSupport K n (u+v), ?_⟩
    intro x hx
    change u.2 x + v.2 x = 0
    rw [hu.2.2.2 x hx, hv.2.2.2 x hx, add_zero]
  smul_mem' := by
    intro r u hu
    refine ⟨(contMDiffOn_const : ContMDiffOn sourceModel 𝓘(ℝ, ℝ) ∞
      (fun _ : Source => r) (fullDomain K)).smul hu.1,
      compatible_smul K n ell r hu.2.1,
      commonCompactSupport K n (r • u), ?_⟩
    intro x hx
    change r • u.2 x = 0
    rw [hu.2.2.2 x hx, smul_zero]

abbrev Core (K : Representative) (n ell : ℕ) := submodule K n ell

def regular {K : Representative} {n ell : ℕ} (u : Core K n ell) : SmoothExtended K :=
  u.val.1

def cover {K : Representative} {n ell : ℕ} (u : Core K n ell) : Source → RealForm :=
  u.val.2

def nativeField {K : Representative} {n ell : ℕ} (u : Core K n ell) : NativeField K :=
  smoothNativeField K (regular u)

def nativeFieldMap (K : Representative) (n ell : ℕ) : Core K n ell →ₗ[ℝ] NativeField K where
  toFun := nativeField
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coverMap (K : Representative) (n ell : ℕ) : Core K n ell →ₗ[ℝ] (Source → RealForm) where
  toFun := cover
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem core_fullSmooth {K : Representative} {n ell : ℕ} (u : Core K n ell) :
    ContMDiffOn sourceModel 𝓘(ℝ, RealForm) ∞ (cover u) (fullDomain K) := u.property.1

theorem core_fullScalar_contMDiffOn {K : Representative} {n ell : ℕ}
    (u : Core K n ell) :
    ContMDiffOn sourceModel 𝓘(ℝ, HilbertSU2) ∞
      (fun x => cover u x 0) (fullDomain K) :=
  (PiLp.proj 2 (fun _ : Fin 4 => HilbertSU2) 0).contMDiff.comp_contMDiffOn
    (core_fullSmooth u)

theorem core_deck {K : Representative} {n ell : ℕ} (u : Core K n ell) :
    DeckCompatible K n ell u.val := u.property.2.1.1

theorem core_overlap {K : Representative} {n ell : ℕ} (u : Core K n ell)
    (x : nativeTubeSourceOpen K) :
    cover u x.val = regularCoverCoefficients K n ell (nativeField u) x :=
  u.property.2.1.2 x

theorem core_commonCompactSupport {K : Representative} {n ell : ℕ} (u : Core K n ell) :
    CommonCompactSupport K n u.val := u.property.2.2.1

theorem core_zeroOutside {K : Representative} {n ell : ℕ} (u : Core K n ell)
    (x : Source) (hx : x ∉ fullDomain K) : cover u x = 0 := u.property.2.2.2 x hx

/-- Smoothness is asserted at each actual axis point, not only in its
punctured neighbourhood. -/
theorem core_smoothAt_axis {K : Representative} {n ell : ℕ}
    (u : Core K n ell) (s : Circle) :
    ContMDiffAt sourceModel 𝓘(ℝ, RealForm) ∞ (cover u) (s, (0 : E2)) :=
  (core_fullSmooth u).contMDiffAt
    ((fullDomain_isOpen K).mem_nhds (axis_mem_fullDomain K s))

/-- The reconstructed one-form is genuinely smooth on the original full
source tangent bundle. This checks more than smoothness of names attached
to its three coordinates. -/
theorem core_fullCovector_contMDiffOn {K : Representative} {n ell : ℕ}
    (u : Core K n ell) :
    ContMDiffOn sourceModel.tangent 𝓘(ℝ, HilbertSU2) ∞
      (fun z : TangentBundle sourceModel Source =>
        fullCovector K z.proj (cover u z.proj) z.2)
      {z | z.proj ∈ fullDomain K} := by
  have hb : ContMDiff sourceModel.tangent sourceModel ∞
      (fun z : TangentBundle sourceModel Source => z.proj) := contMDiff_proj _
  have hl := ((tubeLongitudinalSpeed_contMDiff K).comp
    (contMDiff_fst.comp hb)).mul tubeLongitudeVelocity_contMDiff
  have hn (j : Fin 2) : ContMDiff sourceModel.tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle sourceModel Source => z.2.2 j) := by
    exact (PiLp.proj 2 (fun _ : Fin 2 => ℝ) j).contMDiff.comp tubeNormalVelocity_contMDiff
  intro z hz
  have hF : ContMDiffAt sourceModel 𝓘(ℝ, RealForm) ∞ (cover u) z.proj :=
    (core_fullSmooth u).contMDiffAt ((fullDomain_isOpen K).mem_nhds hz)
  have hc (i : Fin 4) : ContMDiffAt sourceModel.tangent 𝓘(ℝ, HilbertSU2) ∞
      (fun w : TangentBundle sourceModel Source => cover u w.proj i) z :=
    ((PiLp.proj 2 (fun _ : Fin 4 => HilbertSU2) i).contMDiffAt.comp z.proj hF).comp z (hb z)
  exact ((((hl z).smul (hc 1)).add ((hn 0 z).smul (hc 2))).add
    ((hn 1 z).smul (hc 3))).contMDiffWithinAt

/-- Construction asks only for the defining local-field properties, as in
I01; there is no assumed universal extension or analytic theorem. -/
def ofFamily {K : Representative} {n ell : ℕ} (u : Raw K)
    (hs : FullSmooth K u) (hc : Compatible K n ell u) (hz : ZeroOutside K u) :
    Core K n ell := ⟨u, hs, hc, commonCompactSupport K n u, hz⟩

@[ext] theorem ext {K : Representative} {n ell : ℕ} {u v : Core K n ell}
    (hr : regular u = regular v) (hc : ∀ x ∈ fullDomain K, cover u x = cover v x) : u = v := by
  apply Subtype.ext
  apply Prod.ext hr
  funext x
  by_cases hx : x ∈ fullDomain K
  · exact hc x hx
  · change cover u x = cover v x
    rw [core_zeroOutside u x hx, core_zeroOutside v x hx]

/-- The full-axis value is determined by the same original regular field.
It is not an extra independent value attached to a null set. -/
theorem cover_axis_eq_of_regular {K : Representative} {n ell : ℕ}
    {u v : Core K n ell} (hr : regular u = regular v) (s : Circle) :
    cover u (s, (0 : E2)) = cover v (s, (0 : E2)) := by
  have hu : ContinuousAt (fun z : E2 => cover u (s,z)) 0 :=
    (core_smoothAt_axis u s).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt
  have hv : ContinuousAt (fun z : E2 => cover v (s,z)) 0 :=
    (core_smoothAt_axis v s).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt
  apply tendsto_nhds_unique_of_eventuallyEq
    (hu.mono_left (show 𝓝[≠] (0 : E2) ≤ 𝓝 (0 : E2) from nhdsWithin_le_nhds))
    (hv.mono_left (show 𝓝[≠] (0 : E2) ≤ 𝓝 (0 : E2) from nhdsWithin_le_nhds))
  have hball : ∀ᶠ z : E2 in 𝓝[≠] (0 : E2), ‖z‖ < tubeRadius K := by
    exact nhdsWithin_le_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds
      (by simpa using tubeRadius_pos K))
  have hne : ∀ᶠ z : E2 in 𝓝[≠] (0 : E2), z ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hz
  filter_upwards [hball, hne] with z hz hnz
  let x : nativeTubeSourceOpen K := ⟨(s,z), hz, hnz⟩
  change cover u x.val = cover v x.val
  rw [core_overlap, core_overlap]
  simp only [nativeField, hr]

theorem regular_injective (K : Representative) (n ell : ℕ) :
    Function.Injective (regular : Core K n ell → SmoothExtended K) := by
  intro u v hr
  apply ext hr
  rintro ⟨s,z⟩ hx
  by_cases hz : z = 0
  · subst z
    exact cover_axis_eq_of_regular hr s
  · let x : nativeTubeSourceOpen K := ⟨(s,z), hx, hz⟩
    change cover u x.val = cover v x.val
    rw [core_overlap, core_overlap]
    simp only [nativeField, hr]

/-- The actual diagonal colour is fixed by the literal diagonal SU2 action. -/
theorem gaugeLinear_circleDiagonal_diagonal (c : Circle) (a : ℝ) :
    gaugeLinear (circleDiagonalHom c) (diagonal a) = diagonal a := by
  let G := circleDiagonalHom c
  have hcomm : (G : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) * toMatrix (diagonal a) =
      toMatrix (diagonal a) * (G : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) := by
    change (circleDiagonal c : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) * toMatrix (diagonal a) =
      toMatrix (diagonal a) * (circleDiagonal c : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)
    rw [circleDiagonal_coe, toMatrix_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [KnotHolonomy.Analysis.SU2AngularConnection.H, Matrix.mul_apply,
        Fin.sum_univ_two, mul_comm, mul_left_comm, mul_assoc]
  have hi : (G : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) *
      ((G⁻¹ : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) :
        KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) = 1 := by
    change ((G * G⁻¹ : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) :
      KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) = 1
    simp
  apply toActual.injective
  apply Subtype.ext
  change toMatrix (gaugeLinear G (diagonal a)) = toMatrix (diagonal a)
  rw [toMatrix_gaugeLinear, hcomm, mul_assoc, hi, mul_one]

theorem deckGauge_diagonal (ell : ℕ) (c : Circle) (a : ℝ) :
    gaugeLinear (deckGauge ell c) (diagonal a) = diagonal a :=
  gaugeLinear_circleDiagonal_diagonal ((c^ell)⁻¹) a

/-- A global native scalar in the diagonal colour, with zero one-form. -/
def diagonalRegular (K : Representative) (a : ℝ) : SmoothExtended K :=
  (⟨fun _ => diagonal a,
    (contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mpr contMDiff_const⟩, 0)

def diagonalFiber (a : ℝ) : RealForm := WithLp.toLp 2 ![diagonal a, 0, 0, 0]

def diagonalFull (K : Representative) (a : ℝ) (x : Source) : RealForm :=
  (fullDomain K).indicator (fun _ => diagonalFiber a) x

theorem diagonalFull_apply {K : Representative} (a : ℝ) {x : Source}
    (hx : x ∈ fullDomain K) : diagonalFull K a x = diagonalFiber a :=
  Set.indicator_of_mem hx _

/-- This core contains an explicit field nonzero at the axis, for every
original n and ell. Thus full-axis admissibility is not a vacuous restriction
to fields which vanish around the removed knot. -/
def diagonalCore (K : Representative) (n ell : ℕ) (a : ℝ) : Core K n ell := by
  classical
  let u : Raw K := (diagonalRegular K a, diagonalFull K a)
  apply ofFamily u
  · apply (contMDiffOn_const : ContMDiffOn sourceModel 𝓘(ℝ, RealForm) ∞
      (fun _ : Source => diagonalFiber a) (fullDomain K)).congr
    intro x hx
    exact diagonalFull_apply a hx
  · constructor
    · intro c hc x hx
      have hr := rotateSource_mem K c x hx
      dsimp only [u]
      rw [diagonalFull_apply a hr, diagonalFull_apply a hx]
      constructor
      · exact (gaugeLinear_circleDiagonal_diagonal ((c^ell)⁻¹) a).symm
      · intro v
        simp [coefficientCovector, diagonalFiber]
    · intro x
      have hx : x.val ∈ fullDomain K := x.property.1
      change diagonalFull K a x.val = regularCoverMap K n ell (diagonalRegular K a) x
      rw [diagonalFull_apply a hx]
      apply PiLp.ext
      intro i
      fin_cases i
      · change diagonal a = gaugeLinear (killingGauge ell x.val.2) (diagonal a)
        exact (gaugeLinear_circleDiagonal_diagonal ((normalPhase x.val.2)^ell)⁻¹ a).symm
      all_goals
        change 0 = gaugeLinear (killingGauge ell x.val.2) 0
        exact (map_zero _).symm
  · intro x hx
    change diagonalFull K a x = 0
    exact Set.indicator_of_notMem hx _

theorem diagonalCore_axis_scalar (K : Representative) (n ell : ℕ)
    (a : ℝ) (s : Circle) :
    cover (diagonalCore K n ell a) (s, (0 : E2)) 0 = diagonal a := by
  change diagonalFull K a (s, (0 : E2)) 0 = diagonal a
  rw [diagonalFull_apply a (axis_mem_fullDomain K s)]
  rfl

theorem exists_nonzero_axis_scalar (K : Representative) (n ell : ℕ) (s : Circle) :
    ∃ u : Core K n ell, cover u (s, (0 : E2)) 0 ≠ 0 := by
  refine ⟨diagonalCore K n ell 1, ?_⟩
  rw [diagonalCore_axis_scalar]
  intro hz
  have hnorm := congrArg norm hz
  simpa using hnorm

end KnotHolonomy.ContractRevision20261125.P003.BoundaryFullCore
