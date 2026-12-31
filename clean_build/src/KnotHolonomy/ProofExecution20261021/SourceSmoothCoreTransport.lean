import KnotHolonomy.ProofExecution20261021.SourceAnalyticTransport
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeCoreLinear
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeSmoothDifferential
import KnotHolonomy.Dots.Development.GaugeGeometry.TangentFormRegularity
import Mathlib.Tactic

/-!
Actual smooth compact-core transport only. New mutable draft, not registered.
Every source core element is an actual smooth native zero/one-form pair.
The source core is NOT defined as an image. No singular/orbifold core,
orientation assumption, d/star/Hessian identity or domain claim occurs here.
Only exact parent APIs already available in the session are used.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
open Set Function Filter Manifold MeasureTheory Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace

run_cmd Lean.logInfo "SOURCE_SMOOTH_CORE_BOUNDARY_START_NOT_A_PASS"

namespace KnotHolonomy.ProofExecution20261021.SourceSmoothCoreTransport

open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry SingularAnalysis SingularAnalysis.FixedCone
open SU2HilbertTrace SU2OneForm
open SourceAnalyticTransport

/-- The literal W color map is its own inverse on the unchanged Hilbert colors. -/
theorem weylColor_twice (v : HilbertSU2) : weylColor (weylColor v) = v := by
  change WithLp.toLp 2 (-(-v.fst), -star (-star v.snd)) = v
  simp only [star_neg, star_star, neg_neg]
  rfl

variable {K L : Representative}
variable (F : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L)

/-- Actual native scalar pullback and literal W color. -/
def pullScalar (s : ConeSmoothSection L HilbertSU2) : ConeSmoothSection K HilbertSU2 := by
  refine ⟨fun p => weylColor (s (F p)), ?_⟩
  apply (contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mpr
  exact weylColor.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contMDiff
    (((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp s.contMDiff).comp F.contMDiff)

/-- Actual native covector pullback; smoothness is supplied from the same
actual tangentMap F and target Hom-section, without any added premise. -/
def pullOne (a : ConeSmoothOneForm L HilbertSU2) : ConeSmoothOneForm K HilbertSU2 := by
  refine ⟨fun p => weylColor.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((a (F p)).comp (mfderiv (𝓡 3) (𝓡 3) F p)), ?_⟩
  apply tangentForm_section_contMDiff_of_evaluation (𝓡 3)
  have ha : ContMDiff (𝓡 3).tangent 𝓘(ℝ, HilbertSU2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement L) => a z.proj z.2) := by
    intro z
    exact (Bundle.contMDiffAt_totalSpace.mp (nativeSmoothOneForm_evaluation_contMDiff a z)).2
  exact weylColor.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contMDiff
    (ha.comp (F.contMDiff.contMDiff_tangentMap (by simp)))

@[simp] theorem pullScalar_apply (s : ConeSmoothSection L HilbertSU2) (p : Complement K) :
    pullScalar F s p = weylColor (s (F p)) := rfl

@[simp] theorem pullOne_apply (a : ConeSmoothOneForm L HilbertSU2) (p : Complement K)
    (v : TangentSpace (𝓡 3) p) :
    pullOne F a p v = weylColor (a (F p) (mfderiv (𝓡 3) (𝓡 3) F p v)) := rfl

theorem pullScalar_roundtrip (s : ConeSmoothSection L HilbertSU2) :
    pullScalar F.symm (pullScalar F s) = s := by
  apply ContMDiffSection.ext
  intro p
  change weylColor (weylColor (s (F (F.symm p)))) = s p
  rw [F.apply_symm_apply, weylColor_twice]

theorem pullOne_roundtrip (a : ConeSmoothOneForm L HilbertSU2) :
    pullOne F.symm (pullOne F a) = a := by
  apply ContMDiffSection.ext
  intro p
  apply ContinuousLinearMap.ext
  intro v
  change weylColor (weylColor
    (a (F (F.symm p)) (mfderiv (𝓡 3) (𝓡 3) F (F.symm p)
      (mfderiv (𝓡 3) (𝓡 3) F.symm p v)))) = a p v
  have hdouble : F.symm.symm = F := by ext q; rfl
  have hder := inverseDerivative_left F.symm p v
  rw [hdouble] at hder
  rw [hder, weylColor_twice]
  exact congrArg (fun q : Complement L => a q v) (F.apply_symm_apply p)

/-- Actual U on the full existing smooth native pair carrier. -/
def smoothU : SmoothExtended L ≃ₗ[ℝ] SmoothExtended K where
  toFun u := (pullScalar F u.1, pullOne F u.2)
  invFun u := (pullScalar F.symm u.1, pullOne F.symm u.2)
  left_inv u := by
    apply Prod.ext
    · exact pullScalar_roundtrip F u.1
    · exact pullOne_roundtrip F u.2
  right_inv u := by
    have hdouble : F.symm.symm = F := by ext q; rfl
    apply Prod.ext
    · simpa only [hdouble] using pullScalar_roundtrip F.symm u.1
    · simpa only [hdouble] using pullOne_roundtrip F.symm u.2
  map_add' u v := by
    apply Prod.ext
    · apply ContMDiffSection.ext
      intro p
      simp [pullScalar_apply, map_add]
    · apply ContMDiffSection.ext
      intro p
      apply ContinuousLinearMap.ext
      intro w
      simp [pullOne_apply, map_add]
  map_smul' c u := by
    apply Prod.ext
    · apply ContMDiffSection.ext
      intro p
      simp [pullScalar_apply, map_smul]
    · apply ContMDiffSection.ext
      intro p
      apply ContinuousLinearMap.ext
      intro w
      simp [pullOne_apply, map_smul]

/-- The additional zero-slot sign; one-form pullback stays identical. -/
def smoothV : SmoothExtended L ≃ₗ[ℝ] SmoothExtended K :=
  (smoothU F).trans {
    toFun := fun u => (-u.1, u.2)
    invFun := fun u => (-u.1, u.2)
    left_inv := by intro u; simp
    right_inv := by intro u; simp
    map_add' := by intro u v; simp [add_comm]
    map_smul' := by intro c u; simp }

theorem smoothU_native (u : SmoothExtended L) :
    smoothNativeField K (smoothU F u) = pullExtendedField F (smoothNativeField L u) := rfl

theorem smoothV_native (u : SmoothExtended L) :
    smoothNativeField K (smoothV F u) = signedPullExtendedField F (smoothNativeField L u) := rfl

/-- Literal coefficient function of an actual smooth native source pair. -/
def pulledFieldCoordinates (nu : ℝ) (z₀ : Circle) (u : SmoothExtended K) : Complement K → RealForm :=
  fun p => pulledFiberCoordinates F nu z₀ p (smoothNativeField K u p)

theorem smoothU_coordinates (nu : ℝ) (z₀ : Circle) (u : SmoothExtended L) :
    pulledFieldCoordinates F nu z₀ (smoothU F u) =
      fun p => coefficientU (fieldCoordinates L nu z₀ (smoothNativeField L u) (F p)) := by
  funext p
  exact pullExtendedField_coordinates F nu z₀ (smoothNativeField L u) p

theorem smoothV_coordinates (nu : ℝ) (z₀ : Circle) (u : SmoothExtended L) :
    pulledFieldCoordinates F nu z₀ (smoothV F u) =
      fun p => coefficientV (fieldCoordinates L nu z₀ (smoothNativeField L u) (F p)) := by
  funext p
  exact signedPullExtendedField_coordinates F nu z₀ (smoothNativeField L u) p

run_cmd Lean.logInfo "SOURCE_SMOOTH_CORE_BOUNDARY_ACTUAL_SMOOTH_MAPS_AND_INVERSES_DECLARED"

/-- Direct support argument using only compact image and closed subset.
No unverified compact-support composition theorem is invoked. -/
private theorem support_pullback_compact (e : RealForm ≃ₗᵢ[ℝ] RealForm)
    (f : Complement L → RealForm) (hf : HasCompactSupport f) :
    HasCompactSupport (fun p : Complement K => e (f (F p))) := by
  have hc : IsCompact (closure (Function.support f)) := hf
  have hi := hc.image F.symm.continuous
  change IsCompact (closure (Function.support (fun p : Complement K => e (f (F p)))))
  apply hi.of_isClosed_subset isClosed_closure
  apply closure_minimal ?_ hi.isClosed
  intro p hp
  refine ⟨F p, subset_closure ?_, F.symm_apply_apply p⟩
  change f (F p) ≠ 0
  intro hz
  apply hp
  change e (f (F p)) = 0
  rw [hz, map_zero]

private theorem support_pullback_iff (e : RealForm ≃ₗᵢ[ℝ] RealForm)
    (f : Complement L → RealForm) :
    HasCompactSupport (fun p : Complement K => e (f (F p))) ↔ HasCompactSupport f := by
  constructor
  · intro h
    have hi := support_pullback_compact F.symm e.symm _ h
    have he : (fun q : Complement L => e.symm (e (f (F (F.symm q))))) = f := by
      funext q
      rw [F.apply_symm_apply, e.symm_apply_apply]
    exact he ▸ hi
  · exact support_pullback_compact F e f

theorem pulledFieldCoordinates_zero (nu : ℝ) (z₀ : Circle) :
    pulledFieldCoordinates F nu z₀ (0 : SmoothExtended K) = 0 := by
  funext p
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

theorem pulledFieldCoordinates_add (nu : ℝ) (z₀ : Circle) (u v : SmoothExtended K) :
    pulledFieldCoordinates F nu z₀ (u + v) =
      pulledFieldCoordinates F nu z₀ u + pulledFieldCoordinates F nu z₀ v := by
  funext p
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

theorem pulledFieldCoordinates_smul (nu : ℝ) (z₀ : Circle) (c : ℝ) (u : SmoothExtended K) :
    pulledFieldCoordinates F nu z₀ (c • u) = c • pulledFieldCoordinates F nu z₀ u := by
  funext p
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

/-- ALL actual smooth source pairs with compact coefficient support.
This is not an image core or an independently chosen completion. -/
def pulledCompactSmoothCore (nu : ℝ) (z₀ : Circle) : Submodule ℝ (SmoothExtended K) where
  carrier := {u | HasCompactSupport (pulledFieldCoordinates F nu z₀ u)}
  zero_mem' := by
    change HasCompactSupport (pulledFieldCoordinates F nu z₀ 0)
    rw [pulledFieldCoordinates_zero]
    exact HasCompactSupport.zero
  add_mem' := by
    intro u v hu hv
    change HasCompactSupport (pulledFieldCoordinates F nu z₀ (u + v))
    rw [pulledFieldCoordinates_add]
    exact hu.add hv
  smul_mem' := by
    intro c u hu
    change HasCompactSupport (pulledFieldCoordinates F nu z₀ (c • u))
    rw [pulledFieldCoordinates_smul]
    exact hu.smul_left

theorem smoothU_compact_iff (nu : ℝ) (z₀ : Circle) (u : SmoothExtended L) :
    smoothU F u ∈ pulledCompactSmoothCore F nu z₀ ↔ u ∈ compactSmoothCore L nu z₀ := by
  change HasCompactSupport (pulledFieldCoordinates F nu z₀ (smoothU F u)) ↔
    HasCompactSupport (fieldCoordinates L nu z₀ (smoothNativeField L u))
  rw [smoothU_coordinates]
  exact support_pullback_iff F coefficientU _

theorem smoothV_compact_iff (nu : ℝ) (z₀ : Circle) (u : SmoothExtended L) :
    smoothV F u ∈ pulledCompactSmoothCore F nu z₀ ↔ u ∈ compactSmoothCore L nu z₀ := by
  change HasCompactSupport (pulledFieldCoordinates F nu z₀ (smoothV F u)) ↔
    HasCompactSupport (fieldCoordinates L nu z₀ (smoothNativeField L u))
  rw [smoothV_coordinates]
  exact support_pullback_iff F coefficientV _

/-- U gives a real-linear bijection onto the ENTIRE actual source C_c core. -/
def compactCoreU (nu : ℝ) (z₀ : Circle) :
    compactSmoothCore L nu z₀ ≃ₗ[ℝ] pulledCompactSmoothCore F nu z₀ where
  toFun u := ⟨smoothU F u.val, (smoothU_compact_iff F nu z₀ u.val).mpr u.property⟩
  invFun u := ⟨(smoothU F).symm u.val, (smoothU_compact_iff F nu z₀ _).mp
    (by simpa only [LinearEquiv.apply_symm_apply] using u.property)⟩
  left_inv u := Subtype.ext ((smoothU F).symm_apply_apply u.val)
  right_inv u := Subtype.ext ((smoothU F).apply_symm_apply u.val)
  map_add' u v := Subtype.ext ((smoothU F).map_add u.val v.val)
  map_smul' c u := Subtype.ext ((smoothU F).map_smul c u.val)

/-- V has the same whole-core bijection, with the required zero-form sign. -/
def compactCoreV (nu : ℝ) (z₀ : Circle) :
    compactSmoothCore L nu z₀ ≃ₗ[ℝ] pulledCompactSmoothCore F nu z₀ where
  toFun u := ⟨smoothV F u.val, (smoothV_compact_iff F nu z₀ u.val).mpr u.property⟩
  invFun u := ⟨(smoothV F).symm u.val, (smoothV_compact_iff F nu z₀ _).mp
    (by simpa only [LinearEquiv.apply_symm_apply] using u.property)⟩
  left_inv u := Subtype.ext ((smoothV F).symm_apply_apply u.val)
  right_inv u := Subtype.ext ((smoothV F).apply_symm_apply u.val)
  map_add' u v := Subtype.ext ((smoothV F).map_add u.val v.val)
  map_smul' c u := Subtype.ext ((smoothV F).map_smul c u.val)

@[simp] theorem compactCoreU_value (nu : ℝ) (z₀ : Circle) (u : compactSmoothCore L nu z₀) :
    (compactCoreU F nu z₀ u).val = smoothU F u.val := rfl

@[simp] theorem compactCoreV_value (nu : ℝ) (z₀ : Circle) (u : compactSmoothCore L nu z₀) :
    (compactCoreV F nu z₀ u).val = smoothV F u.val := rfl

run_cmd Lean.logInfo "SOURCE_SMOOTH_CORE_BOUNDARY_WHOLE_COMPACT_CORE_BIJECTIONS_DECLARED"

/-- Actual source native L2 admission in the already verified pulled measure/frame. -/
def PulledNativeMemL2 (nu : ℝ) (z₀ : Circle) (u : NativeField K) : Prop :=
  MemLp (fun p => pulledFiberCoordinates F nu z₀ p (u p)) 2 (pulledConeMeasure F nu)

/-- The actual Lp class of the displayed source native tensor. -/
def toPulledH (nu : ℝ) (z₀ : Circle) (u : NativeField K)
    (hu : PulledNativeMemL2 F nu z₀ u) : PulledH F nu :=
  hu.toLp (fun p => pulledFiberCoordinates F nu z₀ p (u p))

private theorem memLp_coeffPull (nu : ℝ) (e : RealForm ≃ₗᵢ[ℝ] RealForm)
    (f : Complement L → RealForm) (g : Complement K → RealForm)
    (hcoord : ∀ p, g p = e (f (F p)))
    (hf : MemLp f 2 (patchedConeMeasure L nu)) : MemLp g 2 (pulledConeMeasure F nu) := by
  have hc := hf.comp_measurePreserving (measurePreserving_pulledCone F nu)
  have he := e.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hc
  convert! he using 1
  funext p
  exact hcoord p

private theorem realize_coeffPull (nu : ℝ) (e : RealForm ≃ₗᵢ[ℝ] RealForm)
    (f : Complement L → RealForm) (g : Complement K → RealForm)
    (hcoord : ∀ p, g p = e (f (F p)))
    (hf : MemLp f 2 (patchedConeMeasure L nu))
    (hg : MemLp g 2 (pulledConeMeasure F nu)) :
    fiberLpEquiv (pulledConeMeasure F nu) e
      (spatialComposition F nu (hf.toLp f)) = hg.toLp g := by
  have hc := hf.comp_measurePreserving (measurePreserving_pulledCone F nu)
  have he : spatialComposition F nu (hf.toLp f) =
      hc.toLp (fun p => f (F p)) :=
    Lp.toLp_compMeasurePreserving hf (measurePreserving_pulledCone F nu)
  rw [he]
  apply Lp.ext
  filter_upwards [fiberLpEquiv_ae (pulledConeMeasure F nu) e
    (hc.toLp (fun p => f (F p))), hc.coeFn_toLp, hg.coeFn_toLp] with p hp hq hr
  change (hc.toLp (fun p => f (F p))) p = f (F p) at hq
  rw [hp, hq, hr]
  exact (hcoord p).symm

/-- Actual U has source L2 admission, supplied from the SAME original field. -/
theorem pullExtendedField_memL2 (nu : ℝ) (z₀ : Circle) (u : NativeField L)
    (hu : NativeMemL2 L nu z₀ u) :
    PulledNativeMemL2 F nu z₀ (pullExtendedField F u) :=
  memLp_coeffPull F nu coefficientU (fieldCoordinates L nu z₀ u)
    (fun p => pulledFiberCoordinates F nu z₀ p (pullExtendedField F u p))
    (pullExtendedField_coordinates F nu z₀ u) hu

/-- Actual V has source L2 admission with the genuine zero-slot sign. -/
theorem signedPullExtendedField_memL2 (nu : ℝ) (z₀ : Circle) (u : NativeField L)
    (hu : NativeMemL2 L nu z₀ u) :
    PulledNativeMemL2 F nu z₀ (signedPullExtendedField F u) :=
  memLp_coeffPull F nu coefficientV (fieldCoordinates L nu z₀ u)
    (fun p => pulledFiberCoordinates F nu z₀ p (signedPullExtendedField F u p))
    (signedPullExtendedField_coordinates F nu z₀ u) hu

/-- The abstract L2 U is the L2 class of the SAME actual native U tensor. -/
theorem sourceU_native_realization (nu : ℝ) (z₀ : Circle) (u : NativeField L)
    (hu : NativeMemL2 L nu z₀ u) :
    sourceU F nu (toH L nu z₀ u hu) =
      toPulledH F nu z₀ (pullExtendedField F u) (pullExtendedField_memL2 F nu z₀ u hu) := by
  change fiberLpEquiv (pulledConeMeasure F nu) coefficientU
    (spatialComposition F nu (hu.toLp (fieldCoordinates L nu z₀ u))) = _
  exact realize_coeffPull F nu coefficientU (fieldCoordinates L nu z₀ u)
    (fun p => pulledFiberCoordinates F nu z₀ p (pullExtendedField F u p))
    (pullExtendedField_coordinates F nu z₀ u) hu (pullExtendedField_memL2 F nu z₀ u hu)

/-- The L2 V is the actual native signed tensor, without an assumed realization. -/
theorem sourceV_native_realization (nu : ℝ) (z₀ : Circle) (u : NativeField L)
    (hu : NativeMemL2 L nu z₀ u) :
    sourceV F nu (toH L nu z₀ u hu) =
      toPulledH F nu z₀ (signedPullExtendedField F u) (signedPullExtendedField_memL2 F nu z₀ u hu) := by
  change fiberLpEquiv (pulledConeMeasure F nu) coefficientV
    (spatialComposition F nu (hu.toLp (fieldCoordinates L nu z₀ u))) = _
  exact realize_coeffPull F nu coefficientV (fieldCoordinates L nu z₀ u)
    (fun p => pulledFiberCoordinates F nu z₀ p (signedPullExtendedField F u p))
    (signedPullExtendedField_coordinates F nu z₀ u) hu (signedPullExtendedField_memL2 F nu z₀ u hu)

/-- Every actual smooth source compact pair, not merely an assumed image, has
an actual L2 value. The original target compact-core admission supplies it. -/
theorem pulledCompactSmoothCore_memL2 {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (u : pulledCompactSmoothCore F nu z₀) :
    PulledNativeMemL2 F nu z₀ (smoothNativeField K u.val) := by
  let v : compactSmoothCore L nu z₀ := (compactCoreU F nu z₀).symm u
  have htarget := smoothNativeField_memL2 L hnu z₀ v.val v.property
  have hpull := pullExtendedField_memL2 F nu z₀ (smoothNativeField L v.val) htarget
  change PulledNativeMemL2 F nu z₀ (smoothNativeField K (smoothU F v.val)) at hpull
  have he : smoothU F v.val = u.val :=
    congrArg Subtype.val ((compactCoreU F nu z₀).apply_symm_apply u)
  exact he ▸ hpull

/-- Actual native source core inclusion; the admission proof is an OUTPUT
already supplied for all source core values, not extra input data. -/
def compactCoreToPulledH {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (u : pulledCompactSmoothCore F nu z₀) : PulledH F nu :=
  toPulledH F nu z₀ (smoothNativeField K u.val) (pulledCompactSmoothCore_memL2 F hnu z₀ u)

theorem compactCoreU_L2 {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (u : compactSmoothCore L nu z₀) :
    compactCoreToPulledH F hnu z₀ (compactCoreU F nu z₀ u) =
      sourceU F nu (compactCoreToH L z₀ hnu u) := by
  exact (sourceU_native_realization F nu z₀ (smoothNativeField L u.val)
    (smoothNativeField_memL2 L hnu z₀ u.val u.property)).symm

theorem compactCoreV_L2 {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (u : compactSmoothCore L nu z₀) :
    compactCoreToPulledH F hnu z₀ (compactCoreV F nu z₀ u) =
      sourceV F nu (compactCoreToH L z₀ hnu u) := by
  exact (sourceV_native_realization F nu z₀ (smoothNativeField L u.val)
    (smoothNativeField_memL2 L hnu z₀ u.val u.property)).symm

run_cmd Lean.logInfo "SOURCE_SMOOTH_CORE_BOUNDARY_ACTUAL_L2_ADMISSION_AND_READBACK_DECLARED"
run_cmd Lean.logInfo "SOURCE_SMOOTH_CORE_EOF_NOT_A_PASS"

end KnotHolonomy.ProofExecution20261021.SourceSmoothCoreTransport
