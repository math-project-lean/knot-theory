import KnotHolonomy.Geometry.StandardDiskSpaceImmersion
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Actual split twist ribbons

The literal variable transverse frame has strictly positive squared determinant.
Its explicit global ambient inverse gives a genuine smooth diffeomorphism and
actual native ribbon normal forms. The target keeps its native Pi norm; no
family cutoff, collar, ramp, gluing or surface conclusion is an input.
-/
noncomputable section
open Set Function Filter Topology Manifold Matrix
open scoped Manifold ContDiff EuclideanSpace InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace KnotHolonomy.Geometry.SplitTwistRibbon
open KnotHolonomy.Dots.SharedGeometry
attribute [local instance] StandardDiskManifold.diskChartedSpace StandardDiskManifold.disk_isManifold StandardDiskManifold.diskCompactSpace StandardDiskManifold.diskPathConnectedSpace
local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact
abbrev Space := KnotHolonomy.Family.SmoothTwistBox.Space

/-- Literal horizontal coefficient. -/
def cosCoefficient (φ : ℝ → ℝ) (s : ℝ) : ℝ := Real.cos (φ s)
/-- Literal split height coefficient. -/
def splitCoefficient (φ β : ℝ → ℝ) (s : ℝ) : ℝ := β s * Real.sin (φ s)
/-- The actual scalar regularity quantity, without a desired embedding field. -/
def denominator (φ β : ℝ → ℝ) (s : ℝ) : ℝ := Real.cos (φ s)^2 + (β s)^2 * Real.sin (φ s)^2

theorem denominator_eq (φ β : ℝ → ℝ) (s : ℝ) :
    denominator φ β s = cosCoefficient φ s ^ 2 + splitCoefficient φ β s ^ 2 := by
  unfold denominator cosCoefficient splitCoefficient
  ring

/-- The literal actual ribbon on the original E2 source plane. -/
def ribbonMap (φ b β : ℝ → ℝ) (p : E2) : Space :=
  ![p 0, p 1 * cosCoefficient φ (p 0), b (p 0) + p 1 * splitCoefficient φ β (p 0)]

/-- The actual globally defined ambient transverse-frame map. -/
def ambientMap (φ b β : ℝ → ℝ) (x : Space) : Space :=
  ![x 0, x 1 * cosCoefficient φ (x 0) - x 2 * splitCoefficient φ β (x 0),
    b (x 0) + x 1 * splitCoefficient φ β (x 0) + x 2 * cosCoefficient φ (x 0)]

/-- Literal global inverse formula; all assertions of inverse/smoothness require the actual positive denominator. -/
def ambientInverse (φ b β : ℝ → ℝ) (x : Space) : Space :=
  ![x 0, (cosCoefficient φ (x 0) * x 1 + splitCoefficient φ β (x 0) * (x 2 - b (x 0))) / denominator φ β (x 0),
    (-splitCoefficient φ β (x 0) * x 1 + cosCoefficient φ (x 0) * (x 2 - b (x 0))) / denominator φ β (x 0)]

theorem ambientInverse_leftInverse (φ b β : ℝ → ℝ)
    (hD : ∀ s, 0 < denominator φ β s) : LeftInverse (ambientInverse φ b β) (ambientMap φ b β) := by
  intro x
  ext i
  fin_cases i
  · rfl
  · change (cosCoefficient φ (x 0) * (x 1 * cosCoefficient φ (x 0) - x 2 * splitCoefficient φ β (x 0)) +
      splitCoefficient φ β (x 0) * (b (x 0) + x 1 * splitCoefficient φ β (x 0) + x 2 * cosCoefficient φ (x 0) - b (x 0))) /
      denominator φ β (x 0) = x 1
    field_simp [(hD (x 0)).ne']
    rw [denominator_eq]
    ring
  · change (-splitCoefficient φ β (x 0) * (x 1 * cosCoefficient φ (x 0) - x 2 * splitCoefficient φ β (x 0)) +
      cosCoefficient φ (x 0) * (b (x 0) + x 1 * splitCoefficient φ β (x 0) + x 2 * cosCoefficient φ (x 0) - b (x 0))) /
      denominator φ β (x 0) = x 2
    field_simp [(hD (x 0)).ne']
    rw [denominator_eq]
    ring

theorem ambientInverse_rightInverse (φ b β : ℝ → ℝ)
    (hD : ∀ s, 0 < denominator φ β s) : RightInverse (ambientInverse φ b β) (ambientMap φ b β) := by
  intro x
  ext i
  fin_cases i
  · rfl
  · change ((cosCoefficient φ (x 0) * x 1 + splitCoefficient φ β (x 0) * (x 2 - b (x 0))) / denominator φ β (x 0)) * cosCoefficient φ (x 0) -
      ((-splitCoefficient φ β (x 0) * x 1 + cosCoefficient φ (x 0) * (x 2 - b (x 0))) / denominator φ β (x 0)) * splitCoefficient φ β (x 0) = x 1
    field_simp [(hD (x 0)).ne']
    rw [denominator_eq]
    ring
  · change b (x 0) + ((cosCoefficient φ (x 0) * x 1 + splitCoefficient φ β (x 0) * (x 2 - b (x 0))) / denominator φ β (x 0)) * splitCoefficient φ β (x 0) +
      ((-splitCoefficient φ β (x 0) * x 1 + cosCoefficient φ (x 0) * (x 2 - b (x 0))) / denominator φ β (x 0)) * cosCoefficient φ (x 0) = x 2
    field_simp [(hD (x 0)).ne']
    rw [denominator_eq]
    ring

theorem cosCoefficient_smooth (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (cosCoefficient φ) := hφ.cos

theorem splitCoefficient_smooth (φ β : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hβ : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ (splitCoefficient φ β) := hβ.mul hφ.sin

theorem denominator_smooth (φ β : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hβ : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ (denominator φ β) := by
  unfold denominator
  fun_prop

theorem ambientMap_smooth (φ b β : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hb : ContDiff ℝ ∞ b) (hβ : ContDiff ℝ ∞ β) : ContDiff ℝ ∞ (ambientMap φ b β) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [ambientMap, cosCoefficient, splitCoefficient] <;> fun_prop

theorem ambientInverse_smooth (φ b β : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hb : ContDiff ℝ ∞ b) (hβ : ContDiff ℝ ∞ β) (hD : ∀ s, 0 < denominator φ β s) :
    ContDiff ℝ ∞ (ambientInverse φ b β) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · dsimp [ambientInverse]; fun_prop
  · exact ((cosCoefficient_smooth φ hφ).comp (contDiff_apply ℝ ℝ 0) |>.mul (contDiff_apply ℝ ℝ 1) |>.add
      (((splitCoefficient_smooth φ β hφ hβ).comp (contDiff_apply ℝ ℝ 0)).mul
        ((contDiff_apply ℝ ℝ 2).sub (hb.comp (contDiff_apply ℝ ℝ 0))))).div
      ((denominator_smooth φ β hφ hβ).comp (contDiff_apply ℝ ℝ 0)) (fun x => (hD (x 0)).ne')
  · exact (((splitCoefficient_smooth φ β hφ hβ).comp (contDiff_apply ℝ ℝ 0)).neg.mul (contDiff_apply ℝ ℝ 1) |>.add
      (((cosCoefficient_smooth φ hφ).comp (contDiff_apply ℝ ℝ 0)).mul
        ((contDiff_apply ℝ ℝ 2).sub (hb.comp (contDiff_apply ℝ ℝ 0))))).div
      ((denominator_smooth φ β hφ hβ).comp (contDiff_apply ℝ ℝ 0)) (fun x => (hD (x 0)).ne')

/-- A genuine global smooth ambient diffeomorphism with the literal proved inverse. -/
def ambientDiffeomorph (φ b β : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hb : ContDiff ℝ ∞ b) (hβ : ContDiff ℝ ∞ β) (hD : ∀ s, 0 < denominator φ β s) : Space ≃ₘ[ℝ] Space where
  toFun := ambientMap φ b β
  invFun := ambientInverse φ b β
  left_inv := ambientInverse_leftInverse φ b β hD
  right_inv := ambientInverse_rightInverse φ b β hD
  contMDiff_toFun := (ambientMap_smooth φ b β hφ hb hβ).contMDiff
  contMDiff_invFun := (ambientInverse_smooth φ b β hφ hb hβ hD).contMDiff

@[simp] theorem ambientDiffeomorph_apply (φ b β : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hb : ContDiff ℝ ∞ b) (hβ : ContDiff ℝ ∞ β) (hD : ∀ s, 0 < denominator φ β s) (x : Space) :
    ambientDiffeomorph φ b β hφ hb hβ hD x = ambientMap φ b β x := rfl

@[simp] theorem ambientDiffeomorph_symm_apply (φ b β : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hb : ContDiff ℝ ∞ b) (hβ : ContDiff ℝ ∞ β) (hD : ∀ s, 0 < denominator φ β s) (x : Space) :
    (ambientDiffeomorph φ b β hφ hb hβ hD).symm x = ambientInverse φ b β x := rfl

/-- Actual finite-dimensional coordinate equivalence; it is not an isometry between the Pi and Euclidean norms. -/
def frameLinearEquiv : (E2 × ℝ) ≃ₗ[ℝ] Space where
  toFun x := ![x.1 0, x.1 1, x.2]
  invFun x := (WithLp.toLp 2 ![x 0, x 1], x 2)
  left_inv x := by apply Prod.ext; ext i; fin_cases i <;> rfl; rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' t x := by ext i; fin_cases i <;> rfl

def frame : (E2 × ℝ) ≃L[ℝ] Space := frameLinearEquiv.toContinuousLinearEquiv

@[simp] theorem frame_apply (x : E2 × ℝ) : frame x = ![x.1 0, x.1 1, x.2] := rfl

/-- Literal source plane inclusion in the actual native Pi target. -/
def planeInclusion (p : E2) : Space := frame (p,0)

def planeCoordinates (x : Space) : E2 := (frame.symm x).1

theorem planeCoordinates_leftInverse : LeftInverse planeCoordinates planeInclusion := by
  intro p
  exact congrArg Prod.fst (frame.symm_apply_apply (p,0))

theorem planeInclusion_smooth : ContDiff ℝ ∞ planeInclusion := frame.contDiff.comp (contDiff_id.prodMk contDiff_const)

theorem planeCoordinates_smooth : ContDiff ℝ ∞ planeCoordinates := contDiff_fst.comp frame.symm.contDiff

theorem ambientMap_planeInclusion (φ b β : ℝ → ℝ) (p : E2) :
    ambientMap φ b β (planeInclusion p) = ribbonMap φ b β p := by
  ext i
  fin_cases i <;> simp [ambientMap, planeInclusion, frame_apply, ribbonMap]

theorem ambientInverse_ribbon (φ b β : ℝ → ℝ) (hD : ∀ s, 0 < denominator φ β s) (p : E2) :
    ambientInverse φ b β (ribbonMap φ b β p) = frame (p,0) := by
  rw [← ambientMap_planeInclusion φ b β p]
  exact ambientInverse_leftInverse φ b β hD (planeInclusion p)

/-- Explicit global ribbon left inverse, with no extension or embedding certificate. -/
def ribbonLeftInverse (φ b β : ℝ → ℝ) (x : Space) : E2 := planeCoordinates (ambientInverse φ b β x)

theorem ribbonLeftInverse_leftInverse (φ b β : ℝ → ℝ) (hD : ∀ s, 0 < denominator φ β s) :
    LeftInverse (ribbonLeftInverse φ b β) (ribbonMap φ b β) := by
  intro p
  rw [ribbonLeftInverse, ambientInverse_ribbon φ b β hD]
  exact planeCoordinates_leftInverse p

theorem ribbonMap_smooth (φ b β : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hb : ContDiff ℝ ∞ b) (hβ : ContDiff ℝ ∞ β) : ContDiff ℝ ∞ (ribbonMap φ b β) := by
  have hEq : ribbonMap φ b β = ambientMap φ b β ∘ planeInclusion := funext (fun p => (ambientMap_planeInclusion φ b β p).symm)
  rw [hEq]
  exact (ambientMap_smooth φ b β hφ hb hβ).comp planeInclusion_smooth

theorem ribbonLeftInverse_smooth (φ b β : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hb : ContDiff ℝ ∞ b) (hβ : ContDiff ℝ ∞ β) (hD : ∀ s, 0 < denominator φ β s) :
    ContDiff ℝ ∞ (ribbonLeftInverse φ b β) :=
  planeCoordinates_smooth.comp (ambientInverse_smooth φ b β hφ hb hβ hD)

theorem ribbonMap_injective (φ b β : ℝ → ℝ) (hD : ∀ s, 0 < denominator φ β s) : Injective (ribbonMap φ b β) :=
  (ribbonLeftInverse_leftInverse φ b β hD).injective

theorem ribbonMap_isEmbedding (φ b β : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hb : ContDiff ℝ ∞ b) (hβ : ContDiff ℝ ∞ β) (hD : ∀ s, 0 < denominator φ β s) :
    IsEmbedding (ribbonMap φ b β) :=
  (ribbonLeftInverse_leftInverse φ b β hD).isEmbedding
    (ribbonLeftInverse_smooth φ b β hφ hb hβ hD).continuous (ribbonMap_smooth φ b β hφ hb hβ).continuous

/-- Actual global target inverse coordinates are genuine native immersion normal forms. -/
theorem ribbonMap_isImmersionOfComplement (φ b β : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hb : ContDiff ℝ ∞ b) (hβ : ContDiff ℝ ∞ β) (hD : ∀ s, 0 < denominator φ β s) :
    IsImmersionOfComplement ℝ 𝓘(ℝ,E2) 𝓘(ℝ,Space) ∞ (ribbonMap φ b β) := by
  intro p
  let d : OpenPartialHomeomorph E2 E2 := OpenPartialHomeomorph.refl E2
  let c : OpenPartialHomeomorph Space Space := (ambientDiffeomorph φ b β hφ hb hβ hD).symm.toHomeomorph.toOpenPartialHomeomorph
  have hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,E2) ∞ E2 := by
    apply (IsManifold.mem_maximalAtlas_iff_contMDiffOn d).mpr
    exact ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn⟩
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Space) ∞ Space := by
    apply (IsManifold.mem_maximalAtlas_iff_contMDiffOn c).mpr
    exact ⟨(ambientInverse_smooth φ b β hφ hb hβ hD).contMDiff.contMDiffOn,
      (ambientMap_smooth φ b β hφ hb hβ).contMDiff.contMDiffOn⟩
  apply IsImmersionAtOfComplement.mk_of_charts frame d c (by simp [d]) (by simp [c]) hd hc (by simp [c])
  intro u hu
  simpa [d, c, mfld_simps] using ambientInverse_ribbon φ b β hD u

theorem ribbonMap_isSmoothEmbedding (φ b β : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hb : ContDiff ℝ ∞ b) (hβ : ContDiff ℝ ∞ β) (hD : ∀ s, 0 < denominator φ β s) :
    IsSmoothEmbedding 𝓘(ℝ,E2) 𝓘(ℝ,Space) ∞ (ribbonMap φ b β) :=
  ⟨(ribbonMap_isImmersionOfComplement φ b β hφ hb hβ hD).isImmersion,
    ribbonMap_isEmbedding φ b β hφ hb hβ hD⟩


/-- The actual ambient derivative as a bounded linear map in the native Pi space. -/
def ambientDerivative (φ b β : ℝ → ℝ) (x : Space) : Space →L[ℝ] Space :=
  ContinuousLinearMap.pi (fun i =>
    ![ContinuousLinearMap.proj 0,
      (x 1 * deriv (cosCoefficient φ) (x 0) - x 2 * deriv (splitCoefficient φ β) (x 0)) • ContinuousLinearMap.proj 0 +
        cosCoefficient φ (x 0) • ContinuousLinearMap.proj 1 - splitCoefficient φ β (x 0) • ContinuousLinearMap.proj 2,
      (deriv b (x 0) + x 1 * deriv (splitCoefficient φ β) (x 0) + x 2 * deriv (cosCoefficient φ) (x 0)) • ContinuousLinearMap.proj 0 +
        splitCoefficient φ β (x 0) • ContinuousLinearMap.proj 1 + cosCoefficient φ (x 0) • ContinuousLinearMap.proj 2] i)

/-- Differentiation of the literal actual coordinate formulas, not a matrix substitute. -/
theorem ambientMap_hasFDerivAt (φ b β : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hb : ContDiff ℝ ∞ b) (hβ : ContDiff ℝ ∞ β) (x : Space) :
    HasFDerivAt (ambientMap φ b β) (ambientDerivative φ b β x) x := by
  let P : Fin 3 → Space →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  have hC := ((cosCoefficient_smooth φ hφ).differentiable (by simp) (x 0)).hasDerivAt.hasFDerivAt.comp x (P 0).hasFDerivAt
  have hA := ((splitCoefficient_smooth φ β hφ hβ).differentiable (by simp) (x 0)).hasDerivAt.hasFDerivAt.comp x (P 0).hasFDerivAt
  have hB := (hb.differentiable (by simp) (x 0)).hasDerivAt.hasFDerivAt.comp x (P 0).hasFDerivAt
  apply hasFDerivAt_pi''
  intro i
  fin_cases i
  · convert! (P 0).hasFDerivAt using 1
  · convert! (((P 1).hasFDerivAt.mul hC).sub ((P 2).hasFDerivAt.mul hA)) using 1
    ext v
    simp [ambientDerivative, P, ContinuousLinearMap.toSpanSingleton_apply]
    ring
  · convert! ((hB.add ((P 1).hasFDerivAt.mul hA)).add ((P 2).hasFDerivAt.mul hC)) using 1
    ext v
    simp [ambientDerivative, P, ContinuousLinearMap.toSpanSingleton_apply]
    ring

theorem ambientMap_fderiv (φ b β : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hb : ContDiff ℝ ∞ b) (hβ : ContDiff ℝ ∞ β) (x : Space) :
    fderiv ℝ (ambientMap φ b β) x = ambientDerivative φ b β x :=
  (ambientMap_hasFDerivAt φ b β hφ hb hβ x).fderiv

/-- Actual derivative matrix in the native ordered coordinate basis. -/
def ambientJacobian (φ b β : ℝ → ℝ) (x : Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => fderiv ℝ (ambientMap φ b β) x (Pi.single j 1) i

theorem ambientJacobian_eq (φ b β : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hb : ContDiff ℝ ∞ b) (hβ : ContDiff ℝ ∞ β) (x : Space) :
    ambientJacobian φ b β x =
      ![![1,0,0],
        ![x 1 * deriv (cosCoefficient φ) (x 0) - x 2 * deriv (splitCoefficient φ β) (x 0), cosCoefficient φ (x 0), -splitCoefficient φ β (x 0)],
        ![deriv b (x 0) + x 1 * deriv (splitCoefficient φ β) (x 0) + x 2 * deriv (cosCoefficient φ) (x 0), splitCoefficient φ β (x 0), cosCoefficient φ (x 0)]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ambientJacobian, ambientMap_fderiv φ b β hφ hb hβ x, ambientDerivative]

theorem ambientJacobian_det (φ b β : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hb : ContDiff ℝ ∞ b) (hβ : ContDiff ℝ ∞ β) (x : Space) :
    (ambientJacobian φ b β x).det = denominator φ β (x 0) := by
  rw [ambientJacobian_eq φ b β hφ hb hβ x, denominator_eq]
  simp [Matrix.det_fin_three]
  ring

theorem ambientJacobian_det_pos (φ b β : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hb : ContDiff ℝ ∞ b) (hβ : ContDiff ℝ ∞ β) (hD : ∀ s, 0 < denominator φ β s) (x : Space) :
    0 < (ambientJacobian φ b β x).det := by
  rw [ambientJacobian_det φ b β hφ hb hβ x]
  exact hD (x 0)

/-- The actual linear source-plane derivative, with the original E2 norm. -/
def planeInclusionCLM : E2 →L[ℝ] Space := frame.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E2 ℝ)

theorem planeInclusion_hasFDerivAt (p : E2) : HasFDerivAt planeInclusion planeInclusionCLM p :=
  planeInclusionCLM.hasFDerivAt

theorem ribbonMap_fderiv (φ b β : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hb : ContDiff ℝ ∞ b) (hβ : ContDiff ℝ ∞ β) (p : E2) :
    fderiv ℝ (ribbonMap φ b β) p = (ambientDerivative φ b β (planeInclusion p)).comp planeInclusionCLM := by
  have hEq : ribbonMap φ b β = ambientMap φ b β ∘ planeInclusion := funext (fun p => (ambientMap_planeInclusion φ b β p).symm)
  rw [hEq, fderiv_comp p ((ambientMap_smooth φ b β hφ hb hβ).differentiable (by simp) _)
    (planeInclusion_hasFDerivAt p).differentiableAt, ambientMap_fderiv φ b β hφ hb hβ, (planeInclusion_hasFDerivAt p).fderiv]

theorem ribbonMap_fderiv_apply (φ b β : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hb : ContDiff ℝ ∞ b) (hβ : ContDiff ℝ ∞ β) (p v : E2) :
    fderiv ℝ (ribbonMap φ b β) p v =
      ![v 0, (p 1 * deriv (cosCoefficient φ) (p 0)) * v 0 + cosCoefficient φ (p 0) * v 1,
        (deriv b (p 0) + p 1 * deriv (splitCoefficient φ β) (p 0)) * v 0 + splitCoefficient φ β (p 0) * v 1] := by
  rw [ribbonMap_fderiv φ b β hφ hb hβ p]
  ext i
  fin_cases i <;> simp [ambientDerivative, planeInclusionCLM, planeInclusion, frame_apply]

theorem ribbonMap_fderiv_injective (φ b β : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hb : ContDiff ℝ ∞ b) (hβ : ContDiff ℝ ∞ β) (hD : ∀ s, 0 < denominator φ β s) (p : E2) :
    Injective (fderiv ℝ (ribbonMap φ b β) p) := by
  have hId : ribbonLeftInverse φ b β ∘ ribbonMap φ b β = id := (ribbonLeftInverse_leftInverse φ b β hD).comp_eq_id
  have hChain := fderiv_comp p ((ribbonLeftInverse_smooth φ b β hφ hb hβ hD).differentiable (by simp) _)
    ((ribbonMap_smooth φ b β hφ hb hβ).differentiable (by simp) p)
  rw [hId, fderiv_id] at hChain
  intro v w hvw
  have hv := congrArg (fun L : E2 →L[ℝ] E2 => L v) hChain
  have hw := congrArg (fun L : E2 →L[ℝ] E2 => L w) hChain
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv hw
  exact hv.trans ((congrArg (fderiv ℝ (ribbonLeftInverse φ b β) (ribbonMap φ b β p)) hvw).trans hw.symm)

theorem ribbonMap_rank_two (φ b β : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hb : ContDiff ℝ ∞ b) (hβ : ContDiff ℝ ∞ β) (hD : ∀ s, 0 < denominator φ β s) (p : E2) :
    Module.finrank ℝ (fderiv ℝ (ribbonMap φ b β) p).range = 2 := by
  rw [LinearMap.finrank_range_of_inj (ribbonMap_fderiv_injective φ b β hφ hb hβ hD p)]
  simp [E2]

/-- The actual ordered(s,u) normal is the actual coordinate cross product of derivative columns. -/
def orderedNormal (φ b β : ℝ → ℝ) (p : E2) : Space :=
  crossProduct (fderiv ℝ (ribbonMap φ b β) p (basis2 0)) (fderiv ℝ (ribbonMap φ b β) p (basis2 1))

theorem orderedNormal_eq (φ b β : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hb : ContDiff ℝ ∞ b) (hβ : ContDiff ℝ ∞ β) (p : E2) :
    orderedNormal φ b β p =
      ![p 1 * (deriv (cosCoefficient φ) (p 0) * splitCoefficient φ β (p 0) -
          deriv (splitCoefficient φ β) (p 0) * cosCoefficient φ (p 0)) - deriv b (p 0) * cosCoefficient φ (p 0),
        -splitCoefficient φ β (p 0), cosCoefficient φ (p 0)] := by
  unfold orderedNormal
  rw [ribbonMap_fderiv_apply φ b β hφ hb hβ p, ribbonMap_fderiv_apply φ b β hφ hb hβ p, cross_apply]
  ext i
  fin_cases i <;> simp [basis2]
  all_goals ring

theorem orderedNormal_ne_zero (φ b β : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hb : ContDiff ℝ ∞ b) (hβ : ContDiff ℝ ∞ β) (hD : ∀ s, 0 < denominator φ β s) (p : E2) :
    orderedNormal φ b β p ≠ 0 := by
  intro hn
  have h1 := congrArg (fun x : Space => x 1) hn
  have h2 := congrArg (fun x : Space => x 2) hn
  rw [orderedNormal_eq φ b β hφ hb hβ p] at h1 h2
  simp at h1 h2
  have hp := hD (p 0)
  rw [denominator_eq, h1, h2] at hp
  norm_num at hp

/-- The actual Euclidean normal is obtained through the canonical continuous linear equivalence. -/
def euclideanNormal (φ b β : ℝ → ℝ) (p : E2) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm (orderedNormal φ b β p)

theorem euclideanNormal_inner_tangent_zero (φ b β : ℝ → ℝ) (p : E2) (i : Fin 2) :
    ⟪euclideanNormal φ b β p,
      (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm (fderiv ℝ (ribbonMap φ b β) p (basis2 i))⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  change (∑ j : Fin 3, ⟪orderedNormal φ b β p j, fderiv ℝ (ribbonMap φ b β) p (basis2 i) j⟫_ℝ) = 0
  simp only [Real.inner_apply]
  change dotProduct (orderedNormal φ b β p) (fderiv ℝ (ribbonMap φ b β) p (basis2 i)) = 0
  rw [dotProduct_comm]
  fin_cases i
  · exact dot_self_cross _ _
  · exact dot_cross_self _ _

theorem euclideanNormal_ne_zero (φ b β : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hb : ContDiff ℝ ∞ b) (hβ : ContDiff ℝ ∞ β) (hD : ∀ s, 0 < denominator φ β s) (p : E2) :
    euclideanNormal φ b β p ≠ 0 := by
  intro hn
  exact orderedNormal_ne_zero φ b β hφ hb hβ hD p
    ((EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm.injective (by simpa only [euclideanNormal, map_zero] using hn))

/-- Actual fixed native disk restriction is a verified strong smooth embedding caller. -/
theorem nativeDiskRestriction_isSmoothEmbedding (φ b β : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hb : ContDiff ℝ ∞ b) (hβ : ContDiff ℝ ∞ β) (hD : ∀ s, 0 < denominator φ β s) :
    IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ,Space) ∞ (StandardDiskSpaceImmersion.restriction (ribbonMap φ b β)) :=
  StandardDiskSpaceImmersion.global_restriction_isSmoothEmbedding _ (ribbonMap_smooth φ b β hφ hb hβ)
    (fun p => ribbonMap_fderiv_injective φ b β hφ hb hβ hD p) (ribbonMap_injective φ b β hD).injOn

/-- An actual global helicoidal ribbon supplies a concrete non-flat caller. -/
theorem helicalRibbon_isSmoothEmbedding :
    IsSmoothEmbedding 𝓘(ℝ,E2) 𝓘(ℝ,Space) ∞ (ribbonMap id (fun _ => 0) (fun _ => 1)) := by
  apply ribbonMap_isSmoothEmbedding _ _ _ contDiff_id contDiff_const contDiff_const
  intro s
  change 0 < Real.cos s ^ 2 + 1 ^ 2 * Real.sin s ^ 2
  rw [one_pow, one_mul, Real.cos_sq_add_sin_sq]
  norm_num

end KnotHolonomy.Geometry.SplitTwistRibbon
