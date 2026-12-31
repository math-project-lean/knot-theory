import KnotHolonomy.Dots.Development.ReferenceConnection.Cutoff
import KnotHolonomy.Dots.Development.ReferenceConnection.Pullback
import KnotHolonomy.Dots.Development.SmoothTorusDescent.AngularForm

/-!
# The actual cutoff meridional form on the punctured normal-tube source

The complex normal coordinate is the inverse of the same orthonormal coordinate
map used by the actual boundary torus. The angular differential is literally
Im(z⁻¹ dz), evaluated on the actual source tangent. It is smooth only off the zero
normal section, as required for the knot complement.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Function Filter Set Topology Manifold Bundle

namespace KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections

attribute [local instance] LieRing.ofAssociativeRing

/-- The genuine inverse orthonormal normal-coordinate map. -/
def normalComplexCLM : E2 →L[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- The actual complex normal coordinate of the existing tube source. -/
def normalComplex (p : Source) : ℂ := normalComplexCLM p.2

theorem normalComplex_norm (p : Source) : ‖normalComplex p‖ = ‖p.2‖ :=
  Complex.orthonormalBasisOneI.repr.symm.norm_map p.2

theorem normalComplex_ne_zero {p : Source} (hp : p.2 ≠ 0) : normalComplex p ≠ 0 := by
  intro h
  apply hp
  apply norm_eq_zero.mp
  rw [← normalComplex_norm, h, norm_zero]

/-- The zero section is removed in the actual source. -/
def puncturedSource : Set Source := {p | p.2 ≠ 0}

theorem puncturedSource_isOpen : IsOpen puncturedSource :=
  isOpen_ne_fun continuous_snd continuous_const

theorem normalComplex_contMDiff : ContMDiff sourceModel 𝓘(ℝ, ℂ) ∞ normalComplex :=
  normalComplexCLM.contMDiff.comp contMDiff_snd

/-- The genuine angular differential on actual tube-source tangents. -/
def sourceAngularForm (p : Source) : TangentSpace sourceModel p →L[ℝ] ℝ :=
  Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (normalComplex p)⁻¹).comp
    (mvfderiv sourceModel normalComplex p))

@[simp] theorem sourceAngularForm_apply (p : Source) (u : TangentSpace sourceModel p) :
    sourceAngularForm p u = ((normalComplex p)⁻¹ * mvfderiv sourceModel normalComplex p u).im := rfl

/-- Actual ambient normal velocities vary smoothly on the actual source tangent bundle. -/
theorem normalVelocity_contMDiff :
    ContMDiff sourceModel.tangent 𝓘(ℝ, ℂ) ∞
      (fun u : TangentBundle sourceModel Source => mvfderiv sourceModel normalComplex u.proj u.2) :=
  (contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ) (n := ∞)).comp
    (normalComplex_contMDiff.contMDiff_tangentMap (by simp))

/-- Smoothness of Im(z⁻¹ dz) is proved on the genuine punctured normal source. -/
theorem sourceAngularForm_contMDiffOn :
    ContMDiffOn sourceModel.tangent 𝓘(ℝ, ℝ) ∞
      (fun u : TangentBundle sourceModel Source => sourceAngularForm u.proj u.2)
      {u | u.proj ∈ puncturedSource} := by
  have hb : ContMDiff sourceModel.tangent sourceModel ∞
      (fun u : TangentBundle sourceModel Source => u.proj) := contMDiff_proj _
  have hc := normalComplex_contMDiff.comp hb
  have hmul : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ (fun p : ℂ × ℂ => p.1 * p.2) :=
    (contDiff_fst.mul contDiff_snd).contMDiff
  intro u hu
  have hi : ContDiffAt ℝ ∞ (fun z : ℂ => z⁻¹) (normalComplex u.proj) :=
    contDiffAt_id.inv (normalComplex_ne_zero hu)
  have hinv := hi.contMDiffAt.comp u (hc u)
  have hprod := hmul.contMDiffAt.comp u (hinv.prodMk_space (normalVelocity_contMDiff u))
  exact (Complex.imCLM.contMDiff.contMDiffAt.comp u hprod).contMDiffWithinAt

/-- The actual normal-tube reference form, with its literal negative boundary sign. -/
def sourceReferenceForm (K : Representative) (omega : ℝ) : TangentMatrixForm sourceModel (M := Source) :=
  fun p => radialCutoff K p.2 • (sourceAngularForm p).smulRight (-omega • H)

@[simp] theorem sourceReferenceForm_apply (K : Representative) (omega : ℝ)
    (p : Source) (u : TangentSpace sourceModel p) :
    sourceReferenceForm K omega p u = radialCutoff K p.2 • (sourceAngularForm p u • (-omega • H)) := rfl

theorem sourceReferenceForm_mem_su2 (K : Representative) (omega : ℝ)
    (p : Source) (u : TangentSpace sourceModel p) : sourceReferenceForm K omega p u ∈ su2 :=
  su2.smul_mem _ (su2.smul_mem _ (su2.smul_mem _ H_mem_su2))

/-- The source reference form is smooth on the actual punctured-source tangent bundle. -/
theorem sourceReferenceForm_contMDiffOn (K : Representative) (omega : ℝ) :
    ContMDiffOn sourceModel.tangent 𝓘(ℝ, Matrix2) ∞
      (fun u : TangentBundle sourceModel Source => sourceReferenceForm K omega u.proj u.2)
      {u | u.proj ∈ puncturedSource} := by
  have hb : ContMDiff sourceModel.tangent sourceModel ∞
      (fun u : TangentBundle sourceModel Source => u.proj) := contMDiff_proj _
  have hc := ((radialCutoff_contDiff K).contMDiff.comp contMDiff_snd).comp hb
  exact hc.contMDiffOn.smul (sourceAngularForm_contMDiffOn.smul contMDiffOn_const)

/-- The coefficient is exactly the meridional normal form inside the chosen inner radius. -/
theorem sourceReferenceForm_near (K : Representative) (omega : ℝ) (p : Source)
    (hp : ‖p.2‖ ≤ innerRadius K) :
    sourceReferenceForm K omega p = (sourceAngularForm p).smulRight (-omega • H) := by
  rw [sourceReferenceForm, radialCutoff_eq_one K hp, one_smul]

/-- The source form vanishes identically outside the smaller cutoff radius. -/
theorem sourceReferenceForm_zero (K : Representative) (omega : ℝ) (p : Source)
    (hp : outerRadius K ≤ ‖p.2‖) : sourceReferenceForm K omega p = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  change radialCutoff K p.2 • (sourceAngularForm p u • (-omega • H)) = 0
  rw [radialCutoff_eq_zero K hp, zero_smul]

end KnotHolonomy.Dots.Development.ReferenceConnection
