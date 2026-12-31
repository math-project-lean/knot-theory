import KnotHolonomy.FullContracts20261013.ASDSectors
import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverGaugeDerivative

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option maxHeartbeats 42000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter
open scoped _root_.Topology ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 H)

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalPhasePowersDifferentiateWithTheActualAngularCoefficient

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- Fix the ordering before comparing the two versions of the angular form. -/
private theorem normalPair (w : Model 4) :
    ASDGeometry.normalProjection w 0 = w 2 ∧
    ASDGeometry.normalProjection w 1 = w 3 := by
  simp [ASDGeometry.normalProjection, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left]

private theorem normalSquare (z : Model 2) :
    ‖z‖ ^ 2 = (z 0)^2 + (z 1)^2 := by
  rw [← real_inner_self_eq_norm_sq, NormalCone.inner_coordinates, sq, sq]

private theorem positiveTurn (z u : Model 2) :
    ⟪NormalCone.quarterTurn z, u⟫_ℝ = z 0 * u 1 - z 1 * u 0 := by
  rw [NormalCone.inner_coordinates]
  change -z 1 * u 0 + z 0 * u 1 = _
  ring

/-- Cartesian evaluation of the polar one-form.  Both the unit vector
and the extra factor in dθ contribute an inverse radius. -/
private theorem planeAngle (z u : Model 2) (hz : z ≠ 0) :
    NormalCone.thetaForm z u =
      (z 0 * u 1 - z 1 * u 0) / ((z 0)^2 + (z 1)^2) := by
  rw [NormalCone.thetaForm_eq hz]
  change ‖z‖⁻¹ * NormalCone.angularForm z u = _
  rw [NormalCone.angularForm_apply, NormalCone.angularUnit,
    real_inner_smul_left, positiveTurn, ← normalSquare, div_eq_mul_inv, ← inv_pow]
  ring

private theorem pullbackAngle {w : Model 4}
    (hw : ASDGeometry.normalProjection w ≠ 0) (v : Model 4) :
    NormalCone.thetaForm (ASDGeometry.normalProjection w)
      (ASDGeometry.normalProjection v) = ASDGeometry.angularCoefficient w v := by
  rw [planeAngle _ _ hw, (normalPair w).1, (normalPair w).2,
    (normalPair v).1, (normalPair v).2]
  rfl

/-- The full matrix is pulled back first, so the derivative on the
normal plane is applied to the projected direction as well. -/
private def gauge (ell : ℕ) (z : Model 4) : Matrix2 :=
  (CompatibleCover.killingGauge ell (ASDGeometry.normalProjection z) : Matrix2)

private theorem smoothGauge (ell : ℕ) {w : Model 4}
    (hw : ASDGeometry.normalProjection w ≠ 0) :
    ContDiffAt ℝ ∞ (gauge ell) w := by
  exact (CompatibleCover.killingGauge_contDiffAt ell hw).comp w
    ASDGeometry.normalProjection.contDiff.contDiffAt

private theorem gaugeDerivative (ell : ℕ) {w : Model 4}
    (hw : ASDGeometry.normalProjection w ≠ 0) (v : Model 4) :
    fderiv ℝ (gauge ell) w v =
      (-(ell : ℝ) * ASDGeometry.angularCoefficient w v) • (H * gauge ell w) := by
  let k : Model 2 → Matrix2 := fun z => (CompatibleCover.killingGauge ell z : Matrix2)
  have hk : DifferentiableAt ℝ k (ASDGeometry.normalProjection w) :=
    (CompatibleCover.killingGauge_contDiffAt ell hw).differentiableAt (by simp)
  have hchain := hk.hasFDerivAt.comp w ASDGeometry.normalProjection.hasFDerivAt
  calc
    fderiv ℝ (gauge ell) w v =
        fderiv ℝ k (ASDGeometry.normalProjection w) (ASDGeometry.normalProjection v) := by
      change fderiv ℝ (k ∘ ASDGeometry.normalProjection) w v = _
      rw [hchain.fderiv]
      rfl
    _ = (-(ell : ℝ) * NormalCone.thetaForm (ASDGeometry.normalProjection w)
          (ASDGeometry.normalProjection v)) • (H * gauge ell w) :=
      CompatibleCover.killingGauge_fderiv ell hw (ASDGeometry.normalProjection v)
    _ = _ := by rw [pullbackAngle hw]

/-- The totalized circle gauge has these entries even at the origin.
Only the *derivative* below needs the punctured-plane hypothesis. -/
private theorem matrixEntries (ell : ℕ) (w : Model 4) :
    let c := CompatibleCover.normalPhase (ASDGeometry.normalProjection w)
    gauge ell w 0 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) ∧
    gauge ell w 1 1 = ((c ^ ell : Circle) : ℂ) := by
  intro c
  have he : gauge ell w =
      (CompatibleCover.circleDiagonal ((c ^ ell)⁻¹) : Matrix2) := rfl
  rw [he, CompatibleCover.circleDiagonal_coe]
  constructor
  · rfl
  · change (((c ^ ell)⁻¹ : Circle) : ℂ)⁻¹ = ((c ^ ell : Circle) : ℂ)
    rw [Circle.coe_inv, inv_inv]

private def readEntry (i : Fin 2) : Matrix2 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A : Matrix2 => A i i
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

private theorem smoothEntry (ell : ℕ) (i : Fin 2) {w : Model 4}
    (hw : ASDGeometry.normalProjection w ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => gauge ell z i i) w :=
  (readEntry i).contDiff.contDiffAt.comp w (smoothGauge ell hw)

private theorem entryDerivative (ell : ℕ) (i : Fin 2) {w : Model 4}
    (hw : ASDGeometry.normalProjection w ≠ 0) (v : Model 4) :
    fderiv ℝ (fun z => gauge ell z i i) w v =
      (-(ell : ℝ) * ASDGeometry.angularCoefficient w v) • (H * gauge ell w) i i := by
  have hg := (smoothGauge ell hw).differentiableAt (by simp)
  have he := (readEntry i).hasFDerivAt.comp w hg.hasFDerivAt
  change fderiv ℝ (readEntry i ∘ gauge ell) w v = _
  rw [he.fderiv, ContinuousLinearMap.comp_apply, gaugeDerivative ell hw]
  rfl

private theorem generatorFirst (A : Matrix2) :
    (H * A) 0 0 = Complex.I * A 0 0 := by
  simp [H, Matrix.mul_apply, Fin.sum_univ_two]

private theorem generatorSecond (A : Matrix2) :
    (H * A) 1 1 = -Complex.I * A 1 1 := by
  simp [H, Matrix.mul_apply, Fin.sum_univ_two]

/-- In the second coordinate the negative exponential and the negative
eigenvalue of H cancel. -/
private theorem secondDerivative (ell : ℕ) {w : Model 4}
    (hw : ASDGeometry.normalProjection w ≠ 0) (v : Model 4) :
    fderiv ℝ (fun z => gauge ell z 1 1) w v =
      Complex.I * (ell : ℂ) * (ASDGeometry.angularCoefficient w v : ℂ) *
        gauge ell w 1 1 := by
  rw [entryDerivative ell 1 hw, generatorSecond, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_natCast]
  ring

private theorem firstDerivative (ell : ℕ) {w : Model 4}
    (hw : ASDGeometry.normalProjection w ≠ 0) (v : Model 4) :
    fderiv ℝ (fun z => gauge ell z 0 0) w v =
      -Complex.I * (ell : ℂ) * (ASDGeometry.angularCoefficient w v : ℂ) *
        gauge ell w 0 0 := by
  rw [entryDerivative ell 0 hw, generatorFirst, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_natCast]
  ring

private def pos (ell : ℕ) (z : Model 4) : ℂ :=
  ((CompatibleCover.normalPhase (ASDGeometry.normalProjection z) ^ ell : Circle) : ℂ)

private def negPhase (ell : ℕ) (z : Model 4) : ℂ :=
  (((CompatibleCover.normalPhase (ASDGeometry.normalProjection z) ^ ell)⁻¹ : Circle) : ℂ)

private theorem posEntry (ell : ℕ) :
    pos ell = fun z => gauge ell z 1 1 := by
  funext z
  exact (matrixEntries ell z).2.symm

private theorem negEntry (ell : ℕ) :
    negPhase ell = fun z => gauge ell z 0 0 := by
  funext z
  exact (matrixEntries ell z).1.symm

private theorem phaseDifferentials (ell : ℕ) {w : Model 4}
    (hw : ASDGeometry.normalProjection w ≠ 0) (v : Model 4) :
    fderiv ℝ (pos ell) w v =
      Complex.I * (ell : ℂ) * (ASDGeometry.angularCoefficient w v : ℂ) * pos ell w ∧
    fderiv ℝ (negPhase ell) w v =
      -Complex.I * (ell : ℂ) * (ASDGeometry.angularCoefficient w v : ℂ) * negPhase ell w := by
  rw [posEntry, negEntry]
  exact ⟨secondDerivative ell hw v, firstDerivative ell hw v⟩

/-- Multiplying by the opposite phase eliminates the value of the
chosen trivialization. -/
private theorem logarithmic (ell : ℕ) {w : Model 4}
    (hw : ASDGeometry.normalProjection w ≠ 0) (v : Model 4) :
    negPhase ell w * fderiv ℝ (pos ell) w v =
      Complex.I * (ell : ℂ) * (ASDGeometry.angularCoefficient w v : ℂ) ∧
    pos ell w * fderiv ℝ (negPhase ell) w v =
      -Complex.I * (ell : ℂ) * (ASDGeometry.angularCoefficient w v : ℂ) := by
  have hi : negPhase ell w * pos ell w = 1 := by
    unfold negPhase pos
    rw [Circle.coe_inv, inv_mul_cancel₀ (Circle.coe_ne_zero _)]
  have hj : pos ell w * negPhase ell w = 1 := by
    rw [mul_comm, hi]
  obtain ⟨hp, hm⟩ := phaseDifferentials ell hw v
  constructor
  · rw [hp, mul_left_comm, hi, mul_one]
  · rw [hm, mul_left_comm, hj, mul_one]

private theorem vanishing (ell : ℕ) {w : Model 4}
    (hw : ASDGeometry.normalProjection w ≠ 0) (v : Model 4)
    (hv : ASDGeometry.angularCoefficient w v = 0) :
    fderiv ℝ (pos ell) w v = 0 ∧ fderiv ℝ (negPhase ell) w v = 0 := by
  obtain ⟨hp, hm⟩ := phaseDifferentials ell hw v
  rw [hp, hm, hv]
  simp

private theorem tangentVanishing (ell : ℕ) {w : Model 4}
    (hw : ASDGeometry.normalProjection w ≠ 0) (v : Model 4)
    (hv : ASDGeometry.normalProjection v = 0) :
    fderiv ℝ (pos ell) w v = 0 ∧ fderiv ℝ (negPhase ell) w v = 0 := by
  apply vanishing ell hw v
  rw [← pullbackAngle hw v, hv, map_zero]

private theorem radialVanishing (ell : ℕ) {w : Model 4}
    (hw : ASDGeometry.normalProjection w ≠ 0) :
    fderiv ℝ (pos ell) w w = 0 ∧ fderiv ℝ (negPhase ell) w w = 0 := by
  apply vanishing ell hw w
  unfold ASDGeometry.angularCoefficient
  rw [mul_comm (w 3) (w 2), sub_self, zero_div]

/-- Nonvanishing is needed at the base point only.  The denominator
must be read from the same ordered normal coordinates as the phase. -/
private theorem denominatorNonzero {w : Model 4}
    (hw : ASDGeometry.normalProjection w ≠ 0) :
    (w 2)^2 + (w 3)^2 ≠ 0 := by
  have he := normalSquare (ASDGeometry.normalProjection w)
  rw [(normalPair w).1, (normalPair w).2] at he
  rw [← he]
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)

/-- The first-order correction itself is smooth on every punctured
chart, including points on the polar branch cut. -/
private theorem smoothAngle {w : Model 4}
    (hw : ASDGeometry.normalProjection w ≠ 0) (v : Model 4) :
    ContDiffAt ℝ ∞ (fun z => ASDGeometry.angularCoefficient z v) w := by
  let coord : Fin 4 → Model 4 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ)
  have h₂ : ContDiffAt ℝ ∞ (fun z : Model 4 => z 2) w :=
    (coord 2).contDiff.contDiffAt
  have h₃ : ContDiffAt ℝ ∞ (fun z : Model 4 => z 3) w :=
    (coord 3).contDiff.contDiffAt
  have hv₂ : ContDiffAt ℝ ∞ (fun _ : Model 4 => v 2) w := contDiffAt_const
  have hv₃ : ContDiffAt ℝ ∞ (fun _ : Model 4 => v 3) w := contDiffAt_const
  have hn : ContDiffAt ℝ ∞ (fun z : Model 4 => z 2 * v 3 - z 3 * v 2) w :=
    (h₂.mul hv₃).sub (h₃.mul hv₂)
  have hd : ContDiffAt ℝ ∞ (fun z : Model 4 => (z 2)^2 + (z 3)^2) w :=
    (h₂.pow 2).add (h₃.pow 2)
  exact hn.div hd (denominatorNonzero hw)

/-- Product rule for a complex coefficient with a real source. -/
private theorem complexProduct {f g : Model 4 → ℂ} {w : Model 4}
    (hf : ContDiffAt ℝ ∞ f w) (hg : ContDiffAt ℝ ∞ g w) (v : Model 4) :
    fderiv ℝ (fun z => f z * g z) w v =
      f w * fderiv ℝ g w v + g w * fderiv ℝ f w v := by
  rw [fderiv_fun_mul (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))]
  rfl

private theorem scalarTransport (ell : ℕ) {w : Model 4}
    (hw : ASDGeometry.normalProjection w ≠ 0)
    (hp : ContDiffAt ℝ ∞ (pos ell) w)
    (hm : ContDiffAt ℝ ∞ (negPhase ell) w)
    (g : Model 4 → ℂ) (hg : ContDiffAt ℝ ∞ g w) (v : Model 4) :
    fderiv ℝ (fun z => pos ell z * g z) w v =
      pos ell w * fderiv ℝ g w v +
        (((ell : ℝ) * ASDGeometry.angularCoefficient w v : ℝ) : ℂ) *
          (Complex.I * (pos ell w * g w)) ∧
    fderiv ℝ (fun z => negPhase ell z * g z) w v =
      negPhase ell w * fderiv ℝ g w v -
        (((ell : ℝ) * ASDGeometry.angularCoefficient w v : ℝ) : ℂ) *
          (Complex.I * (negPhase ell w * g w)) := by
  obtain ⟨hdp, hdm⟩ := phaseDifferentials ell hw v
  rw [complexProduct hp hg, complexProduct hm hg, hdp, hdm,
    Complex.ofReal_mul, Complex.ofReal_natCast]
  constructor <;> ring

/-- Both charged phases, their logarithmic derivatives, and their
action on smooth scalar sections in the four-dimensional chart. -/
theorem normalPhasePowersDifferentiateWithTheActualAngularCoefficient :
∀ (ell : ℕ),
    let θ := fun z : Model 4 => CompatibleCover.normalPhase (ASDGeometry.normalProjection z)
    let p := fun z : Model 4 => ((θ z ^ ell : Circle) : ℂ)
    let m := fun z : Model 4 => (((θ z ^ ell)⁻¹ : Circle) : ℂ)
    ∀ (w : Model 4), ASDGeometry.normalProjection w ≠ 0 →
      ContDiffAt ℝ ∞ p w ∧ ContDiffAt ℝ ∞ m w ∧
      (∀ v : Model 4,
        fderiv ℝ p w v = Complex.I * (ell : ℂ) * (ASDGeometry.angularCoefficient w v : ℂ) * p w ∧
        fderiv ℝ m w v = -Complex.I * (ell : ℂ) * (ASDGeometry.angularCoefficient w v : ℂ) * m w) ∧
      (∀ v : Model 4,
        m w * fderiv ℝ p w v = Complex.I * (ell : ℂ) * (ASDGeometry.angularCoefficient w v : ℂ) ∧
        p w * fderiv ℝ m w v = -Complex.I * (ell : ℂ) * (ASDGeometry.angularCoefficient w v : ℂ)) ∧
      (∀ v : Model 4, ASDGeometry.normalProjection v = 0 →
        fderiv ℝ p w v = 0 ∧ fderiv ℝ m w v = 0) ∧
      fderiv ℝ p w w = 0 ∧ fderiv ℝ m w w = 0 ∧
      (∀ v : Model 4, ContDiffAt ℝ ∞ (fun z => ASDGeometry.angularCoefficient z v) w) ∧
      ∀ g : Model 4 → ℂ, ContDiffAt ℝ ∞ g w →
        ContDiffAt ℝ ∞ (fun z => p z * g z) w ∧
        ContDiffAt ℝ ∞ (fun z => m z * g z) w ∧
        ∀ v : Model 4,
          fderiv ℝ (fun z => p z * g z) w v =
            p w * fderiv ℝ g w v +
              (((ell : ℝ) * ASDGeometry.angularCoefficient w v : ℝ) : ℂ) *
                (Complex.I * (p w * g w)) ∧
          fderiv ℝ (fun z => m z * g z) w v =
            m w * fderiv ℝ g w v -
              (((ell : ℝ) * ASDGeometry.angularCoefficient w v : ℝ) : ℂ) *
                (Complex.I * (m w * g w)) := by
  intro ell θ p m w hw
  have hp : ContDiffAt ℝ ∞ (pos ell) w := by
    rw [posEntry]
    exact smoothEntry ell 1 hw
  have hm : ContDiffAt ℝ ∞ (negPhase ell) w := by
    rw [negEntry]
    exact smoothEntry ell 0 hw
  obtain ⟨hrp, hrm⟩ := radialVanishing ell hw
  refine ⟨hp, hm, phaseDifferentials ell hw, logarithmic ell hw,
    tangentVanishing ell hw, hrp, hrm, smoothAngle hw, ?_⟩
  intro g hg
  exact ⟨hp.mul hg, hm.mul hg, scalarTransport ell hw hp hm g hg⟩

private theorem checkedExpected :
  ∀ (ell : ℕ),
    let θ := fun z : Model 4 => CompatibleCover.normalPhase (ASDGeometry.normalProjection z)
    let p := fun z : Model 4 => ((θ z ^ ell : Circle) : ℂ)
    let m := fun z : Model 4 => (((θ z ^ ell)⁻¹ : Circle) : ℂ)
    ∀ (w : Model 4), ASDGeometry.normalProjection w ≠ 0 →
      ContDiffAt ℝ ∞ p w ∧ ContDiffAt ℝ ∞ m w ∧
      (∀ v : Model 4,
        fderiv ℝ p w v = Complex.I * (ell : ℂ) * (ASDGeometry.angularCoefficient w v : ℂ) * p w ∧
        fderiv ℝ m w v = -Complex.I * (ell : ℂ) * (ASDGeometry.angularCoefficient w v : ℂ) * m w) ∧
      (∀ v : Model 4,
        m w * fderiv ℝ p w v = Complex.I * (ell : ℂ) * (ASDGeometry.angularCoefficient w v : ℂ) ∧
        p w * fderiv ℝ m w v = -Complex.I * (ell : ℂ) * (ASDGeometry.angularCoefficient w v : ℂ)) ∧
      (∀ v : Model 4, ASDGeometry.normalProjection v = 0 →
        fderiv ℝ p w v = 0 ∧ fderiv ℝ m w v = 0) ∧
      fderiv ℝ p w w = 0 ∧ fderiv ℝ m w w = 0 ∧
      (∀ v : Model 4, ContDiffAt ℝ ∞ (fun z => ASDGeometry.angularCoefficient z v) w) ∧
      ∀ g : Model 4 → ℂ, ContDiffAt ℝ ∞ g w →
        ContDiffAt ℝ ∞ (fun z => p z * g z) w ∧
        ContDiffAt ℝ ∞ (fun z => m z * g z) w ∧
        ∀ v : Model 4,
          fderiv ℝ (fun z => p z * g z) w v =
            p w * fderiv ℝ g w v +
              (((ell : ℝ) * ASDGeometry.angularCoefficient w v : ℝ) : ℂ) *
                (Complex.I * (p w * g w)) ∧
          fderiv ℝ (fun z => m z * g z) w v =
            m w * fderiv ℝ g w v -
              (((ell : ℝ) * ASDGeometry.angularCoefficient w v : ℝ) : ℂ) *
                (Complex.I * (m w * g w)) := normalPhasePowersDifferentiateWithTheActualAngularCoefficient

end KnotHolonomy.ProofExecution20261113.OriginalNormalPhasePowersDifferentiateWithTheActualAngularCoefficient
