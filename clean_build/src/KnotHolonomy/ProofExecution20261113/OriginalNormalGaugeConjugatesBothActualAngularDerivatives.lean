import KnotHolonomy.ProofExecution20261113.OriginalNormalPhasePowersDifferentiateWithTheActualAngularCoefficient
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.Abel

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
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalNormalPhasePowersDifferentiateWithTheActualAngularCoefficient

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalGaugeConjugatesBothActualAngularDerivatives

private def first (v : SU2Model) : SU2Model :=
  WithLp.toLp 2 ![v 0, 0]

private def generator (v : SU2Model) : SU2Model :=
  Complex.I • ((2 : ℂ) • first v - v)

private theorem generatorEntries (v : SU2Model) :
    generator v 0 = Complex.I * v 0 ∧
    generator v 1 = -Complex.I * v 1 := by
  constructor
  · change Complex.I * ((2 : ℂ) * v 0 - v 0) = _
    ring
  · change Complex.I * ((2 : ℂ) * 0 - v 1) = _
    ring

private theorem diagonalProjection (T : SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (a b : ℂ) (ht : ∀ v : SU2Model, T v 0 = a * v 0 ∧ T v 1 = b * v 1)
    (v : SU2Model) :
    first (T v) = T (first v) := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change T v 0 = T (first v) 0
    rw [(ht v).1, (ht (first v)).1]
    rfl
  · change 0 = T (first v) 1
    rw [(ht (first v)).2]
    exact (mul_zero b).symm

private theorem generatorNaturality (T : SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (v : SU2Model) (hp : first (T v) = T (first v)) :
    generator (T v) = T (generator v) := by
  unfold generator
  rw [hp, map_smul, map_sub, map_smul]

/-- Evaluation is real linear even though the coordinate values are complex. -/
private def coord (i : Fin 2) : SU2Model →L[ℝ] ℂ :=
  PiLp.proj 2 (fun _ : Fin 2 => ℂ) i

private theorem readDerivative {h : Model 4 → SU2Model} {w : Model 4}
    (hh : ContDiffAt ℝ ∞ h w) (i : Fin 2) (v : Model 4) :
    fderiv ℝ (fun z => h z i) w v = fderiv ℝ h w v i := by
  have hd := (hh.differentiableAt (by simp)).hasFDerivAt
  have hc := (coord i).hasFDerivAt.comp w hd
  change fderiv ℝ (coord i ∘ h) w v = _
  rw [hc.fderiv]
  rfl

private theorem smoothPair {h : Model 4 → SU2Model} {w : Model 4}
    (h₀ : ContDiffAt ℝ ∞ (fun z => h z 0) w)
    (h₁ : ContDiffAt ℝ ∞ (fun z => h z 1) w) :
    ContDiffAt ℝ ∞ h w := by
  apply (contDiffAt_piLp 2).mpr
  intro i
  fin_cases i
  · exact h₀
  · exact h₁

/-- Read two opposite signs as a single subtraction of the generator. -/
private theorem combineForward (x y z : SU2Model) (t : ℝ)
    (h₀ : x 0 = y 0 - (t : ℂ) * (Complex.I * z 0))
    (h₁ : x 1 = y 1 + (t : ℂ) * (Complex.I * z 1)) :
    x = y - t • generator z := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change x 0 = y 0 - t • (generator z 0)
    rw [Complex.real_smul, (generatorEntries z).1]
    exact h₀
  · change x 1 = y 1 - t • (generator z 1)
    rw [Complex.real_smul, (generatorEntries z).2, h₁]
    ring

private theorem combineBackward (x y z : SU2Model) (t : ℝ)
    (h₀ : x 0 = y 0 + (t : ℂ) * (Complex.I * z 0))
    (h₁ : x 1 = y 1 - (t : ℂ) * (Complex.I * z 1)) :
    x = y + t • generator z := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change x 0 = y 0 + t • (generator z 0)
    rw [Complex.real_smul, (generatorEntries z).1]
    exact h₀
  · change x 1 = y 1 + t • (generator z 1)
    rw [Complex.real_smul, (generatorEntries z).2, h₁]
    ring

private def phase (z : Model 4) : Circle :=
  CompatibleCover.normalPhase (ASDGeometry.normalProjection z)

private def positive (ell : ℕ) (z : Model 4) : ℂ :=
  ((phase z ^ ell : Circle) : ℂ)

private def negative (ell : ℕ) (z : Model 4) : ℂ :=
  (((phase z ^ ell)⁻¹ : Circle) : ℂ)

/-- Simultaneous transport of a single coordinate.  This uses the
scalar product differential for each actual input coordinate. -/
private theorem transportCoordinate (ell : ℕ) {w : Model 4}
    (hw : ASDGeometry.normalProjection w ≠ 0)
    {h : Model 4 → SU2Model} (hh : ContDiffAt ℝ ∞ h w) (i : Fin 2) :
    ContDiffAt ℝ ∞ (fun z => positive ell z * h z i) w ∧
    ContDiffAt ℝ ∞ (fun z => negative ell z * h z i) w ∧
    ∀ v : Model 4,
      let t := (ell : ℝ) * ASDGeometry.angularCoefficient w v
      fderiv ℝ (fun z => positive ell z * h z i) w v =
        positive ell w * fderiv ℝ h w v i +
          (t : ℂ) * (Complex.I * (positive ell w * h w i)) ∧
      fderiv ℝ (fun z => negative ell z * h z i) w v =
        negative ell w * fderiv ℝ h w v i -
          (t : ℂ) * (Complex.I * (negative ell w * h w i)) := by
  have hi : ContDiffAt ℝ ∞ (fun z => h z i) w :=
    (coord i).contDiff.contDiffAt.comp w hh
  obtain ⟨_, _, _, _, _, _, _, _, hmul⟩ :=
    normalPhasePowersDifferentiateWithTheActualAngularCoefficient ell w hw
  obtain ⟨hp, hm, hd⟩ := hmul (fun z => h z i) hi
  refine ⟨hp, hm, ?_⟩
  intro v t
  have he := hd v
  rw [readDerivative hh i v] at he
  exact he

variable {ell : ℕ} {U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model}

/-- Differentiate the forward gauge on the original section, with
the inverse phase on the first line and the positive phase on the second. -/
private theorem forwardAt
    (hu : ∀ (c : Circle) (v : SU2Model),
      U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
      U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1)
    {w : Model 4} (hw : ASDGeometry.normalProjection w ≠ 0)
    {h : Model 4 → SU2Model} (hh : ContDiffAt ℝ ∞ h w) :
    let F := fun z => U (phase z) (h z)
    ContDiffAt ℝ ∞ F w ∧
    ∀ v : Model 4,
      fderiv ℝ F w v = U (phase w) (fderiv ℝ h w v) -
        ((ell : ℝ) * ASDGeometry.angularCoefficient w v) • generator (F w) := by
  intro F
  have e₀ : (fun z => F z 0) = fun z => negative ell z * h z 0 :=
    funext fun z => (hu (phase z) (h z)).1
  have e₁ : (fun z => F z 1) = fun z => positive ell z * h z 1 :=
    funext fun z => (hu (phase z) (h z)).2
  obtain ⟨_, h₀, d₀⟩ := transportCoordinate ell hw hh 0
  obtain ⟨h₁, _, d₁⟩ := transportCoordinate ell hw hh 1
  have hs : ContDiffAt ℝ ∞ F w := by
    apply smoothPair
    · rw [e₀]
      exact h₀
    · rw [e₁]
      exact h₁
  refine ⟨hs, ?_⟩
  intro v
  apply combineForward
  · rw [← readDerivative hs 0 v, e₀, (hu (phase w) (fderiv ℝ h w v)).1]
    have e : F w 0 = negative ell w * h w 0 := congrFun e₀ w
    rw [e]
    exact (d₀ v).2
  · rw [← readDerivative hs 1 v, e₁, (hu (phase w) (fderiv ℝ h w v)).2]
    have e : F w 1 = positive ell w * h w 1 := congrFun e₁ w
    rw [e]
    exact (d₁ v).1

/-- On the inverse gauge the two entries are interchanged. -/
private theorem backwardAt
    (hu : ∀ (c : Circle) (v : SU2Model),
      (U c).symm v 0 = ((c ^ ell : Circle) : ℂ) * v 0 ∧
      (U c).symm v 1 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 1)
    {w : Model 4} (hw : ASDGeometry.normalProjection w ≠ 0)
    {h : Model 4 → SU2Model} (hh : ContDiffAt ℝ ∞ h w) :
    let F := fun z => (U (phase z)).symm (h z)
    ContDiffAt ℝ ∞ F w ∧
    ∀ v : Model 4,
      fderiv ℝ F w v = (U (phase w)).symm (fderiv ℝ h w v) +
        ((ell : ℝ) * ASDGeometry.angularCoefficient w v) • generator (F w) := by
  intro F
  have e₀ : (fun z => F z 0) = fun z => positive ell z * h z 0 :=
    funext fun z => (hu (phase z) (h z)).1
  have e₁ : (fun z => F z 1) = fun z => negative ell z * h z 1 :=
    funext fun z => (hu (phase z) (h z)).2
  obtain ⟨h₀, _, d₀⟩ := transportCoordinate ell hw hh 0
  obtain ⟨_, h₁, d₁⟩ := transportCoordinate ell hw hh 1
  have hs : ContDiffAt ℝ ∞ F w := by
    apply smoothPair
    · rw [e₀]
      exact h₀
    · rw [e₁]
      exact h₁
  refine ⟨hs, ?_⟩
  intro v
  apply combineBackward
  · rw [← readDerivative hs 0 v, e₀, (hu (phase w) (fderiv ℝ h w v)).1]
    have e : F w 0 = positive ell w * h w 0 := congrFun e₀ w
    rw [e]
    exact (d₀ v).1
  · rw [← readDerivative hs 1 v, e₁, (hu (phase w) (fderiv ℝ h w v)).2]
    have e : F w 1 = negative ell w * h w 1 := congrFun e₁ w
    rw [e]
    exact (d₁ v).2

private theorem realAction (T : SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (a : ℝ) (x : SU2Model) : T (a • x) = a • T x := by
  have he := map_smul T (a : ℂ) x
  simpa only [Complex.coe_smul] using he

/-- Cancellation takes place on the transformed side.  The coefficient
a is free and can therefore depend on both the point and direction. -/
private theorem forwardCancellation (T : SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (x dx dy : SU2Model) (a t : ℝ)
    (hd : generator (T x) = T (generator x))
    (he : dy = T dx - t • generator (T x)) :
    dy + (a + t) • generator (T x) = T (dx + a • generator x) := by
  rw [he, map_add, realAction, ← hd, add_smul]
  abel

private theorem backwardCancellation (T : SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (x dx dy : SU2Model) (a t : ℝ)
    (hd : generator (T x) = T (generator x))
    (he : dy = T dx + t • generator (T x)) :
    dy + a • generator (T x) = T (dx + (a + t) • generator x) := by
  rw [he, map_add, realAction, ← hd, add_smul]
  abel

/-- Both line projections and both infinitesimal actions commute with
the same frames used for the differentiated sections. -/
private theorem frameIdentities
    (hu : ∀ (c : Circle) (v : SU2Model),
      U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
      U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1)
    (hi : ∀ (c : Circle) (v : SU2Model),
      (U c).symm v 0 = ((c ^ ell : Circle) : ℂ) * v 0 ∧
      (U c).symm v 1 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 1)
    (c : Circle) (v : SU2Model) :
    first (U c v) = U c (first v) ∧
    first ((U c).symm v) = (U c).symm (first v) ∧
    generator (U c v) = U c (generator v) ∧
    generator ((U c).symm v) = (U c).symm (generator v) := by
  have hf := diagonalProjection (U c) _ _ (hu c) v
  have hb := diagonalProjection (U c).symm _ _ (hi c) v
  exact ⟨hf, hb, generatorNaturality (U c) v hf,
    generatorNaturality (U c).symm v hb⟩

/-- Conjugacy of the two angular covariant derivatives on an open
off-axis chart, with no choice of an argument function. -/
theorem normalGaugeConjugatesBothActualAngularDerivatives :
∀ (ell : ℕ) (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model),
    (∀ (c : Circle) (v : SU2Model),
      U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
      U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1) →
    (∀ (c : Circle) (v : SU2Model),
      (U c).symm v 0 = ((c ^ ell : Circle) : ℂ) * v 0 ∧
      (U c).symm v 1 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 1) →
    let θ := fun z : Model 4 => CompatibleCover.normalPhase (ASDGeometry.normalProjection z)
    let P₀ := fun v : SU2Model => (WithLp.toLp 2 ![v 0, 0] : SU2Model)
    let D := fun v : SU2Model => Complex.I • ((2 : ℂ) • P₀ v - v)
    (∀ v : SU2Model, D v 0 = Complex.I * v 0 ∧ D v 1 = -Complex.I * v 1) ∧
    (∀ (c : Circle) (v : SU2Model),
      P₀ (U c v) = U c (P₀ v) ∧ P₀ ((U c).symm v) = (U c).symm (P₀ v) ∧
      D (U c v) = U c (D v) ∧ D ((U c).symm v) = (U c).symm (D v)) ∧
    ∀ (O : Set (Model 4)) (h : Model 4 → SU2Model),
      IsOpen O → (∀ w ∈ O, ASDGeometry.normalProjection w ≠ 0) →
      ContDiffOn ℝ ∞ h O →
      let F := fun z => U (θ z) (h z)
      let B := fun z => (U (θ z)).symm (h z)
      ContDiffOn ℝ ∞ F O ∧ ContDiffOn ℝ ∞ B O ∧
      ∀ w ∈ O, ∀ v : Model 4,
        let t := (ell : ℝ) * ASDGeometry.angularCoefficient w v
        fderiv ℝ F w v = U (θ w) (fderiv ℝ h w v) - t • D (F w) ∧
        fderiv ℝ B w v = (U (θ w)).symm (fderiv ℝ h w v) + t • D (B w) ∧
        ∀ a : ℝ,
          fderiv ℝ F w v + (a + t) • D (F w) =
            U (θ w) (fderiv ℝ h w v + a • D (h w)) ∧
          fderiv ℝ B w v + a • D (B w) =
            (U (θ w)).symm (fderiv ℝ h w v + (a + t) • D (h w)) := by
  intro ell U hu hi θ P₀ D
  refine ⟨generatorEntries, frameIdentities hu hi, ?_⟩
  intro O h ho hn hh F B
  have hs (w : Model 4) (hw : w ∈ O) : ContDiffAt ℝ ∞ h w :=
    hh.contDiffAt (ho.mem_nhds hw)
  have hf (w : Model 4) (hw : w ∈ O) := forwardAt hu (hn w hw) (hs w hw)
  have hb (w : Model 4) (hw : w ∈ O) := backwardAt hi (hn w hw) (hs w hw)
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    exact (hf w hw).1.contDiffWithinAt
  · intro w hw
    exact (hb w hw).1.contDiffWithinAt
  intro w hw v t
  have hF := (hf w hw).2 v
  have hB := (hb w hw).2 v
  refine ⟨hF, hB, ?_⟩
  intro a
  have hcomm := (frameIdentities hu hi (θ w) (h w)).2.2
  constructor
  · exact forwardCancellation (U (θ w)) (h w) (fderiv ℝ h w v)
      (fderiv ℝ F w v) a t hcomm.1 hF
  · exact backwardCancellation (U (θ w)).symm (h w) (fderiv ℝ h w v)
      (fderiv ℝ B w v) a t hcomm.2 hB

end KnotHolonomy.ProofExecution20261113.OriginalNormalGaugeConjugatesBothActualAngularDerivatives
