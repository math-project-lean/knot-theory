import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarAdditivePeriod
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarInnerDescent

/-! The actual relative collar primitive descends as a smooth real function
and full SU2 gauge. Its exact cover derivative leaves an unrestricted
longitudinal covector. The downstairs native form identity is a next bridge. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (B : complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K))

/-- Normalize on the fixed actual normal point corresponding to u=theta=0. -/
def actualCollarRelativePrimitive (q : ℝ) : CollarLogCoordinates → ℝ :=
  relativeNormalPrimitive (collarPulledCoefficient K B q) 0 (0, 0)

include b p in
theorem actualCollarRelativePrimitive_contDiff (q : ℝ) :
    ContDiff ℝ ∞ (actualCollarRelativePrimitive K B q) := by
  have he := relativeNormalPrimitive_contDiffOn (convex_univ : Convex ℝ (univ : Set ℝ))
    (convex_univ : Convex ℝ (univ : Set (ℝ × ℝ))) isOpen_univ isOpen_univ
    (collarPulledCoefficient K B q)
    (fun x _ => collarPulledCoefficient_symmetric K b p B q x)
    (mem_univ (0 : ℝ)) (mem_univ (0, 0)) (collarPulledCoefficient_contDiff K b p B q).contDiffOn
  simpa only [univ_prod_univ, contDiffOn_univ] using! he

include b p in
/-- Strict invariance follows from the proved additive residual period, while
longitude increments cancel without any longitudinal period restriction. -/
theorem actualCollarRelativePrimitive_deck (q : ℝ)
    (hperiod : collarCoverPrimitive K B q collarMeridianDeck = 0) :
    ∀ w : CollarLogCoordinates, ∀ n m : ℤ,
      actualCollarRelativePrimitive K B q
        (w.1 + n * (2 * Real.pi), (w.2.1, w.2.2 + m * (2 * Real.pi))) =
      actualCollarRelativePrimitive K B q w := by
  have hd := (collarPulledCoefficient_contDiff K b p B q).differentiable (by simp)
  have hl (r θ : ℝ) : Function.Periodic
      (fun s => actualCollarRelativePrimitive K B q (s, (r, θ))) (2 * Real.pi) := by
    intro s
    simpa [actualCollarRelativePrimitive] using relativeNormalPrimitive_base_translation
      (convex_univ : Convex ℝ (univ : Set ℝ)) (convex_univ : Convex ℝ (univ : Set (ℝ × ℝ)))
      isOpen_univ isOpen_univ _ hd.differentiableOn
      (fun x _ => collarPulledCoefficient_symmetric K b p B q x)
      (mem_univ (0 : ℝ)) (mem_univ (0, 0)) (2 * Real.pi)
      (fun _ _ => mem_univ _) (fun x _ => collarPulledCoefficient_longitude_period K b p B q x)
      (x := (s, (r, θ))) ⟨mem_univ _, mem_univ _⟩
  have hn (s r : ℝ) : Function.Periodic
      (fun θ => actualCollarRelativePrimitive K B q (s, (r, θ))) (2 * Real.pi) := by
    intro θ
    have hz : segmentPrimitive (collarPulledCoefficient K B q) (0, (0, 0))
        ((0, (0, 0)) + (0, (0, 2 * Real.pi))) = 0 := by
      simpa [collarCoverPrimitive, collarMeridianDeck] using! hperiod
    simpa [actualCollarRelativePrimitive] using relativeNormalPrimitive_normal_translation
      (convex_univ : Convex ℝ (univ : Set ℝ)) (convex_univ : Convex ℝ (univ : Set (ℝ × ℝ)))
      isOpen_univ isOpen_univ _ hd.differentiableOn
      (fun x _ => collarPulledCoefficient_symmetric K b p B q x)
      (mem_univ (0 : ℝ)) (mem_univ (0, 0)) (0, 2 * Real.pi)
      (fun _ _ => mem_univ _) (fun x _ => collarPulledCoefficient_meridian_period K b p B q x) hz
      (x := (s, (r, θ))) ⟨mem_univ _, mem_univ _⟩
  intro w n m
  exact ((hl w.2.1 (w.2.2 + m * (2 * Real.pi))).int_mul n w.1).trans
    ((hn w.1 w.2.1).int_mul m w.2.2)

/-- The actual real normalizing function on the existing source. -/
def collarNormalizingFunction (q : ℝ) : Source → ℝ :=
  collarInnerDescendedFunction (innerRadius K) (actualCollarRelativePrimitive K B q)

include b p in
theorem collarNormalizingFunction_contMDiffOn (q : ℝ)
    (hperiod : collarCoverPrimitive K B q collarMeridianDeck = 0) :
    ContMDiffOn sourceModel 𝓘(ℝ, ℝ) ∞ (collarNormalizingFunction K B q)
      (collarSourceDomain (innerRadius K)) :=
  collarInnerDescendedFunction_contMDiffOn _ _ (actualCollarRelativePrimitive_deck K b p B q hperiod)
    (actualCollarRelativePrimitive_contDiff K b p B q)

include b p in
theorem collarNormalizingFunction_lift (q : ℝ)
    (hperiod : collarCoverPrimitive K B q collarMeridianDeck = 0) (w : CollarLogCoordinates) :
    collarNormalizingFunction K B q (collarInnerPolar (innerRadius K) w) =
      actualCollarRelativePrimitive K B q w :=
  collarInnerDescendedFunction_lift _ _ (actualCollarRelativePrimitive_deck K b p B q hperiod) w

include b p in
/-- The exact remaining coefficient is -q dtheta plus the original actual
longitudinal covector at the fixed normal point, independent of normal position. -/
theorem actualCollarRelativePrimitive_original_remainder (q : ℝ)
    (w : CollarLogCoordinates) (u : ℝ) (v : ℝ × ℝ) :
    zeroClosedScalarPullback K B (collarComplementCover K) w (u, v) -
      fderiv ℝ (actualCollarRelativePrimitive K B q) w (u, v) =
        -q * v.2 + zeroClosedScalarPullback K B (collarComplementCover K) (w.1, (0, 0)) (u, 0) := by
  have hr := relativeNormalPrimitive_remainder
    (convex_univ : Convex ℝ (univ : Set ℝ)) (convex_univ : Convex ℝ (univ : Set (ℝ × ℝ)))
    isOpen_univ isOpen_univ (collarPulledCoefficient K B q)
    ((collarPulledCoefficient_contDiff K b p B q).differentiable (by simp)).differentiableOn
    (fun x _ => collarPulledCoefficient_symmetric K b p B q x)
    (mem_univ (0 : ℝ)) (mem_univ (0, 0)) (x := w) ⟨mem_univ _, mem_univ _⟩ u v
  change (zeroClosedScalarPullback K B (collarComplementCover K) w (u, v) + q * v.2) -
    fderiv ℝ (actualCollarRelativePrimitive K B q) w (u, v) =
      zeroClosedScalarPullback K B (collarComplementCover K) (w.1, (0, 0)) (u, 0) + q * 0 at hr
  linarith

/-- Full SU2 normalizing gauge, with the positive phase required by A^g=A-dQ H. -/
def collarNormalizingGauge (q : ℝ) (x : Source) : SU2 :=
  Family.SU2Characters.meridian (collarNormalizingFunction K B q x)

include b p in
theorem collarNormalizingGauge_contMDiffOn (q : ℝ)
    (hperiod : collarCoverPrimitive K B q collarMeridianDeck = 0) :
    ContMDiffOn sourceModel 𝓘(ℝ, Matrix2) ∞ (fun x => (collarNormalizingGauge K B q x : Matrix2))
      (collarSourceDomain (innerRadius K)) :=
  meridianMatrix_contDiff.contMDiff.comp_contMDiffOn (collarNormalizingFunction_contMDiffOn K b p B q hperiod)

end KnotHolonomy.Dots.Development.FlatCorrespondence
