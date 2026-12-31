import KnotHolonomy.Dots.Development.FlatCorrespondence.DiagonalCocycleSection
import KnotHolonomy.Dots.Development.FlatCorrespondence.ZeroConnectionReconstruction

/-! A genuine original smooth closed one-form with both diagonal pointwise range
and exactly prescribed diagonal native period cocycle. The section is newly
constructed in the constrained affine slice before applying the accepted actual
realization theorem. Exponential holonomy is a separate next statement. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
local instance diagonalRealizationComplement_locallyPathConnected : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K

/-- The genuine native closed-form construction has diagonal range when its
actual extension section was constructed in the diagonal affine slice. -/
theorem complementCocycleClosedForm_root
    (ρ : FundamentalGroup (Complement K) b →* SU2)
    (c : groupCohomology.cocycles₁ (adjointRep ρ))
    (hρ : ρ = 1) (hc : ∀ g, SU2Coordinates.rootProjection (c g) = 0)
    (σ : ContMDiffSection (𝓡 3) (su2 × ℝ) ∞
      (cocycleExtensionBundleCore (complementSimplyConnectedOpenCover K) p ρ c).Fiber)
    (hσ : ∀ x, (σ x).2 = 1) (hσroot : ∀ x, SU2Coordinates.rootProjection (σ x).1 = 0)
    (x : Complement K) (v : TangentSpace (𝓡 3) x) :
    SU2Coordinates.rootProjection ((complementCocycleClosedForm K b p ρ c σ hσ).val x v) = 0 := by
  let : SigmaCompactSpace (Complement K) := complement_sigmaCompact K
  let C := complementSimplyConnectedOpenCover K
  change SU2Coordinates.rootProjection
    (mvfderiv (𝓡 3) (cocycleLocalPrimitive C p ρ c (𝓡 3) σ (C.indexAt x)) x v) = 0
  exact DFunLike.congr_fun (diagonalCocycleLocalPrimitive_derivative C p ρ c hρ hc
    (𝓡 3) σ hσroot (C.indexAt x) (C.mem_baseSet_at x)) v

/-- A supplied genuine diagonal period cocycle is realized exactly by an actual
original smooth closed one-form with pointwise diagonal coefficients. -/
theorem exists_diagonal_zeroForm_with_cocycle
    (c : groupCohomology.cocycles₁ (adjointRep (1 : FundamentalGroup (Complement K) b →* SU2)))
    (hc : ∀ g, SU2Coordinates.rootProjection (c g) = 0) :
    ∃ B : complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K),
      zeroOriginalClosedFormCocycle K b p B = c ∧
      ∀ x v, SU2Coordinates.rootProjection (B.val x v) = 0 := by
  let R := complementFlatHolonomy K (zeroComplementForm K) (zeroComplementForm_su2 K)
    (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K) b
  have hR : R = 1 := complementFlatHolonomy_zero K b
  let eR := cocyclesOfTrivialRepresentation R hR
  let cR : groupCohomology.cocycles₁ (adjointRep R) := eR.symm c
  have hv (g : FundamentalGroup (Complement K) b) : cR g = c g := by
    calc
      cR g = (eR cR) g := (cocyclesOfTrivialRepresentation_apply R hR cR g).symm
      _ = c g := congrArg (fun τ : groupCohomology.cocycles₁ (adjointRep (1 : FundamentalGroup (Complement K) b →* SU2)) => τ g) (eR.apply_symm_apply c)
  have hroot : ∀ g, SU2Coordinates.rootProjection (cR g) = 0 := fun g => by rw [hv, hc]
  let : SigmaCompactSpace (Complement K) := complement_sigmaCompact K
  obtain ⟨σ, hσ, hσroot⟩ := exists_diagonalCocycleSmoothSection
    (complementSimplyConnectedOpenCover K) p R cR hR hroot (𝓡 3)
  let B := complementCocycleClosedForm K b p R cR σ hσ
  have he : complementClosedFormCocycle K b p R B = cR :=
    H1Projection_injective_of_rep_eq_one R hR
      (complementCocycleClosedForm_H1 K b p R cR σ hσ)
  let E := complementClosedReconstruction K (zeroComplementForm K) (zeroComplementForm_su2 K)
    (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K) b p
  refine ⟨E B, ?_, ?_⟩
  · change eR (complementClosedFormCocycle K b p R (E.symm (E B))) = c
    rw [E.symm_apply_apply, he]
    exact eR.apply_symm_apply c
  · intro x v
    rw [complementClosedReconstruction_zero_apply]
    exact complementCocycleClosedForm_root K b p R cR hR hroot σ hσ hσroot x v

/-- The prescribed integer cocycle has literal zero root component. -/
theorem integerDiagonalPeriodCocycle_root {G : Type} [Group G]
    (φ : G →* Multiplicative ℤ) (scale : ℝ) (g : G) :
    SU2Coordinates.rootProjection (integerDiagonalPeriodCocycle φ scale g) = 0 := by
  rw [integerDiagonalPeriodCocycle_apply, map_smul]
  have hH : SU2Coordinates.rootProjection diagonalLie = 0 := by
    change H 0 1 = 0
    rfl
  rw [hH, smul_zero]

/-- Exact integer period data and genuine pointwise diagonal range hold together
on the actual original smooth native closed-form carrier. -/
theorem exists_diagonal_zeroForm_with_integer_periods
    (φ : FundamentalGroup (Complement K) b →* Multiplicative ℤ) (scale : ℝ) :
    ∃ B : complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K),
      zeroOriginalClosedFormCocycle K b p B = integerDiagonalPeriodCocycle φ scale ∧
      ∀ x v, SU2Coordinates.rootProjection (B.val x v) = 0 :=
  exists_diagonal_zeroForm_with_cocycle K b p (integerDiagonalPeriodCocycle φ scale)
    (integerDiagonalPeriodCocycle_root φ scale)

end KnotHolonomy.Dots.Development.FlatCorrespondence
