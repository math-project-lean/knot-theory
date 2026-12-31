import KnotHolonomy.Dots.Development.FlatCorrespondence.ZeroComplementConnection
import KnotHolonomy.Dots.Development.FlatCorrespondence.IntegerPeriodCocycle
import KnotHolonomy.Dots.Development.FlatCorrespondence.OriginalDeRhamEquivalence

/-! Actual smooth closed forms with prescribed native period cocycles at the
genuine zero connection. The accepted de Rham realization and reconstruction
supply an original smooth form. Trivial-action coboundaries vanish, so its
actual cocycle equals the prescribed one. H-valued coefficients and exponential
holonomy still require the subsequent projection and transport arguments. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)

local instance zeroPeriodComplement_locallyPathConnected : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K

/-- The genuine existing primitive-obstruction cocycle of an original closed
zero-connection form, with the proved trivial holonomy action. -/
def zeroOriginalClosedFormCocycle
    (B : complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K)) :
    groupCohomology.cocycles₁ (adjointRep (1 : FundamentalGroup (Complement K) b →* SU2)) := by
  let τ := complementClosedFormCocycle K b p
    (complementFlatHolonomy K (zeroComplementForm K) (zeroComplementForm_su2 K)
      (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K) b)
    ((complementClosedReconstruction K (zeroComplementForm K) (zeroComplementForm_su2 K)
      (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K) b p).symm B)
  exact cocyclesOfTrivialRepresentation _ (complementFlatHolonomy_zero K b) τ

@[simp] theorem zeroOriginalClosedFormCocycle_apply
    (B : complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K))
    (g : FundamentalGroup (Complement K) b) :
    zeroOriginalClosedFormCocycle K b p B g =
      complementClosedFormCocycle K b p
        (complementFlatHolonomy K (zeroComplementForm K) (zeroComplementForm_su2 K)
          (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K) b)
        ((complementClosedReconstruction K (zeroComplementForm K) (zeroComplementForm_su2 K)
          (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K) b p).symm B) g := by
  exact cocyclesOfTrivialRepresentation_apply _ _ _ _

/-- The native de Rham construction realizes the actual cocycle, not just its
cohomology class, because every trivial-action coboundary is zero. -/
theorem exists_zeroOriginalClosedFormCocycle_eq
    (c : groupCohomology.cocycles₁ (adjointRep (1 : FundamentalGroup (Complement K) b →* SU2))) :
    ∃ B : complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K),
      zeroOriginalClosedFormCocycle K b p B = c := by
  let R := complementFlatHolonomy K (zeroComplementForm K) (zeroComplementForm_su2 K)
    (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K) b
  have hR : R = 1 := complementFlatHolonomy_zero K b
  let eR := cocyclesOfTrivialRepresentation R hR
  let cR : groupCohomology.cocycles₁ (adjointRep R) := eR.symm c
  obtain ⟨B, hB⟩ := complementClosedFormH1_surjective K b p R
    (groupCohomology.H1π (adjointRep R) cR)
  have hi : Function.Injective (groupCohomology.H1π (adjointRep R)) :=
    H1Projection_injective_of_rep_eq_one R hR
  have he : complementClosedFormCocycle K b p R B = cR := hi hB
  let E := complementClosedReconstruction K (zeroComplementForm K) (zeroComplementForm_su2 K)
    (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K) b p
  refine ⟨E B, ?_⟩
  change eR (complementClosedFormCocycle K b p R (E.symm (E B))) = c
  rw [E.symm_apply_apply, he]
  exact eR.apply_symm_apply c

/-- An actual integer character prescribes exact H-valued period cocycle data
for a genuine original smooth closed form. This does not yet assert its pointwise
coefficient range is H or identify any exponential holonomy. -/
theorem exists_closed_zeroForm_with_integer_periods
    (φ : FundamentalGroup (Complement K) b →* Multiplicative ℤ) (scale : ℝ) :
    ∃ B : complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K),
      zeroOriginalClosedFormCocycle K b p B = integerDiagonalPeriodCocycle φ scale :=
  exists_zeroOriginalClosedFormCocycle_eq K b p (integerDiagonalPeriodCocycle φ scale)

end KnotHolonomy.Dots.Development.FlatCorrespondence
