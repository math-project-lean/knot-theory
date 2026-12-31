import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.SpatialSmallPrincipalRegularity

/-!
AN_12_H2_BOOTSTRAP: source-derived target contract only.
This file defines a proposition. It does not prove or assume that proposition.
Validation status is recorded separately; this declaration is not its proof.
Use the pinned original carriers and operators; do not replace their definitions.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory TemperedDistribution
open scoped SchwartzMap

namespace KnotHolonomy.FrozenTasks20261013.Analytic

open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm
open KnotHolonomy.Dots.Development.SingularAnalysis.SpatialHessian
open KnotHolonomy.Dots.Development.EuclideanDirac

/--
Every directional weak derivative of the same H1 value has an H1 representative
when its actual variable first-order equation has an H1 right-hand side.

The differentiated equation is a proof obligation, not an input hypothesis.
The witness equality is in the original SpatialL2 quotient, not an approximation.
-/
def H2DerivativeBootstrap : Prop :=
  ∀ (a : Fin 3 → 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
    (b : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
    (_ha : principalSize (fun j => (a j).toBoundedContinuousFunction) < 1)
    (u g : SpatialH1)
    (_hg : variableDistributionOperator a b
        ((EuclideanDerivatives.value u : SpatialL2) : 𝓢'(Spatial, ComplexForm)) =
      ((EuclideanDerivatives.value g : SpatialL2) : 𝓢'(Spatial, ComplexForm)))
    (v : Spatial),
    ∃ w : SpatialH1,
      EuclideanDerivatives.value w = EuclideanDerivatives.derivative v u

end KnotHolonomy.FrozenTasks20261013.Analytic
