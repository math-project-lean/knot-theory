import KnotHolonomy.FullContracts20261013.ASDGeometry
import KnotHolonomy.FullContracts20261013.FloerPerturbations
import KnotHolonomy.FullContracts20261013.FloerCriticalContracts

/-!
Concrete fixed-end cobordism perturbations on the ORIGINAL completed pair.
The perturbing vector is specified by the derivative of the literal geometric
holonomy series in the physical -1/2 Tr L2 pairing. It is not a free vector
field. Its native end lift is fixed in the actual bundle frames, with signed
time dt, and the ordinary self-dual projection supplies the factor 1/2.
Only F+ plus the lifted perturbation is admitted to the global equation space.
Separate global L2 admission of raw F or of the perturbation is NOT required.

All existence, smooth extension, gauge invariance, regularity, index comparison
and compactification assertions below are explicit outputs. Definitions alone
do not prove a perturbed cobordism map theorem.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open FloerPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
universe u

/-- The already fixed positive orthonormal cone frame and original trace inner
product; the coefficient is exactly -1/2, before the 2*pi^2 normalization. -/
def tracePairingDensity {K : Representative} (nu : ℕ)
    (V B : SmoothConnection K) (p : KnotHolonomy.Family.KnotComplement.Complement K) : ℝ :=
  -(1 / 2 : ℝ) * ∑ i : Fin 3,
    (Matrix.trace (V.val p (patchedConeFrame K (nu : ℝ) 1 p i) *
      B.val p (patchedConeFrame K (nu : ℝ) 1 p i))).re

def testNormSquare {K : Representative} (nu : ℕ) (B : SmoothConnection K)
    (p : KnotHolonomy.Family.KnotComplement.Complement K) : ℝ :=
  ∑ i : Fin 3, ‖B.val p (patchedConeFrame K (nu : ℝ) 1 p i)‖ ^ 2

/-- Native smooth realization of the actual holonomy gradient. Testing every
compactly supported smooth tangent form pins the entire distribution, rather
than choosing an unrelated function with an 'energy' or 'gradient' label.
Its comparison with BoundaryGradientOutput's H equivalence class is mandatory
for consumption by the target Floer system and remains a separate output. -/
structure SmoothGradientOutput {K : Representative} (nu : ℕ) (P : WeightedFamily K) where
  gradient : Perturbation → SmoothConnection K → SmoothConnection K
  integrable : ∀ pi A B, HasCompactSupport (testNormSquare nu B) →
    Integrable (tracePairingDensity nu (gradient pi A) B) (patchedConeMeasure K (nu : ℝ))
  derivative : ∀ pi A B, HasCompactSupport (testNormSquare nu B) →
    HasDerivAt (fun t : ℝ => seriesValue P pi (affineLine A B t))
      (∫ p, tracePairingDensity nu (gradient pi A) B p ∂patchedConeMeasure K (nu : ℝ)) 0

/-- Native-gradient existence for the very family chosen jointly by the boundary
supplier. Finite-affine scalar smoothness alone is not asserted to imply a
smooth spatial L2 gradient for every possible WeightedFamily. -/
def SmoothGradientConstructionGoal {K : Representative} (nu : ℕ)
    (P : WeightedFamily K) : Prop := Nonempty (SmoothGradientOutput nu P)

/-- End perturbations are fixed first. The independently chosen transition
coefficients are the only additional perturbation choices at this stage. -/
structure Data (K : Representative) where
  family : ∀ side : Bool, WeightedFamily (ASDGeometry.endKnot (K := K) side)
  fixed : Bool → Perturbation
  transition : Bool → Perturbation
  cutoff : Bool → ℝ → ℝ
  bump : Bool → ℝ → ℝ

namespace Data
variable {K : Representative} (P : Data K)

/-- Concrete support convention in outward distance: fixed ends begin at r=3,
transition perturbations have compact time support in 1<r<3. Rescaling these
fixed slabs to Imori's [-1,0] slab is a geometric coordinate comparison, not a
change to the endpoint perturbations. -/
structure CutoffConditions : Prop where
  cutoff_smooth : ∀ side, ContDiff ℝ ∞ (P.cutoff side)
  bump_smooth : ∀ side, ContDiff ℝ ∞ (P.bump side)
  cutoff_zero : ∀ side r, r ≤ 1 → P.cutoff side r = 0
  cutoff_one : ∀ side r, 3 ≤ r → P.cutoff side r = 1
  cutoff_bounds : ∀ side r, 0 ≤ P.cutoff side r ∧ P.cutoff side r ≤ 1
  bump_support : ∀ side, tsupport (P.bump side) ⊆ Set.Ioo (1 : ℝ) 3
  bump_nonzero : ∀ side, ∃ r, P.bump side r ≠ 0

/-- Literal cylinder functional of the fixed and transition holonomy series. -/
def sliceFunctional (side : Bool) (r : ℝ)
    (A : SmoothConnection (ASDGeometry.endKnot (K := K) side)) : ℝ :=
  P.cutoff side r * seriesValue (P.family side) (P.fixed side) A +
    P.bump side r * seriesValue (P.family side) (P.transition side) A

/-- Only the holonomy part is lifted. Including the total CS+f gradient here
would incorrectly count curvature twice in F+ plus Vhat. -/
def normalizedGradient (nu : ℕ)
    (V : ∀ side, SmoothGradientOutput nu (P.family side))
    (side : Bool) (r : ℝ)
    (A : SmoothConnection (ASDGeometry.endKnot (K := K) side))
    (p : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (v : TangentSpace (𝓡 3) p) : Matrix2 :=
  (2 * Real.pi ^ 2) •
    (P.cutoff side r • ((V side).gradient (P.fixed side) A).val p v) +
  (2 * Real.pi ^ 2) •
    (P.bump side r • ((V side).gradient (P.transition side) A).val p v)

/-- The displayed slice functional has precisely the derivative used by the
lift; this small algebraic theorem adds no regularity or moduli claim. -/
theorem sliceFunctional_hasDerivAt (nu : ℕ)
    (V : ∀ side, SmoothGradientOutput nu (P.family side))
    (side : Bool) (r : ℝ)
    (A B : SmoothConnection (ASDGeometry.endKnot (K := K) side))
    (hB : HasCompactSupport (testNormSquare nu B)) :
    HasDerivAt (fun t : ℝ => P.sliceFunctional side r (affineLine A B t))
      (P.cutoff side r * (∫ p,
        tracePairingDensity nu ((V side).gradient (P.fixed side) A) B p
          ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) +
       P.bump side r * (∫ p,
        tracePairingDensity nu ((V side).gradient (P.transition side) A) B p
          ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))) 0 :=
  (((V side).derivative (P.fixed side) A B hB).const_mul (P.cutoff side r)).add
    (((V side).derivative (P.transition side) A B hB).const_mul (P.bump side r))
end Data

/-- One construction chooses only transition coefficients and fixed cutoffs;
its input end families and stage perturbations are preserved definitionally. -/
structure FixedEndSequenceData (K : Representative) where
  transition : ℕ → Bool → Perturbation
  cutoff : Bool → ℝ → ℝ
  bump : Bool → ℝ → ℝ

namespace FixedEndSequenceData
variable {K : Representative} (Q : FixedEndSequenceData K)
  (family : ∀ side : Bool, WeightedFamily (ASDGeometry.endKnot (K := K) side))
  (fixed : ℕ → Bool → Perturbation)

def stage (n : ℕ) : Data K where
  family := family
  fixed := fixed n
  transition := Q.transition n
  cutoff := Q.cutoff
  bump := Q.bump

@[simp] theorem stage_fixed (n : ℕ) (side : Bool) :
    (Q.stage family fixed n).fixed side = fixed n side := rfl

/-- The error budget is computed from actual Banach perturbation norms, not
from an arbitrarily assigned energy label. Analytic estimates must supply the
single nonnegative constant C that bounds the physical energy error by it. -/
def size (n : ℕ) : ℝ :=
  ‖fixed n false‖ + ‖fixed n true‖ + ‖Q.transition n false‖ + ‖Q.transition n true‖

def error (C : ℝ) (n : ℕ) : ℝ := C * Q.size fixed n

def SmallOutput : Prop :=
  (∀ side, Filter.Tendsto (fun n => ‖fixed n side‖) Filter.atTop (nhds 0)) ∧
  (∀ side, Filter.Tendsto (fun n => ‖Q.transition n side‖) Filter.atTop (nhds 0))

theorem error_nonneg (C : ℝ) (hC : 0 ≤ C) (n : ℕ) : 0 ≤ Q.error fixed C n := by
  unfold error size
  positivity

theorem error_tendsto (C : ℝ) (h : Q.SmallOutput fixed) :
    Filter.Tendsto (Q.error fixed C) Filter.atTop (nhds 0) := by
  have hs := (((h.1 false).add (h.1 true)).add (h.2 false)).add (h.2 true)
  unfold error size
  simpa only [zero_add, mul_zero] using Filter.Tendsto.const_mul C hs

end FixedEndSequenceData
/-- Exact bridge to the native boundary supplier on its original smooth core.
The family is definitionally B.family, and the right-hand side is already
bound by N.agreement to the actual normalized physical-L2 gradient. This is a
comparison OUTPUT, not an equality postulated when either gradient is defined. -/
def SmoothGradientBoundaryAgreement
    (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
    (A : SmoothConnection K) (k : ℕ)
    (B : FloerGeometricContracts.BoundaryRealizationData K n ell hn A k)
    (P : FloerCriticalContracts.BoundaryGradientOutput K n ell hn A k B)
    (N : FloerCriticalContracts.NativePerturbationRealizationOutput K n ell hn A k B P)
    (V : SmoothGradientOutput n B.family) : Prop :=
  ∀ (pi : Perturbation) (c : FloerGeometricContracts.Core K n ell hn A k)
    (p : KnotHolonomy.Family.KnotComplement.Complement K) (v : TangentSpace (𝓡 3) p),
    (2 * Real.pi ^ 2) • (V.gradient pi (FloerGeometricContracts.coreConnection A c.val)).val p v =
      FloerGeometricContracts.matrixOneForm (N.value pi c) p v
end KnotHolonomy.FullContracts20261013.CobordismPerturbations





