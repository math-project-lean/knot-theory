import TwistedMatrix
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11900
open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff RealInnerProductSpace Matrix
namespace Knot036.Harmonic
open Knot036.Chart
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261029
open ActualCoulombCoefficientLocalization
open ActualVariableCoulombWeakGain
open ActualFrozenCoulombWeakGain
open KnotHolonomy.ContractRevision20261030
open ActualOrdinaryCoulombFiniteOrderGain
open ActualOffAxisCoulombLocalGain
open ActualCoulombCoordinateSymbol
open ActualLocalWeakPartialRegularity
open ActualOrdinaryCoulombWeakJetStep
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus
open ActualOrdinaryCoulombJetCommutation

abbrev Block := Fin 4 → Fin 4 → Fin 4 → Plane → ℝ
abbrev ScalarRows := Fin 4 → Plane → ℝ

def divergence (U : Set Plane) (a : Block) (f g : ScalarRows) : Prop :=
  ∀ (r : Fin 4) (test : Plane → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
    tsupport test ⊆ U →
    ∫ z, g r z * test z = -∑ p, ∫ z, actualCoulombLocalFlux a f r p z *
      (fderiv ℝ test z (actualCoulombFluxDirections p))

def partialOf (U : Set Plane) (i : Fin 4) (f df : Plane → ℝ) : Prop :=
  ∀ (test : Plane → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ U →
    ∫ z, df z * test z = -∫ z, f z * ordinaryCoordinatePartial i test z

def shifted (a : Block) (f : ScalarRows) (df : Fin 4 → ScalarRows) (i : Fin 4)
    (r : Fin 4) (z : Plane) : ℝ :=
  ∑ p : Fin 4 × Fin 4, (ordinaryCoordinatePartial i (a r p.1 p.2) z * df p.1 p.2 z +
    ordinaryCoordinatePartial p.2 (ordinaryCoordinatePartial i (a r p.1 p.2)) z * f p.1 z)

def ellipticAt (a : Block) (y : Plane) : Prop :=
  ∃ (L : Plane ≃L[ℝ] Plane) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
    ∀ r j d, a r j d y = actualCoulombCoordinateCoefficient L σ r j d

def coeffs (R : Plane → Frame4) (σ : ℝ) : Block :=
  fun r j d z => ∑ k, actualCoulombRealCoefficient σ r j k * R z (unit k) d

def blockRead (v : Fibre) (j : Fin 4) (c : Fin 3) : ℝ := readCol j v c
def vectorAt (r : Fin 4) (c : Fin 3) := injectCol r (EuclideanSpace.single c (1:ℝ))

def nul (U : Set Plane) (A : FirstMatrix) (B : ZeroMatrix) (v : LocalL2) : Prop :=
  ∀ (g : Plane → Fibre), TestIn U g → inner ℝ v (bin (operate A B g)) = 0

#print axioms Block
#print axioms ScalarRows
#print axioms divergence
#print axioms partialOf
#print axioms shifted
#print axioms ellipticAt
#print axioms coeffs
#print axioms blockRead
#print axioms vectorAt
#print axioms nul
end Knot036.Harmonic
end
