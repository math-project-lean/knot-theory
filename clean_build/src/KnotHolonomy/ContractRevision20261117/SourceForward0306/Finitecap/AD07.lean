import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD07Relative
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD07UniversalSingular
import SC20951AllFields

/-!
# AD07: normalization of the unchanged original relative chains

The canonical output is a constructed natural family on the existing rational
chain functor.  Its singular specializations use exactly SC20's actual filled
carrier and the original relative cokernel.  The coefficient is `ULift ℚ`.
No contraction of the target space, normalization witness, or desired equation
is an input of `actual`.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
set_option maxHeartbeats 1800000

open CategoryTheory Limits DifferentialGeometry.Topology
open scoped Simplicial
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306

/-- The exact AD07 output on the original coefficient chain functor.  Fields
are proved by the constructor below, never assumed by an application. -/
structure AD07Data where
  p : ∀ X : SSet.{0}, X.chainComplex rationalCoefficient ⟶ X.chainComplex rationalCoefficient
  p_zero : ∀ X, (p X).f 0 = 𝟙 _
  p_product : ∀ X n, (p X).f (n + 1) =
    AD07.Normalization.partialProduct X n (n + 1) (le_refl _)
  p_idempotent : ∀ X, p X ≫ p X = p X
  p_normalized : ∀ X n (z : (X.chainComplex rationalCoefficient).X n),
    (p X).f n z ∈ AD07.Normalization.normalizedPart X n
  p_fixes_normalized : ∀ X n (z : (X.chainComplex rationalCoefficient).X n),
    z ∈ AD07.Normalization.normalizedPart X n → (p X).f n z = z
  p_kills_degenerate : ∀ X n (z : (X.chainComplex rationalCoefficient).X n),
    z ∈ AD07.Normalization.degeneratePart X n → (p X).f n z = 0
  homotopy : ∀ X, Homotopy (𝟙 (X.chainComplex rationalCoefficient)) (p X)
  p_natural : ∀ {X Y : SSet.{0}} (f : X ⟶ Y),
    SSet.chainComplexMap f rationalCoefficient ≫ p Y =
      p X ≫ SSet.chainComplexMap f rationalCoefficient
  H_natural : ∀ {X Y : SSet.{0}} (f : X ⟶ Y) i j,
    (SSet.chainComplexMap f rationalCoefficient).f i ≫ (homotopy Y).hom i j =
      (homotopy X).hom i j ≫ (SSet.chainComplexMap f rationalCoefficient).f j
  universal_H : ∀ (X : SSet.{0}) n (s : X _⦋n⦌),
    X.ιChainComplex s ≫ (homotopy X).hom n (n + 1) =
      AD07.Normalization.universalH n ≫
        (SSet.chainComplexMap (SSet.yonedaEquiv.symm s) rationalCoefficient).f (n + 1)
  p_image : ∀ {X Y : SSet.{0}} (f : X ⟶ Y) n
      (z : (Y.chainComplex rationalCoefficient).X n),
    z ∈ AD07.Relative.chainImage f n → (p Y).f n z ∈ AD07.Relative.chainImage f n
  H_image : ∀ {X Y : SSet.{0}} (f : X ⟶ Y) i j
      (z : (Y.chainComplex rationalCoefficient).X i),
    z ∈ AD07.Relative.chainImage f i →
      (homotopy Y).hom i j z ∈ AD07.Relative.chainImage f j
  p_finite_sum : ∀ {Y : SSet.{0}} (m : ℕ) (s : Finset (Fin m))
      (X : Fin m → SSet.{0}) (f : ∀ a, X a ⟶ Y) k
      (z : (Y.chainComplex rationalCoefficient).X k),
    z ∈ AD07.Relative.finiteImageSum s X f k →
      (p Y).f k z ∈ AD07.Relative.finiteImageSum s X f k
  H_finite_sum : ∀ {Y : SSet.{0}} (m : ℕ) (s : Finset (Fin m))
      (X : Fin m → SSet.{0}) (f : ∀ a, X a ⟶ Y) i j
      (z : (Y.chainComplex rationalCoefficient).X i),
    z ∈ AD07.Relative.finiteImageSum s X f i →
      (homotopy Y).hom i j z ∈ AD07.Relative.finiteImageSum s X f j
  relativeP : ∀ P : SSetPair.{0},
    P.chainComplex rationalCoefficient ⟶ P.chainComplex rationalCoefficient
  relativeHomotopy : ∀ P, Homotopy (𝟙 (P.chainComplex rationalCoefficient)) (relativeP P)
  π_p : ∀ P, P.chainComplexπ rationalCoefficient ≫ relativeP P =
    p P.right ≫ P.chainComplexπ rationalCoefficient
  π_H : ∀ P i j,
    (P.chainComplexπ rationalCoefficient).f i ≫ (relativeHomotopy P).hom i j =
      (homotopy P.right).hom i j ≫ (P.chainComplexπ rationalCoefficient).f j

namespace AD07

/-- The canonical full AD07 constructor.  Every datum is constructed from the
actual face/degeneracy maps and original quotient; there are no proof inputs. -/
def actual : AD07Data where
  p := Normalization.p
  p_zero := Normalization.p_zero
  p_product := Normalization.p_product_formula
  p_idempotent := Normalization.p_idempotent
  p_normalized := Normalization.p_mem_normalizedPart
  p_fixes_normalized := Normalization.p_fixes_normalizedPart
  p_kills_degenerate := Normalization.p_kills_degeneratePart
  homotopy := Normalization.homotopy
  p_natural := Normalization.p_naturality
  H_natural := Normalization.H_naturality
  universal_H := Normalization.H_on_simplex
  p_image := Relative.p_preserves_chainImage
  H_image := Relative.H_preserves_chainImage
  p_finite_sum := fun _ s X f k z hz => Relative.p_preserves_finiteImageSum s X f k z hz
  H_finite_sum := fun _ s X f i j z hz => Relative.H_preserves_finiteImageSum s X f i j z hz
  relativeP := Relative.relativeP
  relativeHomotopy := Relative.relativeHomotopy
  π_p := Relative.π_relativeP
  π_H := Relative.π_relativeH

/-- Exact singular specialization on every original topological space. -/
def actualOnSpace (X : TopCat.{0}) : chainComplexQ X ⟶ chainComplexQ X :=
  actual.p (TopCat.toSSet.obj X)

def actualHomotopyOnSpace (X : TopCat.{0}) :
    Homotopy (𝟙 (chainComplexQ X)) (actualOnSpace X) :=
  actual.homotopy (TopCat.toSSet.obj X)

theorem actualOnSpace_original (X : TopCat.{0}) :
    actualOnSpace X = Normalization.p (singularSet X) := rfl

/-- The canonical output has the requested actual topological universal
simplex construction, evaluated at the unchanged original unit coefficient. -/
theorem actualHomotopyOnSpace_universal (X : TopCat.{0}) (k : ℕ)
    (s : (TopCat.toSSet.obj X) _⦋k⦌) :
    (actualHomotopyOnSpace X).hom k (k + 1)
        ((TopCat.toSSet.obj X).ιChainComplex (R := rationalCoefficient) s (ULift.up (1 : ℚ))) =
      (SSet.chainComplexMap (TopCat.toSSet.map (UniversalSingular.realization X k s))
        rationalCoefficient).f (k + 1) (UniversalSingular.universalSingularH k) :=
  UniversalSingular.H_on_singularUnit X k s

/-- The same rational object held by the accepted `SC20.actual` packet. -/
def actualSC20P (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    (SC20.actual.carrier x d n hn).rational ⟶ (SC20.actual.carrier x d n hn).rational :=
  actualOnSpace (TopCat.of (SC20Actual.Filled x d n))

/-- Its homotopy is typed on the literal accepted SC20 object. -/
def actualSC20Homotopy (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (hn : 0 < n) :
    Homotopy (𝟙 (SC20.actual.carrier x d n hn).rational) (actualSC20P x d n hn) :=
  actualHomotopyOnSpace (TopCat.of (SC20Actual.Filled x d n))

theorem actualSC20_original_chain (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) :
    (SC20.actual.carrier x d n hn).rational = chainComplexQ (SC20Actual.Filled x d n) :=
  SC20951.original_rational SC20.actual x d n hn

theorem actualSC20_original_coefficient :
    SC20Actual.rationalCoeff = ModuleCat.of ℚ (ULift.{0} ℚ) :=
  SC20951.original_ULift

/-- The old actual boundary pair and its old quotient are used unchanged. -/
def actualSC20RelativeP (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) :
    SC20Actual.filledRelativeQChains x d n hn ⟶ SC20Actual.filledRelativeQChains x d n hn :=
  actual.relativeP (TopPair.toSSetPair.obj (SC20Actual.filledBoundaryPair x d n hn))

def actualSC20RelativeHomotopy (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) :
    Homotopy (𝟙 (SC20Actual.filledRelativeQChains x d n hn)) (actualSC20RelativeP x d n hn) :=
  actual.relativeHomotopy (TopPair.toSSetPair.obj (SC20Actual.filledBoundaryPair x d n hn))

theorem actualSC20_quotient_p (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) :
    (TopPair.toSSetPair.obj (SC20Actual.filledBoundaryPair x d n hn)).chainComplexπ
      rationalCoefficient ≫ actualSC20RelativeP x d n hn =
    actualSC20P x d n hn ≫
      (TopPair.toSSetPair.obj (SC20Actual.filledBoundaryPair x d n hn)).chainComplexπ
        rationalCoefficient :=
  actual.π_p (TopPair.toSSetPair.obj (SC20Actual.filledBoundaryPair x d n hn))

theorem actualSC20_quotient_H (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) (i j : ℕ) :
    ((TopPair.toSSetPair.obj (SC20Actual.filledBoundaryPair x d n hn)).chainComplexπ
      rationalCoefficient).f i ≫ (actualSC20RelativeHomotopy x d n hn).hom i j =
    (actualSC20Homotopy x d n hn).hom i j ≫
      ((TopPair.toSSetPair.obj (SC20Actual.filledBoundaryPair x d n hn)).chainComplexπ
        rationalCoefficient).f j :=
  actual.π_H (TopPair.toSSetPair.obj (SC20Actual.filledBoundaryPair x d n hn)) i j

/-- The full identity-minus-projection equation on the accepted original
SC20 chain object, without a new premise. -/
theorem actualSC20_equation (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) :
    𝟙 (SC20.actual.carrier x d n hn).rational - actualSC20P x d n hn =
      Homotopy.nullHomotopicMap (actualSC20Homotopy x d n hn).hom :=
  (actualSC20Homotopy x d n hn).sub_eq_nullHomotopicMap

/-- The same equation after descent to SC20's pre-existing relative cokernel. -/
theorem actualSC20_relative_equation (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) :
    𝟙 (SC20Actual.filledRelativeQChains x d n hn) - actualSC20RelativeP x d n hn =
      Homotopy.nullHomotopicMap (actualSC20RelativeHomotopy x d n hn).hom :=
  (actualSC20RelativeHomotopy x d n hn).sub_eq_nullHomotopicMap

theorem actualSC20_p_idempotent (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) :
    actualSC20P x d n hn ≫ actualSC20P x d n hn = actualSC20P x d n hn :=
  actual.p_idempotent (SC20Actual.filledSingular x d n)

theorem actualSC20_relative_p_idempotent (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) :
    actualSC20RelativeP x d n hn ≫ actualSC20RelativeP x d n hn = actualSC20RelativeP x d n hn :=
  Relative.relativeP_idempotent
    (TopPair.toSSetPair.obj (SC20Actual.filledBoundaryPair x d n hn))

end AD07
end KnotHolonomy.ContractRevision20261117.SourceForward0306
