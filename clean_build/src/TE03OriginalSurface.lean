import TE03PureProductPiecePreservation
import SC20951AllFields
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD02
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
open CategoryTheory
open scoped Simplicial TensorProduct BigOperators
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.OriginalSurface
open PureAW
universe u v w
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)

/-- The original GP03 surface with its original quotient-subspace topology. -/
def SigmaTop : TopCat.{0} :=
  letI := GP031045V2.quotientTopology x d S.completion
  TopCat.of (GP031050.OriginalSigma x d S.completion)

/-- The literal topological product of the same original surface. -/
def SurfaceProduct : TopCat.{0} := actualProduct (SigmaTop x d n S) (SigmaTop x d n S)

/-- Original unnormalized rational singular chains on the literal product. -/
def SurfaceChains : ChainComplex (ModuleCat ℚ) ℕ :=
  @chainComplexQ (SurfaceProduct x d n S) (SurfaceProduct x d n S).str

/-- Same original factors, with the existing signed tensor total differential. -/
def SurfaceTensor : ChainComplex (ModuleCat ℚ) ℕ :=
  awTotalComplex (SigmaTop x d n S) (SigmaTop x d n S)

theorem sigmaTop_original :
    SigmaTop x d n S =
      (letI := GP031045V2.quotientTopology x d S.completion
       TopCat.of (GP031050.OriginalSigma x d S.completion)) := rfl

theorem surfaceProduct_original :
    SurfaceProduct x d n S = actualProduct (SigmaTop x d n S) (SigmaTop x d n S) := rfl

theorem surfaceProduct_carrier :
    ↥(SurfaceProduct x d n S) = (↥(SigmaTop x d n S) × ↥(SigmaTop x d n S)) := rfl

/-- The accepted original AW map, specialized without changing any chain object. -/
def actualAW : SurfaceChains x d n S ⟶ SurfaceTensor x d n S :=
  actualAWChainMap (SigmaTop x d n S) (SigmaTop x d n S)

/-- The accepted original signed shuffle in the opposite direction. -/
def actualShuffle : SurfaceTensor x d n S ⟶ SurfaceChains x d n S :=
  actualShuffleChainMap (SigmaTop x d n S) (SigmaTop x d n S)

theorem actualAW_original : actualAW x d n S =
    actualAWChainMap (SigmaTop x d n S) (SigmaTop x d n S) := rfl

theorem actualShuffle_original : actualShuffle x d n S =
    actualShuffleChainMap (SigmaTop x d n S) (SigmaTop x d n S) := rfl

theorem actualAW_f (k : ℕ) :
    (actualAW x d n S).f k = awTotalMap (SigmaTop x d n S) (SigmaTop x d n S) k := rfl

theorem actualShuffle_f (k : ℕ) :
    (actualShuffle x d n S).f k = shuffleTotalMap (SigmaTop x d n S) (SigmaTop x d n S) k := rfl

/-- SC20's canonical filled-space reading; this does not identify Filled with Sigma. -/
theorem sc20_original_rational (hn : 0 < n) :
    (SC20.actual.carrier x d n hn).rational = chainComplexQ (SC20Actual.Filled x d n) :=
  SC20951.original_rational SC20.actual x d n hn

theorem sc20_original_coefficient :
    SC20Actual.rationalCoeff = ModuleCat.of ℚ (ULift.{0} ℚ) :=
  SC20951.original_ULift

/-- The actual PD01/PD02 chain object on this Sigma is the same original chain functor. -/
theorem pd01_original_chains :
    DG01.RationalCap.awQChains (SigmaTop x d n S) =
      @chainComplexQ (SigmaTop x d n S) (SigmaTop x d n S).str := rfl

theorem pd01_original_coefficient : DG01.coeff = rationalCoefficient.{0} := rfl

theorem pd01_front_original (p q : ℕ) : DG01.awFront p q = PureAW.awFront p q := rfl

theorem pd01_back_original (p q : ℕ) : DG01.awBack p q = PureAW.awBack p q := rfl

theorem original_unit_coefficient {k : ℕ} (s : originalSimplex (SigmaTop x d n S) k) :
    originalUnit (SigmaTop x d n S) s =
      (TopCat.toSSet.obj (SigmaTop x d n S)).ιChainComplex
        (R := ModuleCat.of ℚ (ULift.{0} ℚ)) s (ULift.up (1 : ℚ)) := rfl

/-- Generic record shell keeps the large original geometric carrier opaque during
record generation. Every parameter is fixed to its actual original type below. -/
structure ActualCore (Geometry : Sort v) (AWType ShuffleType : Type)
    (AW₀ : AWType) (shuffle₀ : ShuffleType) (RationalReadback CoefficientReadback : Prop)
    (PD02Witness : Sort w) where
  geometry : Geometry
  AW : AWType
  shuffle : ShuffleType
  AW_eq : AW = AW₀
  shuffle_eq : shuffle = shuffle₀
  sc20_rational : RationalReadback
  coefficient : CoefficientReadback
  pd02 : PD02Witness

abbrev ActualData (hn : 0 < n) (D7 : GG07Data x d n S hn) :=
  ActualCore (GP03Data x d n S hn D7)
    (SurfaceChains x d n S ⟶ SurfaceTensor x d n S)
    (SurfaceTensor x d n S ⟶ SurfaceChains x d n S)
    (actualAW x d n S) (actualShuffle x d n S)
    ((SC20.actual.carrier x d n hn).rational = chainComplexQ (SC20Actual.Filled x d n))
    (SC20Actual.rationalCoeff = ModuleCat.of ℚ (ULift.{0} ℚ))
    (PD02Data SC20.actual PD01Data.actual)

/-- The actual packet is constructed from the jointly imported accepted parents. -/
def actualData (hn : 0 < n) (D7 : GG07Data x d n S hn) : ActualData x d n S hn D7 where
  geometry := GP03.actual x d n S hn D7
  AW := actualAW x d n S
  shuffle := actualShuffle x d n S
  AW_eq := rfl
  shuffle_eq := rfl
  sc20_rational := sc20_original_rational x d n hn
  coefficient := sc20_original_coefficient
  pd02 := PD02Data.actual

theorem actualData_geometry (hn : 0 < n) (D7 : GG07Data x d n S hn) :
    (actualData x d n S hn D7).geometry = GP03.actual x d n S hn D7 := rfl

theorem actualData_AW (hn : 0 < n) (D7 : GG07Data x d n S hn) :
    (actualData x d n S hn D7).AW = actualAW x d n S := rfl

theorem actualData_shuffle (hn : 0 < n) (D7 : GG07Data x d n S hn) :
    (actualData x d n S hn D7).shuffle = actualShuffle x d n S := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.OriginalSurface
