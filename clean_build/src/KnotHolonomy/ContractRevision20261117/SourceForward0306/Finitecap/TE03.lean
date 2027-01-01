import TE03OriginalCoefficients
import TE03OriginalSupport

/- C0306-316. The actual original-surface TE03 constructor.
The existing r660 AW/shuffle proofs and the exact C3 parent declarations are
immutable inputs. Every field below concerns the original Sigma, its literal
topological square, and the original unnormalized rational chains. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2500
set_option maxHeartbeats 1500000
open CategoryTheory
open scoped Simplicial TensorProduct BigOperators
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open TE03.PureAW TE03.OriginalSurface
universe u v w
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (D7 : GG07Data x d n S hn)
local notation "Σ₀" => SigmaTop x d n S

/-- Generic record shell for the full fixed TE03 output. Its predicate parameters
are instantiated below by the original surface formulas, not by caller assumptions. -/
structure TE03Core (Geometry : Sort v) (AWType ShuffleType : Type)
    (AW₀ : AWType) (shuffle₀ : ShuffleType) (RationalReadback CoefficientReadback : Prop)
    (PD02Witness : Sort w) (geometry₀ : Geometry)
    (aw_generator_law : AWType → Prop)
    (shuffle_generator_law : ShuffleType → Prop)
    (tensor_d_law : Prop)
    (aw_natural_into_law : AWType → Prop)
    (shuffle_natural_into_law : ShuffleType → Prop)
    (aw_natural_from_law : AWType → Prop)
    (shuffle_natural_from_law : ShuffleType → Prop)
    (aw_left_law : AWType → Prop)
    (aw_right_law : AWType → Prop)
    (shuffle_left_law : ShuffleType → Prop)
    (shuffle_right_law : ShuffleType → Prop)
    (aw_support_law : AWType → Prop)
    (shuffle_support_law : ShuffleType → Prop)
    extends ActualCore Geometry AWType ShuffleType AW₀ shuffle₀
      RationalReadback CoefficientReadback PD02Witness where
  geometry_eq : geometry = geometry₀
  aw_generator : aw_generator_law AW
  shuffle_generator : shuffle_generator_law shuffle
  tensor_d : tensor_d_law
  aw_natural_into : aw_natural_into_law AW
  shuffle_natural_into : shuffle_natural_into_law shuffle
  aw_natural_from : aw_natural_from_law AW
  shuffle_natural_from : shuffle_natural_from_law shuffle
  aw_left : aw_left_law AW
  aw_right : aw_right_law AW
  shuffle_left : shuffle_left_law shuffle
  shuffle_right : shuffle_right_law shuffle
  aw_support : aw_support_law AW
  shuffle_support : shuffle_support_law shuffle

/-- The exact original-surface TE03 contract. Every predicate of the record shell
is fixed here, including the literal maps, all generators, signs, and image sums. -/
abbrev TE03Data :=
  TE03Core (GP03Data x d n S hn D7)
    (SurfaceChains x d n S ⟶ SurfaceTensor x d n S)
    (SurfaceTensor x d n S ⟶ SurfaceChains x d n S)
    (TE03.OriginalSurface.actualAW x d n S) (TE03.OriginalSurface.actualShuffle x d n S)
    ((SC20.actual.carrier x d n hn).rational =
      KnotHolonomy.Topology.SingularLoopClass.chainComplexQ (SC20Actual.Filled x d n))
    (SC20Actual.rationalCoeff = ModuleCat.of ℚ (ULift.{0} ℚ))
    (PD02Data SC20.actual PD01Data.actual) (GP03.actual x d n S hn D7)
    (fun AW => ∀ (p q : ℕ) (s : originalSimplex (SurfaceProduct x d n S) (p+q)),
    awTotalComponent Σ₀ Σ₀ (p+q) ⟨(p,q),rfl⟩
      (AW.f (p+q) (originalUnit (SurfaceProduct x d n S) s)) =
    productFaceTensor Σ₀ Σ₀ s (TE03.PureAW.awFront p q) (TE03.PureAW.awBack p q))
    (fun shuffle => ∀ (p q : ℕ) (a : originalSimplex Σ₀ p) (b : originalSimplex Σ₀ q),
    shuffle.f (p+q)
      (awTotalInclusion Σ₀ Σ₀ (p+q) ⟨(p,q),rfl⟩
        (originalUnit Σ₀ a ⊗ₜ[ℚ] originalUnit Σ₀ b)) =
    ∑ w : ShuffleWord p q, ((-1 : ℤ)^shuffleInversions w) •
      originalUnit (SurfaceProduct x d n S) (shuffleSimplex Σ₀ Σ₀ a b w))
    (∀ (k : ℕ) (b : Bidegree k) (z : (SurfaceTensor x d n S).X (k+1)),
    awTotalComponent Σ₀ Σ₀ k b ((SurfaceTensor x d n S).d (k+1) k z) =
      (leftTensorBoundary Σ₀ Σ₀ b.1.1 b.1.2).hom
        (awTotalComponent Σ₀ Σ₀ (k+1) (leftSourceIndex b) z) +
      ((-1 : ℤ)^b.1.1) •
        (rightTensorBoundary Σ₀ Σ₀ b.1.1 b.1.2).hom
          (awTotalComponent Σ₀ Σ₀ (k+1) (rightSourceIndex b) z))
    (fun AW => ∀ (U V : TopCat.{0}) (f : U ⟶ Σ₀) (g : V ⟶ Σ₀) (k : ℕ),
    (originalChainPush (actualProductMap f g)).f k ≫ AW.f k =
      (actualAWChainMap U V).f k ≫ originalTotalTensorPush f g k)
    (fun shuffle => ∀ (U V : TopCat.{0}) (f : U ⟶ Σ₀) (g : V ⟶ Σ₀) (k : ℕ),
    (actualShuffleChainMap U V).f k ≫ (originalChainPush (actualProductMap f g)).f k =
      originalTotalTensorPush f g k ≫ shuffle.f k)
    (fun AW => ∀ (U V : TopCat.{0}) (f : Σ₀ ⟶ U) (g : Σ₀ ⟶ V) (k : ℕ),
    (originalChainPush (actualProductMap f g)).f k ≫ (actualAWChainMap U V).f k =
      AW.f k ≫ originalTotalTensorPush f g k)
    (fun shuffle => ∀ (U V : TopCat.{0}) (f : Σ₀ ⟶ U) (g : Σ₀ ⟶ V) (k : ℕ),
    shuffle.f k ≫ (originalChainPush (actualProductMap f g)).f k =
      originalTotalTensorPush f g k ≫ (actualShuffleChainMap U V).f k)
    (fun AW => ∀ (A : Set Σ₀) (k : ℕ) (z : (SurfaceChains x d n S).X k),
    z ∈ leftProductImage x d n S A k → AW.f k z ∈ leftTensorImage x d n S A k)
    (fun AW => ∀ (B : Set Σ₀) (k : ℕ) (z : (SurfaceChains x d n S).X k),
    z ∈ rightProductImage x d n S B k → AW.f k z ∈ rightTensorImage x d n S B k)
    (fun shuffle => ∀ (A : Set Σ₀) (k : ℕ) (z : (SurfaceTensor x d n S).X k),
    z ∈ leftTensorImage x d n S A k → shuffle.f k z ∈ leftProductImage x d n S A k)
    (fun shuffle => ∀ (B : Set Σ₀) (k : ℕ) (z : (SurfaceTensor x d n S).X k),
    z ∈ rightTensorImage x d n S B k → shuffle.f k z ∈ rightProductImage x d n S B k)
    (fun AW => ∀ (A B : Set Σ₀) (k : ℕ) (z : (SurfaceChains x d n S).X k),
    z ∈ productPieceSupport x d n S A B k → AW.f k z ∈ tensorPieceSupport x d n S A B k)
    (fun shuffle => ∀ (A B : Set Σ₀) (k : ℕ) (z : (SurfaceTensor x d n S).X k),
    z ∈ tensorPieceSupport x d n S A B k → shuffle.f k z ∈ productPieceSupport x d n S A B k)

namespace TE03

/-- The actual TE03 data. No replacement chain complex, AW/shuffle, support,
inverse, homotopy, or Kunneth assumption is supplied as an argument. -/
def actual : TE03Data x d n S hn D7 where
  toActualCore := OriginalSurface.actualData x d n S hn D7
  geometry_eq := rfl
  aw_generator := OriginalSurface.actualAW_generator x d n S
  shuffle_generator := OriginalSurface.actualShuffle_generator_signed x d n S
  tensor_d := OriginalSurface.actualTensor_d_component x d n S
  aw_natural_into := fun _ _ => OriginalSurface.actualAW_natural_into x d n S
  shuffle_natural_into := fun _ _ => OriginalSurface.actualShuffle_natural_into x d n S
  aw_natural_from := fun _ _ => OriginalSurface.actualAW_natural_from x d n S
  shuffle_natural_from := fun _ _ => OriginalSurface.actualShuffle_natural_from x d n S
  aw_left := OriginalSurface.actualAW_leftImage x d n S
  aw_right := OriginalSurface.actualAW_rightImage x d n S
  shuffle_left := OriginalSurface.actualShuffle_leftImage x d n S
  shuffle_right := OriginalSurface.actualShuffle_rightImage x d n S
  aw_support := OriginalSurface.actualAW_pieceSupport x d n S
  shuffle_support := OriginalSurface.actualShuffle_pieceSupport x d n S

theorem actual_AW : (actual x d n S hn D7).AW = actualAWChainMap Σ₀ Σ₀ := rfl

theorem actual_shuffle :
    (actual x d n S hn D7).shuffle = actualShuffleChainMap Σ₀ Σ₀ := rfl

theorem actual_geometry :
    (actual x d n S hn D7).geometry = GP03.actual x d n S hn D7 := rfl

theorem actual_PD02 : (actual x d n S hn D7).pd02 = PD02Data.actual := rfl

/-- Both bundled maps satisfy the original chain-map equations in all degrees. -/
theorem actual_chain_equations (k : ℕ) :
    ((actual x d n S hn D7).AW.f (k+1) ≫ (SurfaceTensor x d n S).d (k+1) k =
      (SurfaceChains x d n S).d (k+1) k ≫ (actual x d n S hn D7).AW.f k) ∧
    ((actual x d n S hn D7).shuffle.f (k+1) ≫ (SurfaceChains x d n S).d (k+1) k =
      (SurfaceTensor x d n S).d (k+1) k ≫ (actual x d n S hn D7).shuffle.f k) :=
  ⟨(actual x d n S hn D7).AW.comm (k+1) k,
    (actual x d n S hn D7).shuffle.comm (k+1) k⟩

end TE03
end KnotHolonomy.ContractRevision20261117.SourceForward0306
