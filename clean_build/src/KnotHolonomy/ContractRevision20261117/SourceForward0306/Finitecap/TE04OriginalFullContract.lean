import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04OriginalEquivalenceAssembly
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04OriginalCohomologyReceiver

/-! Source-only CP026 canonical TE04 original contract and actual thin TE05
degree-two cohomology invocation. Older Finitecap/TE04 remains unchanged. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
open CategoryTheory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open TE03.PureAW TE03.OriginalSurface
open TE04.UniversalProduct TE04.NormalizedProduct
open TE04.CohomologyReceiver

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (D7 : GG07Data x d n S hn)
local notation "Σ₀" => SigmaTop x d n S
local notation "C₀" => SurfaceChains x d n S
local notation "T₀" => SurfaceTensor x d n S

/-- Exact same chain data abstracted over the original surface object first.
The separation prevents structural elaboration from unfolding the large
geometric model once for each field. -/
structure TE04SurfaceChainCore (Z : TopCat.{0}) where
  AW : chainComplexQ (actualProduct Z Z) ⟶ awTotalComplex Z Z
  shuffle : awTotalComplex Z Z ⟶ chainComplexQ (actualProduct Z Z)
  productHomotopy : Homotopy (𝟙 (chainComplexQ (actualProduct Z Z))) (AW ≫ shuffle)
  tensorHomotopy : Homotopy (𝟙 (awTotalComplex Z Z)) (shuffle ≫ AW)
  productHomotopy_left :
    ∀ (A : Set Z) (i j : ℕ) (z : (chainComplexQ (actualProduct Z Z)).X i),
      z ∈ originalProductChainImage (originalSubspaceInclusion Z A) (𝟙 Z) i →
      productHomotopy.hom i j z ∈ originalProductChainImage (originalSubspaceInclusion Z A) (𝟙 Z) j
  productHomotopy_right :
    ∀ (B : Set Z) (i j : ℕ) (z : (chainComplexQ (actualProduct Z Z)).X i),
      z ∈ originalProductChainImage (𝟙 Z) (originalSubspaceInclusion Z B) i →
      productHomotopy.hom i j z ∈ originalProductChainImage (𝟙 Z) (originalSubspaceInclusion Z B) j
  productHomotopy_sum :
    ∀ (A B : Set Z) (i j : ℕ) (z : (chainComplexQ (actualProduct Z Z)).X i),
      z ∈ originalProductPieceSupport Z Z A B i →
      productHomotopy.hom i j z ∈ originalProductPieceSupport Z Z A B j
  relativeHomotopy :
    ∀ (A B : Set Z), Homotopy (𝟙 (originalRelativeProduct Z Z A B))
      (originalRelativeShAW Z Z A B)
  relativeHomotopy_π :
    ∀ (A B : Set Z) (i j : ℕ),
      (originalRelativeProductπ Z Z A B).f i ≫ (relativeHomotopy A B).hom i j =
        productHomotopy.hom i j ≫ (originalRelativeProductπ Z Z A B).f j
  AW_N : ProductN Z Z ⟶ TensorN Z Z
  shuffle_N : TensorN Z Z ⟶ ProductN Z Z
  AW_N_original : AW_N = productI Z Z ≫ AW ≫ tensorP Z Z
  shuffle_N_original : shuffle_N = tensorI Z Z ≫ shuffle ≫ productP Z Z
  AW_N_after_shuffle_N : shuffle_N ≫ AW_N = 𝟙 (TensorN Z Z)
  shuffle_AW_N_homotopy : Homotopy (𝟙 (ProductN Z Z)) (AW_N ≫ shuffle_N)

/-- These are exact equality requirements, generic over the already fixed maps.
No large geometry-dependent record machinery is generated at specialization. -/
structure TE04CanonicalSurfaceData (Z : TopCat.{0})
    (oldAW : chainComplexQ (actualProduct Z Z) ⟶ awTotalComplex Z Z)
    (oldShuffle : awTotalComplex Z Z ⟶ chainComplexQ (actualProduct Z Z))
    (oldShAW : chainComplexQ (actualProduct Z Z) ⟶ chainComplexQ (actualProduct Z Z))
    (sameGeometry : Prop) where
  core : TE04SurfaceChainCore Z
  geometry_same : sameGeometry
  AW_original : core.AW = oldAW
  shuffle_original : core.shuffle = oldShuffle
  shAW_seed : core.AW ≫ core.shuffle = oldShAW

/-- The canonical source-forward type specializes to the *literal* original
surface, old maps and geometric equality. No additional data argument. -/
abbrev TE04Data :=
  TE04CanonicalSurfaceData Σ₀ (TE03.actual x d n S hn D7).AW
    (TE03.actual x d n S hn D7).shuffle (TE04.actualShAW x d n S hn D7)
    ((TE03.actual x d n S hn D7).geometry = GP03.actual x d n S hn D7)

namespace TE04Data

variable {x d n S hn D7} (B : TE04Data x d n S hn D7)

def core := TE04CanonicalSurfaceData.core B
def geometry_same := TE04CanonicalSurfaceData.geometry_same B
def AW_original := TE04CanonicalSurfaceData.AW_original B
def shuffle_original := TE04CanonicalSurfaceData.shuffle_original B
def shAW_seed := TE04CanonicalSurfaceData.shAW_seed B
def AW := B.core.AW
def shuffle := B.core.shuffle
def productHomotopy := B.core.productHomotopy
def tensorHomotopy := B.core.tensorHomotopy
def productHomotopy_left := B.core.productHomotopy_left
def productHomotopy_right := B.core.productHomotopy_right
def productHomotopy_sum := B.core.productHomotopy_sum
def relativeHomotopy := B.core.relativeHomotopy
def relativeHomotopy_π := B.core.relativeHomotopy_π
def AW_N := B.core.AW_N
def shuffle_N := B.core.shuffle_N
def AW_N_original := B.core.AW_N_original
def shuffle_N_original := B.core.shuffle_N_original
def AW_N_after_shuffle_N := B.core.AW_N_after_shuffle_N
def shuffle_AW_N_homotopy := B.core.shuffle_AW_N_homotopy

end TE04Data

namespace TE04

/-- New true constructor from the already accepted actual TE03 maps and
the original, proved universal and AD07 tensor homotopies. -/
def actual : TE04Data x d n S hn D7 where
  core := {
    AW := (TE03.actual x d n S hn D7).AW
    shuffle := (TE03.actual x d n S hn D7).shuffle
    productHomotopy := originalProductHomotopy Σ₀ Σ₀
    tensorHomotopy := originalTensorRawHomotopy Σ₀ Σ₀
    productHomotopy_left := originalK_leftImage Σ₀ Σ₀
    productHomotopy_right := originalK_rightImage Σ₀ Σ₀
    productHomotopy_sum := originalK_pieceSupport Σ₀ Σ₀
    relativeHomotopy := originalRelativeKHomotopy Σ₀ Σ₀
    relativeHomotopy_π := originalRelativeK_π Σ₀ Σ₀
    AW_N := originalNormalizedAW Σ₀ Σ₀
    shuffle_N := originalNormalizedShuffle Σ₀ Σ₀
    AW_N_original := rfl
    shuffle_N_original := rfl
    AW_N_after_shuffle_N := exact_AW_N_after_original_shuffle_N Σ₀ Σ₀
    shuffle_AW_N_homotopy := originalNormalizedProductHomotopy Σ₀ Σ₀
  }
  geometry_same := TE03.actual_geometry x d n S hn D7
  AW_original := rfl
  shuffle_original := rfl
  shAW_seed := rfl

def actualUnnormalizedEquivalence : HomotopyEquiv C₀ T₀ where
  hom := (actual x d n S hn D7).AW
  inv := (actual x d n S hn D7).shuffle
  homotopyHomInvId := (actual x d n S hn D7).productHomotopy.symm
  homotopyInvHomId := (actual x d n S hn D7).tensorHomotopy.symm

def actualNormalizedEquivalence : HomotopyEquiv (ProductN Σ₀ Σ₀) (TensorN Σ₀ Σ₀) where
  hom := (actual x d n S hn D7).AW_N
  inv := (actual x d n S hn D7).shuffle_N
  homotopyHomInvId := (actual x d n S hn D7).shuffle_AW_N_homotopy.symm
  homotopyInvHomId := Homotopy.ofEq (actual x d n S hn D7).AW_N_after_shuffle_N

/-- The actual TE05 input applies the new original TE04 homotopies to
cochains on the same original closed Σ×Σ and full original tensor. -/
theorem actualTE05_degreeTwo_pullbacks_inverse :
    ActualTwoPullbackEquivalence (actual x d n S hn D7).AW (actual x d n S hn D7).shuffle :=
  let D := actual x d n S hn D7
  original_actual_two_pullback_equivalence D.AW D.shuffle D.productHomotopy D.tensorHomotopy

theorem actualTE05_degreeTwo_surface_call (a : OriginalCohomologyTwo C₀) :
    originalCohomologyTwoPull (actual x d n S hn D7).AW
      (originalCohomologyTwoPull (actual x d n S hn D7).shuffle a) = a :=
  congrArg (fun L : OriginalCohomologyTwo C₀ →ₗ[ℚ] OriginalCohomologyTwo C₀ => L a)
    (actualTE05_degreeTwo_pullbacks_inverse x d n S hn D7).on_source

theorem actualTE05_degreeTwo_tensor_call (b : OriginalCohomologyTwo T₀) :
    originalCohomologyTwoPull (actual x d n S hn D7).shuffle
      (originalCohomologyTwoPull (actual x d n S hn D7).AW b) = b :=
  congrArg (fun L : OriginalCohomologyTwo T₀ →ₗ[ℚ] OriginalCohomologyTwo T₀ => L b)
    (actualTE05_degreeTwo_pullbacks_inverse x d n S hn D7).on_target

#print axioms actual
#print axioms actualUnnormalizedEquivalence
#print axioms actualNormalizedEquivalence
#print axioms actualTE05_degreeTwo_pullbacks_inverse
#print axioms actualTE05_degreeTwo_surface_call
#print axioms actualTE05_degreeTwo_tensor_call

end TE04
end KnotHolonomy.ContractRevision20261117.SourceForward0306
