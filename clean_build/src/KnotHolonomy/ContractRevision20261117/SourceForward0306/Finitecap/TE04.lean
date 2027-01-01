import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE03

/- The actual TE04 input consumer requested by R-P032.
This file consumes the fixed canonical TE03 maps on the original unnormalized
product complex. It does not declare TE04Data or a normalized inverse/homotopy;
the full C0306-317 contract remains a separate subsequent theorem. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2500
set_option maxHeartbeats 1500000
open CategoryTheory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04
open TE03.PureAW TE03.OriginalSurface
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (D7 : GG07Data x d n S hn)
local notation "Σ₀" => SigmaTop x d n S

/-- TE04 actually consumes the two maps produced by the canonical TE03 input. -/
def actualShAW : SurfaceChains x d n S ⟶ SurfaceChains x d n S :=
  (TE03.actual x d n S hn D7).AW ≫ (TE03.actual x d n S hn D7).shuffle

/-- Exact readback to the original unnormalized product chain maps. -/
theorem actualShAW_original :
    actualShAW x d n S hn D7 = actualAWChainMap Σ₀ Σ₀ ≫ actualShuffleChainMap Σ₀ Σ₀ := rfl

theorem actualShAW_uses_canonical (k : ℕ) (z : (SurfaceChains x d n S).X k) :
    (actualShAW x d n S hn D7).f k z =
      (TE03.actual x d n S hn D7).shuffle.f k ((TE03.actual x d n S hn D7).AW.f k z) := rfl

/-- The chain-map equation is on the original product differential. -/
theorem actualShAW_commutes (k : ℕ) :
    (actualShAW x d n S hn D7).f (k+1) ≫ (SurfaceChains x d n S).d (k+1) k =
      (SurfaceChains x d n S).d (k+1) k ≫ (actualShAW x d n S hn D7).f k :=
  (actualShAW x d n S hn D7).comm (k+1) k

/-- The genuine product generator is passed through those same two actual maps. -/
theorem actualShAW_original_unit (k : ℕ)
    (s : originalSimplex (SurfaceProduct x d n S) k) :
    (actualShAW x d n S hn D7).f k (originalUnit (SurfaceProduct x d n S) s) =
      shuffleTotalMap Σ₀ Σ₀ k
        (awTotalMap Σ₀ Σ₀ k (originalUnit (SurfaceProduct x d n S) s)) := rfl

theorem actualShAW_leftImage (A : Set Σ₀) (k : ℕ)
    (z : (SurfaceChains x d n S).X k) (hz : z ∈ leftProductImage x d n S A k) :
    (actualShAW x d n S hn D7).f k z ∈ leftProductImage x d n S A k := by
  change (TE03.actual x d n S hn D7).shuffle.f k
    ((TE03.actual x d n S hn D7).AW.f k z) ∈ leftProductImage x d n S A k
  exact (TE03.actual x d n S hn D7).shuffle_left A k _
    ((TE03.actual x d n S hn D7).aw_left A k z hz)

theorem actualShAW_rightImage (B : Set Σ₀) (k : ℕ)
    (z : (SurfaceChains x d n S).X k) (hz : z ∈ rightProductImage x d n S B k) :
    (actualShAW x d n S hn D7).f k z ∈ rightProductImage x d n S B k := by
  change (TE03.actual x d n S hn D7).shuffle.f k
    ((TE03.actual x d n S hn D7).AW.f k z) ∈ rightProductImage x d n S B k
  exact (TE03.actual x d n S hn D7).shuffle_right B k _
    ((TE03.actual x d n S hn D7).aw_right B k z hz)

/-- The actual TE04 composite preserves exactly the sum of the two inclusion
images, with the same physical subsets A and B as the canonical TE03 input. -/
theorem actualShAW_pieceSupport (A B : Set Σ₀) (k : ℕ)
    (z : (SurfaceChains x d n S).X k) (hz : z ∈ productPieceSupport x d n S A B k) :
    (actualShAW x d n S hn D7).f k z ∈ productPieceSupport x d n S A B k := by
  change (TE03.actual x d n S hn D7).shuffle.f k
    ((TE03.actual x d n S hn D7).AW.f k z) ∈ productPieceSupport x d n S A B k
  exact (TE03.actual x d n S hn D7).shuffle_support A B k _
    ((TE03.actual x d n S hn D7).aw_support A B k z hz)

/-- The exact bounded consumer contract: original composite and support.
This is intentionally not the separate full TE04Data homotopy contract. -/
structure ConsumerCore (C : ChainComplex (ModuleCat.{0} ℚ) ℕ) (P : Type)
    (canonical originalMap : C ⟶ C)
    (leftImage rightImage : Set P → (k : ℕ) → Submodule ℚ (C.X k))
    (sumImage : Set P → Set P → (k : ℕ) → Submodule ℚ (C.X k)) where
  shAW : C ⟶ C
  from_canonical : shAW = canonical
  original : shAW = originalMap
  left_support : ∀ (A : Set P) (k : ℕ) (z : C.X k),
    z ∈ leftImage A k → shAW.f k z ∈ leftImage A k
  right_support : ∀ (B : Set P) (k : ℕ) (z : C.X k),
    z ∈ rightImage B k → shAW.f k z ∈ rightImage B k
  sum_support : ∀ (A B : Set P) (k : ℕ) (z : C.X k),
    z ∈ sumImage A B k → shAW.f k z ∈ sumImage A B k

/-- Every shell parameter is fixed to the same original chain object, physical
subsets, and the same two canonical TE03 maps. -/
abbrev ActualTE03Consumer :=
  ConsumerCore (SurfaceChains x d n S) (SigmaTop x d n S)
    ((TE03.actual x d n S hn D7).AW ≫ (TE03.actual x d n S hn D7).shuffle)
    (actualAWChainMap Σ₀ Σ₀ ≫ actualShuffleChainMap Σ₀ Σ₀)
    (leftProductImage x d n S) (rightProductImage x d n S) (productPieceSupport x d n S)

/-- Constructed from TE03.actual, with no externally supplied maps. -/
def actualTE03Consumer : ActualTE03Consumer x d n S hn D7 where
  shAW := actualShAW x d n S hn D7
  from_canonical := rfl
  original := rfl
  left_support := actualShAW_leftImage x d n S hn D7
  right_support := actualShAW_rightImage x d n S hn D7
  sum_support := actualShAW_pieceSupport x d n S hn D7

/-- A literal final call through the constructed TE04 consumer returns an
original unnormalized chain with the original image-sum support. -/
theorem actualTE03Consumer_applied (A B : Set Σ₀) (k : ℕ)
    (z : (SurfaceChains x d n S).X k) (hz : z ∈ productPieceSupport x d n S A B k) :
    (actualTE03Consumer x d n S hn D7).shAW.f k z ∈
      originalProductPieceSupport Σ₀ Σ₀ A B k :=
  (actualTE03Consumer x d n S hn D7).sum_support A B k z hz

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04
