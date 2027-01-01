import TE03OriginalSurface

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.OriginalSurface
open PureAW
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "Σ₀" => SigmaTop x d n S

/-- The image of the actual inclusion A × Σ into Σ × Σ. -/
abbrev leftProductImage (A : Set Σ₀) (k : ℕ) :=
  originalProductChainImage (originalSubspaceInclusion Σ₀ A) (𝟙 Σ₀) k

/-- The image of the actual inclusion Σ × B into Σ × Σ. -/
abbrev rightProductImage (B : Set Σ₀) (k : ℕ) :=
  originalProductChainImage (𝟙 Σ₀) (originalSubspaceInclusion Σ₀ B) k

/-- The corresponding tensor image of the same inclusion A into Σ. -/
abbrev leftTensorImage (A : Set Σ₀) (k : ℕ) :=
  originalTotalTensorImage (originalSubspaceInclusion Σ₀ A) (𝟙 Σ₀) k

/-- The corresponding tensor image of the same inclusion B into Σ. -/
abbrev rightTensorImage (B : Set Σ₀) (k : ℕ) :=
  originalTotalTensorImage (𝟙 Σ₀) (originalSubspaceInclusion Σ₀ B) k

/-- The sum of the two literal inclusion images in the original chain object. -/
abbrev productPieceSupport (A B : Set Σ₀) (k : ℕ) :=
  originalProductPieceSupport Σ₀ Σ₀ A B k

/-- The sum of the corresponding two tensor images. -/
abbrev tensorPieceSupport (A B : Set Σ₀) (k : ℕ) :=
  originalTensorPieceSupport Σ₀ Σ₀ A B k

theorem productPieceSupport_is_image_sum (A B : Set Σ₀) (k : ℕ) :
    productPieceSupport x d n S A B k =
      leftProductImage x d n S A k ⊔ rightProductImage x d n S B k := rfl

theorem tensorPieceSupport_is_image_sum (A B : Set Σ₀) (k : ℕ) :
    tensorPieceSupport x d n S A B k =
      leftTensorImage x d n S A k ⊔ rightTensorImage x d n S B k := rfl

theorem actualAW_leftImage (A : Set Σ₀) (k : ℕ)
    (z : (SurfaceChains x d n S).X k) (hz : z ∈ leftProductImage x d n S A k) :
    (actualAW x d n S).f k z ∈ leftTensorImage x d n S A k :=
  actualAWChainMap_productImage (originalSubspaceInclusion Σ₀ A) (𝟙 Σ₀) k z hz

theorem actualAW_rightImage (B : Set Σ₀) (k : ℕ)
    (z : (SurfaceChains x d n S).X k) (hz : z ∈ rightProductImage x d n S B k) :
    (actualAW x d n S).f k z ∈ rightTensorImage x d n S B k :=
  actualAWChainMap_productImage (𝟙 Σ₀) (originalSubspaceInclusion Σ₀ B) k z hz

theorem actualShuffle_leftImage (A : Set Σ₀) (k : ℕ)
    (z : (SurfaceTensor x d n S).X k) (hz : z ∈ leftTensorImage x d n S A k) :
    (actualShuffle x d n S).f k z ∈ leftProductImage x d n S A k :=
  actualShuffleChainMap_tensorImage (originalSubspaceInclusion Σ₀ A) (𝟙 Σ₀) k z hz

theorem actualShuffle_rightImage (B : Set Σ₀) (k : ℕ)
    (z : (SurfaceTensor x d n S).X k) (hz : z ∈ rightTensorImage x d n S B k) :
    (actualShuffle x d n S).f k z ∈ rightProductImage x d n S B k :=
  actualShuffleChainMap_tensorImage (𝟙 Σ₀) (originalSubspaceInclusion Σ₀ B) k z hz

theorem actualAW_pieceSupport (A B : Set Σ₀) (k : ℕ)
    (z : (SurfaceChains x d n S).X k) (hz : z ∈ productPieceSupport x d n S A B k) :
    (actualAW x d n S).f k z ∈ tensorPieceSupport x d n S A B k :=
  actualAWChainMap_preserves_productPieceSupport Σ₀ Σ₀ A B k z hz

theorem actualShuffle_pieceSupport (A B : Set Σ₀) (k : ℕ)
    (z : (SurfaceTensor x d n S).X k) (hz : z ∈ tensorPieceSupport x d n S A B k) :
    (actualShuffle x d n S).f k z ∈ productPieceSupport x d n S A B k :=
  actualShuffleChainMap_preserves_tensorPieceSupport Σ₀ Σ₀ A B k z hz

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.OriginalSurface
