import AD021015ActualHomotopy
import AD021015SupportTransportV2
import AD021015NativeClosedV4
import AD021015SmoothClosed
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD02Reentry1015
open SC20Actual TauCeti
variable {Y : Type} [TopologicalSpace Y]
/-- The fixed original sd/H, not freely chosen chain endomorphisms. -/
structure SubdivisionPacket (K : (Singular (Y:=Y)).Subcomplex) (hK : AffineClosed K) where
  homotopy : Homotopy (𝟙 (chains K)) (subdivision K hK)
  homotopy_exact : homotopy = subdivisionHomotopy K hK
  sd_readback : ∀ n, subdivisionX K hK n ≫ (inclusion K).f n =
    (inclusion K).f n ≫ singularSubdivisionX rationalCoeff (TopCat.of Y) n
  H_readback : ∀ n, prismX K hK n ≫ (inclusion K).f (n+1) =
    (inclusion K).f n ≫ singularPrismX rationalCoeff (TopCat.of Y) n
  unaugmented : prismX K hK 0 ≫ (chains K).d 1 0 = 𝟙 _ - subdivisionX K hK 0
  boundary : ∀ n, (chains K).d (n+1) n ≫ prismX K hK n +
    prismX K hK (n+1) ≫ (chains K).d (n+2) (n+1) = 𝟙 _ - subdivisionX K hK (n+1)
  relative_sd : ∀ (B : Set Y) (n : ℕ) (x : (chains K).X n),
    x ∈ LinearMap.range ((supportChainForget K B).f n).hom →
    (subdivisionX K hK n).hom x ∈ LinearMap.range ((supportChainForget K B).f n).hom
  relative_H : ∀ (B : Set Y) (n : ℕ) (x : (chains K).X n),
    x ∈ LinearMap.range ((supportChainForget K B).f n).hom →
    (prismX K hK n).hom x ∈ LinearMap.range ((supportChainForget K B).f (n+1)).hom

def subdivisionPacket (K : (Singular (Y:=Y)).Subcomplex) (hK : AffineClosed K) : SubdivisionPacket K hK where
  homotopy := subdivisionHomotopy K hK
  homotopy_exact := rfl
  sd_readback := subdivision_inclusion K hK
  H_readback := prism_inclusion K hK
  unaugmented := homotopy_zero K hK
  boundary := homotopy_succ K hK
  relative_sd := fun B n _ hx => subdivision_preserves_relative K hK B n hx
  relative_H := fun B n _ hx => prism_preserves_relative K hK B n hx
#print axioms subdivisionPacket
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD02Reentry1015
