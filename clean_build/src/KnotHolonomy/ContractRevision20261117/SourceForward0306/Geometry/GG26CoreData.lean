import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26FullOrder
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26RootPowers
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26LieOrientation
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26PhysicalFibre
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open Geometry.GG16 Geometry.GG17 Geometry.GG26
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ} (C : OrbifoldChart E nu omega)

/-- The constructed original isotropy CORE, deliberately not final GG26Data.
Chosen global initial point and transported boundary matching remain GG25 dependencies. -/
structure GG26OriginalIsotropyCore where
  integer_readback : ∀ k : ℤ, originalFiniteIsometry E C (k : ZMod nu) = C.isotropy k
  add : ∀ k l a, originalFiniteIsometry E C (k+l) a =
    originalFiniteIsometry E C k (originalFiniteIsometry E C l a)
  generator_order : (originalFiniteIsometry E C 1)^nu=1
  inverse_order : ((originalFiniteIsometry E C 1).symm)^nu=1
  metric : ∀ k a b, inner ℝ (originalFiniteIsometry E C k a)
    (originalFiniteIsometry E C k b) = inner ℝ a b
  bracket : ∀ k a b, originalFiniteIsometry E C k (actualModelBracket a b)=
    actualModelBracket (originalFiniteIsometry E C k a) (originalFiniteIsometry E C k b)
  volume : ∀ k a b c, originalNativeVolume (originalFiniteIsometry E C k a)
    (originalFiniteIsometry E C k b) (originalFiniteIsometry E C k c)=originalNativeVolume a b c
  Cartan : ∀ k, originalFiniteIsometry E C k originalNativeH=originalNativeH
  lower : ∀ k c, originalFiniteIsometry E C k (originalNativeLowerRoot c)=
    originalNativeLowerRoot ((lowerGeneratorCharacter omega)^k.val*c)
  physical_fibre_readback : ∀ (x : OffAxisSource (G := G) nu C.chart) k a,
    C.fiberIsometry x (originalFibreFiniteIsometry E C x k a)=
      originalFiniteIsometry E C k (C.fiberIsometry x a)

def originalIsotropyCore : GG26OriginalIsotropyCore E C where
  integer_readback := originalFiniteIsometry_intCast E C
  add := originalFiniteIsometry_add E C
  generator_order := originalFiniteIsometry_generator_pow_order E C
  inverse_order := originalFiniteIsometry_inverse_generator_pow_order E C
  metric := originalFiniteIsometry_metric E C
  bracket := originalFiniteIsometry_bracket E C
  volume := originalFiniteIsometry_volume E C
  Cartan := originalFiniteIsometry_Cartan E C
  lower := originalFiniteIsometry_lower E C
  physical_fibre_readback := originalFibreFiniteIsometry_readback E C

end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.originalIsotropyCore
