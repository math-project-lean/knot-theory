import P053N12OriginalNativeChannel
import P053E29OriginalRoughGraph

/-! The exact original minus product type aliases and five-field N11
operator record. The retained factor is the preserved original rough
graph and the cap factors are the original physical I13 channels. This
module constructs no replacement operator and assumes no estimate,
density, compactness, or factorization conclusion. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 8192
open Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalProductCores
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open P036OriginalTargetDensity P053E29OriginalRoughGraph
universe u v w
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
  (Cap : Bool → OriginalNativeAnalyticChannel.{v,w})

abbrev MinusSource := WithLp 2 (actualGraphSource S ×
  PiLp 2 (fun side => (Cap side).SourceSpace S.order))
abbrev MinusTarget := WithLp 2 (actualGraphTarget S ×
  PiLp 2 (fun side => (Cap side).TargetSpace (S.order-1)))

#print axioms MinusSource
#print axioms MinusTarget
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalProductCores

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.N11
universe uEm uEp uFm uFp uRet

/-- Only the five existing N10 maps. The concrete wrapper below fixes
all five carriers to the original weighted channel products. -/
structure RetainedChannelOperators
    (EM : Type uEm) (EP : Type uEp) (FM : Type uFm)
    (FP : Type uFp) (FR : Type uRet)
    [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    [NormedAddCommGroup FM] [NormedSpace ℝ FM]
    [NormedAddCommGroup FP] [NormedSpace ℝ FP]
    [NormedAddCommGroup FR] [NormedSpace ℝ FR] where
  sourceRotation : EM →L[ℝ] EP
  Pplus : EP →L[ℝ] FP
  Pminus : EM →L[ℝ] FM
  targetRotation : FM →L[ℝ] FP
  retainedA : FP →L[ℝ] FR

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.N11

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053N12OriginalMinusProducts
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open P036OriginalTargetDensity P053E29OriginalRoughGraph P043OriginalProductCores
universe u v w a b c e
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
  (Cap : Bool → OriginalNativeAnalyticChannel.{v,w})
  (C : OriginalNativeAnalyticChannel.{a,b})
  (D : Bool → OriginalNativeAnalyticChannel.{c,e})

/-- Only specialization of the original record to its unchanged physical
products. The actual U/V and the original P± still have to be bound. -/
abbrev OriginalOperators := Analytic.N11.RetainedChannelOperators
  (MinusSource S Cap) (originalN11PlusSource C D S.order)
  (MinusTarget S Cap) (originalN11PlusTarget C D (S.order-1))
  (actualGraphTarget S)

#print axioms OriginalOperators
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053N12OriginalMinusProducts
