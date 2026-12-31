import KnotHolonomy.Dots.FamilyInterface
import KnotHolonomy.Family.OrientedDoubleTwistEmbedding

/-! Explicit v2 specialization to the actual orientation-controlled sphere family.
Frozen v1 remains unchanged. These definitions are required output propositions,
not the actual enriched invariant or proofs. Shared disk maps, signs, parameters,
8*P*omega^2 normalization and uniform grade convention remain unchanged. -/
noncomputable section
namespace KnotHolonomy.Dots.V2.Interface
open KnotHolonomy.Family.OrientedDoubleTwistEmbedding

abbrev GammaOne := KnotHolonomy.Dots.FamilyInterface.GammaOne

/-- A for the explicitly oriented-chart family. -/
def FamilyFinite (Γ : GammaOne) : Prop :=
  KnotHolonomy.Dots.FamilyInterface.FamilyFinite actualKnot Γ

/-- B with a single integer grade over the whole actual parameter chamber. -/
def FamilyFixedGradeSpectral (Γ : GammaOne) : Prop :=
  KnotHolonomy.Dots.FamilyInterface.FamilyFixedGradeSpectral actualKnot Γ

/-- C for all representatives and actual immersed disks of the new family. -/
def FamilyDiskCost (Γ : GammaOne) : Prop :=
  KnotHolonomy.Dots.FamilyInterface.FamilyDiskCost actualKnot Γ

end KnotHolonomy.Dots.V2.Interface
