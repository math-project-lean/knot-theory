import KnotHolonomy.Family.DoubleTwistConwayIdentification
import KnotHolonomy.Family.KnotComplement

/-!
# Fixed Tran target and its actual literal reflection adapter

The source endpoint uses Tran negative/positive. The requested target uses
Tran positive/negative. Their reflection is a genuine diffeomorphism of the
sphere and of the actual open complements; it is not an identity-start ambient
isotopy. Based groups use the transported point explicitly. Positive meridian,
preferred longitude, compact-exterior collar and positive disk-cost transport
are separate obligations, not outputs of this adapter.
-/

noncomputable section
open Set Function
open scoped Manifold ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace KnotHolonomy.Handoff20261011.TargetConvention

open KnotHolonomy.Unknotting
open KnotHolonomy.Family
open KnotHolonomy.Topology.SignedConwayTwoBox

/-- The actual identified source endpoint; its coefficient signs stay explicit. -/
def sourceEndpointRepresentative (m : ℕ) : KnotType.Representative :=
  standardRepresentative .tran m m .negative .positive

/-- The requested native Tran representative, with positive/negative coefficients. -/
def targetRepresentative (m : ℕ) : KnotType.Representative :=
  standardRepresentative .tran m m .positive .negative

/-- The target knot constructor shared by subsequent MAIN consumers. -/
def targetKnot (m : ℕ) : KnotType.Knot := KnotType.mk (targetRepresentative m)

@[simp] theorem targetKnot_eq_Tran (m : ℕ) :
    targetKnot m = signedConwayKnot .tran m m .positive .negative := rfl

/-- The endpoint is literally the KL positive/negative representative in these coordinates. -/
theorem sourceEndpointRepresentative_eq_KL (m : ℕ) :
    sourceEndpointRepresentative m =
      standardRepresentative .kauffmanLambropoulou m m .positive .negative := rfl

/-- Reuse the existing actual whole-source ambient identification, before reflecting. -/
theorem actual_sourceEndpoint_ambientEquiv (m : ℕ) (hm : 2 ≤ m) :
    KnotType.AmbientEquiv (OrientedDoubleTwistEmbedding.actualRepresentative m)
      (sourceEndpointRepresentative m) :=
  DoubleTwistConwayIdentification.actual_KL_ambientEquiv m hm

/-- Preserve the existing source knot equality, with its opposite Tran signs. -/
theorem actualKnot_eq_sourceEndpoint (m : ℕ) (hm : 2 ≤ m) :
    OrientedDoubleTwistEmbedding.actualKnot m = KnotType.mk (sourceEndpointRepresentative m) :=
  DoubleTwistConwayIdentification.actualKnot_eq_TranOppositeConway m hm

/-- The requested target is the literal sphere reflection of that source endpoint. -/
theorem targetRepresentative_literal_mirror (m : ℕ) (z : Circle) :
    targetRepresentative m z =
      TwoTermRationalNumerator.spherePlaneMirror (sourceEndpointRepresentative m z) :=
  DoubleTwistConwayIdentification.intended_TranRepresentative_literal_mirror m z

/-- Image transport follows from the already proved pointwise native reflection. -/
theorem mirror_sourceEndpoint_image_eq_target (m : ℕ) :
    TwoTermRationalNumerator.spherePlaneMirror '' Set.range (sourceEndpointRepresentative m) =
      Set.range (targetRepresentative m) := by
  ext y
  constructor
  · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, targetRepresentative_literal_mirror m z⟩
  · rintro ⟨z, rfl⟩
    exact ⟨sourceEndpointRepresentative m z, ⟨z, rfl⟩,
      (targetRepresentative_literal_mirror m z).symm⟩

/-- Native diffeomorphism between the actual open complements, using the reflection. -/
def sourceEndpointTargetComplementDiffeomorph (m : ℕ) :
    KnotComplement.Complement (sourceEndpointRepresentative m) ≃ₘ⟮𝓡 3, 𝓡 3⟯
      KnotComplement.Complement (targetRepresentative m) :=
  KnotComplement.complementDiffeomorph TwoTermRationalNumerator.spherePlaneMirror
    (mirror_sourceEndpoint_image_eq_target m)

/-- The native complement map is exactly the stated sphere reflection on points. -/
@[simp] theorem sourceEndpointTargetComplementDiffeomorph_apply_coe (m : ℕ)
    (p : KnotComplement.Complement (sourceEndpointRepresentative m)) :
    (sourceEndpointTargetComplementDiffeomorph m p : KnotType.S3) =
      TwoTermRationalNumerator.spherePlaneMirror (p : KnotType.S3) := rfl

/-- Actual source complement to actual target complement, through the existing ambient movie. -/
def actualTargetComplementHomeomorph (m : ℕ) (hm : 2 ≤ m) :
    KnotComplement.Complement (OrientedDoubleTwistEmbedding.actualRepresentative m) ≃ₜ
      KnotComplement.Complement (targetRepresentative m) :=
  (KnotComplement.ambientHomeomorph (actual_sourceEndpoint_ambientEquiv m hm)).trans
    (sourceEndpointTargetComplementDiffeomorph m).toHomeomorph

/-- Genuine based fundamental-group equivalence at the explicitly transported actual point. -/
def actualTargetBasedGroupEquiv (m : ℕ) (hm : 2 ≤ m)
    (p : KnotComplement.Complement (OrientedDoubleTwistEmbedding.actualRepresentative m)) :
    KnotComplement.basedGroup (OrientedDoubleTwistEmbedding.actualRepresentative m) p ≃*
      KnotComplement.basedGroup (targetRepresentative m)
        (actualTargetComplementHomeomorph m hm p) :=
  KnotComplement.groupEquivOfHomeomorph (actualTargetComplementHomeomorph m hm) p

/-- The group adapter is the ordinary induced map of the actual complement homeomorphism. -/
theorem actualTargetBasedGroupEquiv_apply (m : ℕ) (hm : 2 ≤ m)
    (p : KnotComplement.Complement (OrientedDoubleTwistEmbedding.actualRepresentative m))
    (γ : KnotComplement.basedGroup (OrientedDoubleTwistEmbedding.actualRepresentative m) p) :
    actualTargetBasedGroupEquiv m hm p γ =
      FundamentalGroup.map
        ⟨actualTargetComplementHomeomorph m hm, (actualTargetComplementHomeomorph m hm).continuous⟩
        p γ := rfl

/-- The coordinate reflection has determinant -1; its rotation counterpart has +1. -/
theorem reflection_rotation_determinants :
    (NormalizedIntegerTangle.coordinateMatrix NormalizedIntegerTangle.planeMirror).det = -1 ∧
      (NormalizedIntegerTangle.coordinateMatrix NormalizedIntegerTangle.quarterTurn).det = 1 :=
  KnotHolonomy.Topology.SignedConwayTwoBox.reflection_rotation_determinants

/-- The source and target crossing signs differ in the same fixed plane/source convention. -/
theorem source_target_crossing_signs (m : ℕ)
    (q : TwoBoxProjection.CrossingIndex m m) :
    0 < standardOverUnderDet .tran m m .negative .positive q ∧
      standardOverUnderDet .tran m m .positive .negative q < 0 :=
  ⟨KL_positive_negative_overUnderDet_pos m m q,
    Tran_positive_negative_overUnderDet_neg m m q⟩

end KnotHolonomy.Handoff20261011.TargetConvention
