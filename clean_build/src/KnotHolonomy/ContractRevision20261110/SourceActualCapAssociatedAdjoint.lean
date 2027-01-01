import KnotHolonomy.ContractRevision20261110.SourceActualCapAssociatedAdjointCore
import KnotHolonomy.ContractRevision20261110.SourceActualCapOriginalFiberAction
import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapComplement
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-!
The ordinary adjoint vector bundle on the SAME original cap complement.
The acting group is the quotient of the original fundamental group by the
already constructed modulo-n linking kernel. Its action is the existing
action on the SAME based-path quotient cover. The representation uses the
original isotropy evaluated at minus the original integer linking number.
This minus sign follows inverse-prepending in the universal-cover action:
the actual positive deck, which is the inverse-meridian action, acts by the
original isotropy at +1, as proved below.

This supplies ordinary cap bundle data and its literal restriction to the
outgoing piece of the SAME two-cap complement. At the divisor one retains
the already constructed upstairs equivariant product chart; no ordinary
bundle on the divisor, physical seam gauge, global connection, or closed
operator is assumed here.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
open Set Function Bundle Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceActualCapAssociatedAdjoint
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.SeifertRadialPushIn
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapPositiveMeridian
open SourceActualCapMeridianClock SourcePositiveMeridianCharacter
open SourceActualCapCyclicCover SourceActualCapPositiveDeck SourceSubgroupDeck
open SourceCapBranchedCarrier SourceActualCapOriginalFiberAction
open SourceActualTwoCapComplement SourceActualCapAssociatedAdjointCore
open TauCeti TauCeti.UniversalCover

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)

/-- The actual deck quotient, with the original modulo-n linking kernel. -/
abbrev CapDeckGroup :=
  FundamentalGroup (SourceCapComplement x d) (capMeridianBasepoint x d) ⧸
    capCyclicSubgroup x d n

theorem capDeckAction_projection (g : CapDeckGroup x d n)
    (e : CapCyclicComplementCover x d n) :
    capCyclicCoverProjection x d n (g • e) = capCyclicCoverProjection x d n e := by
  induction g using QuotientGroup.induction_on with
  | H g => exact quotientAction_projection _ (capModuloCharacter x d n) g e

theorem capDeckAction_continuous (g : CapDeckGroup x d n) :
    Continuous (fun e : CapCyclicComplementCover x d n => g • e) := by
  induction g using QuotientGroup.induction_on with
  | H g => exact quotientAction_continuous _ (capModuloCharacter x d n) g

/-- Freeness is proved on the literal subgroup quotient, not assumed. -/
theorem capDeckAction_free (g : CapDeckGroup x d n)
    (e : CapCyclicComplementCover x d n) (h : g • e = e) : g = 1 := by
  induction g using QuotientGroup.induction_on with
  | H g =>
      induction e using Quotient.inductionOn' with
      | h e =>
          have hg : g ∈ capCyclicSubgroup x d n :=
            (TauCeti.MulAction.orbitRelQuotient_smul_eq_base_iff
              (capCyclicSubgroup x d n) g e).mp h
          exact (QuotientGroup.eq_one_iff g).mpr hg

theorem capDeckAction_orbit_iff (a b : CapCyclicComplementCover x d n) :
    capCyclicCoverProjection x d n a = capCyclicCoverProjection x d n b ↔
      a ∈ MulAction.orbit (CapDeckGroup x d n) b := by
  constructor
  · induction a using Quotient.inductionOn' with
    | h a =>
        induction b using Quotient.inductionOn' with
        | h b =>
            intro hab
            obtain ⟨g, hg⟩ := proj_eq_iff_mem_orbit.mp hab
            refine ⟨(g : CapDeckGroup x d n), ?_⟩
            exact congrArg (subgroupQuotientMap (capMeridianBasepoint x d)
              (capCyclicSubgroup x d n)) hg
  · rintro ⟨g, rfl⟩
    exact capDeckAction_projection x d n g b

/-- The original cap cover is a quotient covering for this actual deck
group. Local disjointness follows from its existing covering theorem and
the freeness just proved. -/
theorem capDeck_isQuotientCovering :
    IsQuotientCoveringMap (capCyclicCoverProjection x d n) (CapDeckGroup x d n) where
  toIsQuotientMap := (capCyclicCoverProjection_isCovering x d n).isQuotientMap
    (capCyclicCoverProjection_surjective x d n)
  continuous_const_smul := capDeckAction_continuous x d n
  apply_eq_iff_mem_orbit := capDeckAction_orbit_iff x d n _ _
  disjoint e := by
    let h := (capCyclicCoverProjection_isCovering x d n).isLocalHomeomorph
    let s := h.localInverseAt e
    refine ⟨s.target, s.open_target.mem_nhds h.self_mem_localInverseAt_target, ?_⟩
    rintro g ⟨_, ⟨v, hv, rfl⟩, hgv⟩
    exact capDeckAction_free x d n g v
      (h.injOn_localInverseAt_target hgv hv (capDeckAction_projection x d n g v))

/-- Inverse-prepending is retained literally. This group element is the
existing positive cap deck transformation. -/
def capPositiveDeckClass : CapDeckGroup x d n :=
  ((capPositiveMeridianClass x d)⁻¹ :
    FundamentalGroup (SourceCapComplement x d) (capMeridianBasepoint x d))

theorem capPositiveDeckClass_smul (e : CapCyclicComplementCover x d n) :
    capPositiveDeckClass x d n • e = capPositiveDeck x d n e := rfl

variable {omega : ℝ} (S : ASDSetup.Raw.{u} d.disk n omega)

/-- The original real isometry, with its actual inverse, as a unit in
the continuous endomorphism algebra. -/
def originalCapIsotropyUnit (k : ℤ) : (AdjointModel →L[ℝ] AdjointModel)ˣ where
  val := (originalCapIsotropy x d n S k).toContinuousLinearEquiv.toContinuousLinearMap
  inv := (originalCapIsotropy x d n S (-k)).toContinuousLinearEquiv.toContinuousLinearMap
  val_inv := by
    apply ContinuousLinearMap.ext
    intro v
    change (originalOutgoingFiberChart x d n S).isotropy k
      ((originalOutgoingFiberChart x d n S).isotropy (-k) v) = v
    rw [← (originalOutgoingFiberChart x d n S).isotropy_add, add_neg_cancel,
      (originalOutgoingFiberChart x d n S).isotropy_zero]
    rfl
  inv_val := by
    apply ContinuousLinearMap.ext
    intro v
    change (originalOutgoingFiberChart x d n S).isotropy (-k)
      ((originalOutgoingFiberChart x d n S).isotropy k v) = v
    rw [← (originalOutgoingFiberChart x d n S).isotropy_add, neg_add_cancel,
      (originalOutgoingFiberChart x d n S).isotropy_zero]
    rfl

theorem originalCapIsotropyUnit_apply (k : ℤ) (v : AdjointModel) :
    (originalCapIsotropyUnit x d n S k : AdjointModel →L[ℝ] AdjointModel) v =
      originalCapIsotropy x d n S k v := rfl

def originalCapIntegerRepresentation :
    Multiplicative ℤ →* (AdjointModel →L[ℝ] AdjointModel)ˣ where
  toFun k := originalCapIsotropyUnit x d n S (Multiplicative.toAdd k)
  map_one' := by
    apply Units.ext
    apply ContinuousLinearMap.ext
    intro v
    change (originalOutgoingFiberChart x d n S).isotropy 0 v = v
    rw [(originalOutgoingFiberChart x d n S).isotropy_zero]
    rfl
  map_mul' k l := by
    apply Units.ext
    apply ContinuousLinearMap.ext
    intro v
    exact (originalOutgoingFiberChart x d n S).isotropy_add
      (Multiplicative.toAdd k) (Multiplicative.toAdd l) v

theorem originalCapIntegerRepresentation_order :
    originalCapIntegerRepresentation x d n S (Multiplicative.ofAdd (n : ℤ)) = 1 := by
  apply Units.ext
  apply ContinuousLinearMap.ext
  intro v
  exact (originalOutgoingFiberChart x d n S).isotropy_order v

theorem originalCapIntegerRepresentation_multiple (k : ℤ) :
    originalCapIntegerRepresentation x d n S (Multiplicative.ofAdd (k * (n : ℤ))) = 1 := by
  have h : originalCapIntegerRepresentation x d n S (Multiplicative.ofAdd (k • (n : ℤ))) =
      originalCapIntegerRepresentation x d n S (Multiplicative.ofAdd (n : ℤ)) ^ k :=
    map_zpow (originalCapIntegerRepresentation x d n S) (Multiplicative.ofAdd (n : ℤ)) k
  rw [originalCapIntegerRepresentation_order, one_zpow] at h
  simpa [zsmul_eq_mul] using h

/-- Minus the SAME original integer linking character; no logarithm of
an exponential and no replacement holonomy are chosen. -/
def capOriginalNegativeLinkRepresentation :
    FundamentalGroup (SourceCapComplement x d) (capMeridianBasepoint x d) →*
      (AdjointModel →L[ℝ] AdjointModel)ˣ where
  toFun g := originalCapIntegerRepresentation x d n S
    (Multiplicative.ofAdd (-Multiplicative.toAdd (capLinkingCharacter x d g)))
  map_one' := by
    rw [map_one]
    change originalCapIntegerRepresentation x d n S (Multiplicative.ofAdd (-(0 : ℤ))) = 1
    rw [neg_zero]
    apply Units.ext
    apply ContinuousLinearMap.ext
    intro v
    change (originalOutgoingFiberChart x d n S).isotropy 0 v = v
    rw [(originalOutgoingFiberChart x d n S).isotropy_zero]
    rfl
  map_mul' g h := by
    rw [map_mul]
    change originalCapIntegerRepresentation x d n S
      (Multiplicative.ofAdd (-(Multiplicative.toAdd (capLinkingCharacter x d g) +
        Multiplicative.toAdd (capLinkingCharacter x d h)))) = _
    rw [neg_add]
    exact (originalCapIntegerRepresentation x d n S).map_mul
      (Multiplicative.ofAdd (-Multiplicative.toAdd (capLinkingCharacter x d g)))
      (Multiplicative.ofAdd (-Multiplicative.toAdd (capLinkingCharacter x d h)))

theorem capCyclicSubgroup_le_originalRepresentation_kernel :
    capCyclicSubgroup x d n ≤ (capOriginalNegativeLinkRepresentation x d n S).ker := by
  intro g hg
  obtain ⟨k, hk⟩ := (capCyclicSubgroup_mem_iff x d n g).mp hg
  change originalCapIntegerRepresentation x d n S
    (Multiplicative.ofAdd (-Multiplicative.toAdd (capLinkingCharacter x d g))) = 1
  rw [hk]
  have hcomm : -((n : ℤ) * k) = (-k) * (n : ℤ) := by ring
  rw [hcomm]
  exact originalCapIntegerRepresentation_multiple x d n S (-k)

/-- The original representation descends to the actual deck quotient. -/
def capOriginalDeckRepresentation :
    CapDeckGroup x d n →* (AdjointModel →L[ℝ] AdjointModel)ˣ :=
  QuotientGroup.lift (capCyclicSubgroup x d n) (capOriginalNegativeLinkRepresentation x d n S)
    (capCyclicSubgroup_le_originalRepresentation_kernel x d n S)

theorem capOriginalDeckRepresentation_mk
    (g : FundamentalGroup (SourceCapComplement x d) (capMeridianBasepoint x d))
    (v : AdjointModel) :
    (capOriginalDeckRepresentation x d n S (g : CapDeckGroup x d n) :
      AdjointModel →L[ℝ] AdjointModel) v =
      originalCapIsotropy x d n S (-Multiplicative.toAdd (capLinkingCharacter x d g)) v := rfl

/-- The sign convention is discharged at the actual positive deck. -/
theorem capOriginalDeckRepresentation_positive (v : AdjointModel) :
    (capOriginalDeckRepresentation x d n S (capPositiveDeckClass x d n) :
      AdjointModel →L[ℝ] AdjointModel) v = originalCapIsotropy x d n S 1 v := by
  change originalCapIsotropy x d n S
    (-Multiplicative.toAdd (capLinkingCharacter x d (capPositiveMeridianClass x d)⁻¹)) v = _
  rw [map_inv]
  change originalCapIsotropy x d n S
    (-(-Multiplicative.toAdd (capLinkingCharacter x d (capPositiveMeridianClass x d)))) v = _
  rw [neg_neg,capLinkingCharacter_positive]
  rfl

theorem capOriginalDeckRepresentation_norm (g : CapDeckGroup x d n) (v : AdjointModel) :
    ‖(capOriginalDeckRepresentation x d n S g : AdjointModel →L[ℝ] AdjointModel) v‖ = ‖v‖ := by
  induction g using QuotientGroup.induction_on with
  | H g =>
      rw [capOriginalDeckRepresentation_mk]
      exact (originalCapIsotropy x d n S
        (-Multiplicative.toAdd (capLinkingCharacter x d g))).norm_map v

/-- The actual ordinary cap adjoint bundle, assembled from the existing
cover and the representation of the original isotropy. -/
def capAdjointCore :
    VectorBundleCore ℝ (SourceCapComplement x d) AdjointModel (CapCyclicComplementCover x d n) :=
  associatedCore (capDeck_isQuotientCovering x d n) (capOriginalDeckRepresentation x d n S)

abbrev CapAdjointFiber : SourceCapComplement x d → Type := (capAdjointCore x d n S).Fiber

instance capAdjointFiber_normedAddCommGroup (y : SourceCapComplement x d) :
    NormedAddCommGroup (CapAdjointFiber x d n S y) := inferInstanceAs (NormedAddCommGroup AdjointModel)

instance capAdjointFiber_normedSpace (y : SourceCapComplement x d) :
    NormedSpace ℝ (CapAdjointFiber x d n S y) := inferInstanceAs (NormedSpace ℝ AdjointModel)

instance capAdjointFiber_innerProductSpace (y : SourceCapComplement x d) :
    InnerProductSpace ℝ (CapAdjointFiber x d n S y) :=
  inferInstanceAs (InnerProductSpace ℝ AdjointModel)

instance capAdjointFiber_completeSpace (y : SourceCapComplement x d) :
    CompleteSpace (CapAdjointFiber x d n S y) := inferInstanceAs (CompleteSpace AdjointModel)

theorem capAdjointCore_coordChange_norm (a b : CapCyclicComplementCover x d n)
    (y : SourceCapComplement x d) (v : AdjointModel) :
    ‖(capAdjointCore x d n S).coordChange a b y v‖ = ‖v‖ :=
  capOriginalDeckRepresentation_norm x d n S _ v

def capAdjointUpstairsCoordinate (s : ∀ y, CapAdjointFiber x d n S y) :
    CapCyclicComplementCover x d n → AdjointModel :=
  (associatedSectionEquiv (capDeck_isQuotientCovering x d n)
    (capOriginalDeckRepresentation x d n S) s).val

theorem capAdjointUpstairsCoordinate_positiveDeck
    (s : ∀ y, CapAdjointFiber x d n S y) (e : CapCyclicComplementCover x d n) :
    capAdjointUpstairsCoordinate x d n S s (capPositiveDeck x d n e) =
      originalCapIsotropy x d n S 1 (capAdjointUpstairsCoordinate x d n S s e) := by
  have h := (associatedSectionEquiv (capDeck_isQuotientCovering x d n)
    (capOriginalDeckRepresentation x d n S) s).property (capPositiveDeckClass x d n) e
  rw [capPositiveDeckClass_smul, capOriginalDeckRepresentation_positive] at h
  exact h

theorem capAdjointUpstairsCoordinate_originalChart
    (s : ∀ y, CapAdjointFiber x d n S y) (e : CapCyclicComplementCover x d n)
    (z : Completion.Surface d.disk) :
    capAdjointUpstairsCoordinate x d n S s (capPositiveDeck x d n e) =
      (S.atlas.charts z).isotropy 1 (capAdjointUpstairsCoordinate x d n S s e) := by
  rw [capAdjointUpstairsCoordinate_positiveDeck, originalCapIsotropy_same x d n S z 1]

/-- Literal restriction from the outgoing open piece to the original
closed-ball complement on which the actual cyclic cover is defined. -/
def outgoingComplementToCap : C(outgoingComplementOpen x d, SourceCapComplement x d) where
  toFun y := ⟨⟨y.val.val, Metric.ball_subset_closedBall y.val.property⟩, y.property⟩
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ |>.subtype_mk _

theorem outgoingComplementToCap_readback (y : outgoingComplementOpen x d) :
    (outgoingComplementToCap x d y).val.val = y.val.val := rfl

/-- Restricting the actual cap cocycle to the outgoing open piece of M.
The fiber maps are unchanged; this is the literal base pullback. -/
def outgoingCapAdjointCore :
    VectorBundleCore ℝ (outgoingComplementOpen x d) AdjointModel (CapCyclicComplementCover x d n) where
  baseSet a := outgoingComplementToCap x d ⁻¹' (capAdjointCore x d n S).baseSet a
  isOpen_baseSet a := ((capAdjointCore x d n S).isOpen_baseSet a).preimage
    (outgoingComplementToCap x d).continuous
  indexAt y := (capAdjointCore x d n S).indexAt (outgoingComplementToCap x d y)
  mem_baseSet_at y := (capAdjointCore x d n S).mem_baseSet_at (outgoingComplementToCap x d y)
  coordChange a b y := (capAdjointCore x d n S).coordChange a b (outgoingComplementToCap x d y)
  coordChange_self a y hy v := (capAdjointCore x d n S).coordChange_self a _ hy v
  continuousOn_coordChange a b := ((capAdjointCore x d n S).continuousOn_coordChange a b).comp
    (outgoingComplementToCap x d).continuous.continuousOn (fun _ h => h)
  coordChange_comp a b c y hy v := (capAdjointCore x d n S).coordChange_comp a b c _ hy v

theorem outgoingCapAdjointCore_coordChange (a b : CapCyclicComplementCover x d n)
    (y : outgoingComplementOpen x d) :
    (outgoingCapAdjointCore x d n S).coordChange a b y =
      (capAdjointCore x d n S).coordChange a b (outgoingComplementToCap x d y) := rfl

/-- Smoothness on the ordinary open cap comes from the actually locally
constant transition maps; no smoothness of a chosen global lift is used. -/
instance outgoingCapAdjointCore_smooth : (outgoingCapAdjointCore x d n S).IsContMDiff (𝓡 4) ∞ where
  contMDiffOn_coordChange a b y hy := by
    have he := eventually_associatedCore_coordChange_eq (capDeck_isQuotientCovering x d n)
      (capOriginalDeckRepresentation x d n S) hy
    exact (contMDiffAt_const.congr_of_eventuallyEq
      ((outgoingComplementToCap x d).continuous.continuousAt.eventually he)).contMDiffWithinAt

#print axioms capDeck_isQuotientCovering
#print axioms capOriginalDeckRepresentation_positive
#print axioms capAdjointCore
#print axioms capAdjointUpstairsCoordinate_originalChart
#print axioms outgoingCapAdjointCore_smooth
end KnotHolonomy.ContractRevision20261110.SourceActualCapAssociatedAdjoint
