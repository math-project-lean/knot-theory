import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapPieceDiffeomorph001
import KnotHolonomy.ContractRevision20261110.SourcePartialMetricCompatibility001
import KnotHolonomy.ContractRevision20261110.SourceOpenMetricGlue001
import KnotHolonomy.ContractRevision20261110.SourceSmoothMetricQuadratic

/-!
The three literal inverse-derivative tensors on the SAME ordinary divisor
complement of the fixed two-cap quotient.  The retained tensor is the
pullback of the original S.metricData.metric by the actual original point
map.  Cap tensors remain explicit until their actual matched metric tuple
is supplied by the outgoing and incoming constructions.

The index consists of actual points of the three pieces.  Thus no anchor,
nonempty piece or chart is added to the SOURCE hypotheses.  Different
anchors give the same metric on the entire physical image.  The two cap
images are disjoint by the original quotient inclusion, not by an abstract
cover assumption.  Cross-seam equality is supplied separately by the actual
refined collar comparison.  This file does not construct D_X or its domain.

DRAFT_UNBUILT: kernel build and exact-owner recursive audit are pending.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2048
open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing SourceSmoothTensorPullback
open SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualTwoCapComplement
open SourceActualTwoCapShrunkCover SourceActualTwoCapPieceDiffeomorph001
open SourceOpenInclusionSmooth001 SourcePartialMetricPullback001
open SourcePartialMetricCompatibility001 SourceOpenMetricGlue001 SourceSmoothMetricQuadratic

/-- Three literal open inclusions, restricted into another open subset of
    the same manifold, have injective derivative. -/
theorem nestedOpen_restriction_derivative_injective
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens U)
    (W : TopologicalSpace.Opens V) (O : TopologicalSpace.Opens M)
    (f : W → O) (hf : ContMDiff I I ∞ f)
    (he : ∀ q, (f q).val = q.val.val.val) (q : W) :
    Injective (mfderiv I I f q) := by
  let i₀ : W → V := Subtype.val
  let i₁ : V → U := Subtype.val
  let i₂ : U → M := Subtype.val
  have h₀ : ContMDiff I I ∞ i₀ := contMDiff_subtype_val (I := I) (U := W)
  have h₁ : ContMDiff I I ∞ i₁ := contMDiff_subtype_val (I := I) (U := V)
  have h₂ : ContMDiff I I ∞ i₂ := contMDiff_subtype_val (I := I) (U := U)
  have hF : Injective (mfderiv I I (i₂ ∘ (i₁ ∘ i₀)) q) := by
    rw [mfderiv_comp q ((h₂ _).mdifferentiableAt (by simp))
      (((h₁.comp h₀) q).mdifferentiableAt (by simp)),
      mfderiv_comp q ((h₁ _).mdifferentiableAt (by simp))
        ((h₀ q).mdifferentiableAt (by simp))]
    exact ((Manifold.IsSmoothEmbedding.of_opens (I := I) (n := ∞) U).isImmersion.mfderiv_injective
        (by simp) q.val.val).comp
      (((Manifold.IsSmoothEmbedding.of_opens (I := I) (n := ∞) V).isImmersion.mfderiv_injective
          (by simp) q.val).comp
        ((Manifold.IsSmoothEmbedding.of_opens (I := I) (n := ∞) W).isImmersion.mfderiv_injective
            (by simp) q))
  have heq : (Subtype.val : O → M) ∘ f = i₂ ∘ (i₁ ∘ i₀) := funext he
  rw [← heq, mfderiv_comp q
    (((contMDiff_subtype_val (I := I) (U := O) (n := ∞)) _).mdifferentiableAt (by simp))
    ((hf q).mdifferentiableAt (by simp))] at hF
  exact Function.Injective.of_comp hF

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (gamma : ℝ)

/-- The unchanged original physical point, on the smaller retained piece. -/
def actualRetainedOriginalPoint
    (q : retainedOriginalComplementOpen x d S.completion gamma) :
    ASDGeometry.Complement S.completion :=
  originalComplementToOriginal x d S.completion q.val

theorem actualRetainedOriginalPoint_smooth :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ContMDiff (𝓡 4) (𝓡 4) ∞ (actualRetainedOriginalPoint x d n S gamma) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (originalComplementToOriginal_smooth x d S.completion).comp contMDiff_subtype_val

/-- The derivative is injective because the map is the literal composition
of three ordinary open inclusions, followed by restriction to the SAME
original divisor complement. -/
theorem actualRetainedOriginalPoint_derivative_injective :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀ (q : retainedOriginalComplementOpen x d S.completion gamma),
    Injective (mfderiv (𝓡 4) (𝓡 4) (actualRetainedOriginalPoint x d n S gamma) q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro q
  exact nestedOpen_restriction_derivative_injective (𝓡 4)
    (capAttachmentOriginalPiece x d S.completion)
    (originalComplementOpen x d S.completion)
    (retainedOriginalComplementOpen x d S.completion gamma)
    S.completion.complementOpen (actualRetainedOriginalPoint x d n S gamma)
    (actualRetainedOriginalPoint_smooth x d n S gamma) (fun _ => rfl) q

def actualRetainedMetricTensor
    (q : retainedOriginalComplementOpen x d S.completion gamma) :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact smoothTensorPullback (𝓡 4) (𝓡 4) (actualRetainedOriginalPoint x d n S gamma)
    S.metricData.metric.tensor q

theorem actualRetainedMetricTensor_apply :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀ (q : retainedOriginalComplementOpen x d S.completion gamma)
    (a b : TangentSpace (𝓡 4) q),
    actualRetainedMetricTensor x d n S gamma q a b =
      S.metricData.metric.tensor (actualRetainedOriginalPoint x d n S gamma q)
        (mfderiv (𝓡 4) (𝓡 4) (actualRetainedOriginalPoint x d n S gamma) q a)
        (mfderiv (𝓡 4) (𝓡 4) (actualRetainedOriginalPoint x d n S gamma) q b) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro q a b
  exact rfl

theorem actualRetainedMetricTensor_symmetric :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀ (q : retainedOriginalComplementOpen x d S.completion gamma)
    (a b : TangentSpace (𝓡 4) q),
    actualRetainedMetricTensor x d n S gamma q a b =
      actualRetainedMetricTensor x d n S gamma q b a := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro q a b
  exact S.metricData.metric.symmetric _ _ _

theorem actualRetainedMetricTensor_positive :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀ (q : retainedOriginalComplementOpen x d S.completion gamma)
    (a : TangentSpace (𝓡 4) q) (ha : a ≠ 0),
    0 < actualRetainedMetricTensor x d n S gamma q a a := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro q a ha
  apply S.metricData.metric.positive
  intro hz
  exact ha ((actualRetainedOriginalPoint_derivative_injective x d n S gamma q)
    (hz.trans (map_zero _).symm))

theorem actualRetainedMetricTensor_quadratic_smooth :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ContMDiff (𝓡 4).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 4) (retainedOriginalComplementOpen x d S.completion gamma) =>
        actualRetainedMetricTensor x d n S gamma z.proj z.2 z.2) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (smoothMetricQuadratic_contMDiff S.metricData.metric).comp
    ((actualRetainedOriginalPoint_smooth x d n S gamma).contMDiff_tangentMap
      (m := ∞) (by simp))

/-- An index provides only a genuine point of its piece, used to totalize
the off-image inverse.  There is no nonempty-piece premise. -/
def ActualMetricPieceIndex : Type :=
  outgoingComplementOpen x d ⊕
    (incomingComplementOpen ⊕ retainedOriginalComplementOpen x d S.completion gamma)

def actualMetricPieceOpen :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ActualMetricPieceIndex x d n S gamma →
    TopologicalSpace.Opens (ActualTwoCapComplement x d S.completion) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact fun
  | .inl a => ⟨(outgoingPieceDiffeomorph x d S.completion a).target,
      (outgoingPieceDiffeomorph x d S.completion a).open_target⟩
  | .inr (.inl a) => ⟨(incomingPieceDiffeomorph x d S.completion a).target,
      (incomingPieceDiffeomorph x d S.completion a).open_target⟩
  | .inr (.inr a) => ⟨(retainedPieceDiffeomorph x d S.completion gamma a).target,
      (retainedPieceDiffeomorph x d S.completion gamma a).open_target⟩

theorem actualMetricPieceOpen_cover :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀ (hgamma : 0 < gamma)
    (p : ActualTwoCapComplement x d S.completion),
    ∃ i : ActualMetricPieceIndex x d n S gamma, p ∈ actualMetricPieceOpen x d n S gamma i := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hgamma p
  have hp : p ∈ range (outgoingComplementInclusion x d S.completion) ∪
      range (incomingComplementInclusion x d S.completion) ∪
        range (retainedOriginalComplementInclusion x d S.completion gamma) := by
    rw [complement_shrunk_three_piece_cover x d S.completion gamma hgamma]
    exact mem_univ p
  rcases hp with ((⟨a,ha⟩ | ⟨a,ha⟩) | ⟨a,ha⟩)
  · refine ⟨.inl a,?_⟩
    change p ∈ (outgoingPieceDiffeomorph x d S.completion a).target
    rw [outgoingPieceDiffeomorph_target]
    exact ⟨a,ha⟩
  · refine ⟨.inr (.inl a),?_⟩
    change p ∈ (incomingPieceDiffeomorph x d S.completion a).target
    rw [incomingPieceDiffeomorph_target]
    exact ⟨a,ha⟩
  · refine ⟨.inr (.inr a),?_⟩
    change p ∈ (retainedPieceDiffeomorph x d S.completion gamma a).target
    rw [retainedPieceDiffeomorph_target]
    exact ⟨a,ha⟩

variable
  (gOut : ∀ q : outgoingComplementOpen x d,
    TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ)
  (gIn : ∀ q : incomingComplementOpen,
    TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ)

def actualMetricPieceTensor :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ActualMetricPieceIndex x d n S gamma →
    ∀ p : ActualTwoCapComplement x d S.completion,
      TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) p →L[ℝ] ℝ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact fun
  | .inl a => partialInverseMetric (𝓡 4) (outgoingPieceDiffeomorph x d S.completion a) gOut
  | .inr (.inl a) => partialInverseMetric (𝓡 4) (incomingPieceDiffeomorph x d S.completion a) gIn
  | .inr (.inr a) => partialInverseMetric (𝓡 4)
      (retainedPieceDiffeomorph x d S.completion gamma a) (actualRetainedMetricTensor x d n S gamma)

theorem actualMetricPieceTensor_symmetric :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀ (ho : ∀ q, ∀ a b, gOut q a b = gOut q b a)
    (hi : ∀ q, ∀ a b, gIn q a b = gIn q b a)
    (i : ActualMetricPieceIndex x d n S gamma)
    (p : ActualTwoCapComplement x d S.completion) (a b : TangentSpace (𝓡 4) p),
    actualMetricPieceTensor x d n S gamma gOut gIn i p a b =
      actualMetricPieceTensor x d n S gamma gOut gIn i p b a := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro ho hi i p a b
  rcases i with i | i | i
  · exact partialInverseMetric_symmetric (𝓡 4) _ gOut ho p a b
  · exact partialInverseMetric_symmetric (𝓡 4) _ gIn hi p a b
  · exact partialInverseMetric_symmetric (𝓡 4) _ _
      (actualRetainedMetricTensor_symmetric x d n S gamma) p a b

theorem actualMetricPieceTensor_positive :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀ (ho : ∀ q, ∀ a, a ≠ 0 → 0 < gOut q a a)
    (hi : ∀ q, ∀ a, a ≠ 0 → 0 < gIn q a a)
    (i : ActualMetricPieceIndex x d n S gamma)
    (p : ActualTwoCapComplement x d S.completion)
    (hp : p ∈ actualMetricPieceOpen x d n S gamma i)
    (a : TangentSpace (𝓡 4) p) (ha : a ≠ 0),
    0 < actualMetricPieceTensor x d n S gamma gOut gIn i p a a := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro ho hi i p hp a ha
  rcases i with i | i | i
  · exact partialInverseMetric_positive (𝓡 4) _ gOut ho p hp a ha
  · exact partialInverseMetric_positive (𝓡 4) _ gIn hi p hp a ha
  · exact partialInverseMetric_positive (𝓡 4) _ _
      (actualRetainedMetricTensor_positive x d n S gamma) p hp a ha

theorem actualMetricPieceTensor_quadratic_smoothOn :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀ (ho : ContMDiff (𝓡 4).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 4) (outgoingComplementOpen x d) => gOut z.proj z.2 z.2))
    (hi : ContMDiff (𝓡 4).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 4) incomingComplementOpen => gIn z.proj z.2 z.2))
    (i : ActualMetricPieceIndex x d n S gamma),
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 4) (ActualTwoCapComplement x d S.completion) =>
        actualMetricPieceTensor x d n S gamma gOut gIn i z.proj z.2 z.2)
      {z | z.proj ∈ actualMetricPieceOpen x d n S gamma i} := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro ho hi i
  rcases i with i | i | i
  · exact partialInverseMetric_quadratic_smoothOn (𝓡 4) _ gOut ho
  · exact partialInverseMetric_quadratic_smoothOn (𝓡 4) _ gIn hi
  · exact partialInverseMetric_quadratic_smoothOn (𝓡 4) _ _
      (actualRetainedMetricTensor_quadratic_smooth x d n S gamma)

theorem actualOutgoingInverseMetric_anchor_independent :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀ (a b : outgoingComplementOpen x d)
    (p : ActualTwoCapComplement x d S.completion)
    (hp : p ∈ range (outgoingComplementInclusion x d S.completion)),
    partialInverseMetric (𝓡 4) (outgoingPieceDiffeomorph x d S.completion a) gOut p =
      partialInverseMetric (𝓡 4) (outgoingPieceDiffeomorph x d S.completion b) gOut p := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro a b p hp
  apply partialInverseMetric_eq_of_same_map (𝓡 4)
    (outgoingPieceDiffeomorph x d S.completion a) (outgoingPieceDiffeomorph x d S.completion b)
    (outgoingPieceDiffeomorph_mem_source x d S.completion a)
    (outgoingPieceDiffeomorph_mem_source x d S.completion b)
  · intro q
    rw [outgoingPieceDiffeomorph_apply,outgoingPieceDiffeomorph_apply]
  · rwa [outgoingPieceDiffeomorph_target]
  · rwa [outgoingPieceDiffeomorph_target]

theorem actualIncomingInverseMetric_anchor_independent :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀ (a b : incomingComplementOpen)
    (p : ActualTwoCapComplement x d S.completion)
    (hp : p ∈ range (incomingComplementInclusion x d S.completion)),
    partialInverseMetric (𝓡 4) (incomingPieceDiffeomorph x d S.completion a) gIn p =
      partialInverseMetric (𝓡 4) (incomingPieceDiffeomorph x d S.completion b) gIn p := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro a b p hp
  apply partialInverseMetric_eq_of_same_map (𝓡 4)
    (incomingPieceDiffeomorph x d S.completion a) (incomingPieceDiffeomorph x d S.completion b)
    (incomingPieceDiffeomorph_mem_source x d S.completion a)
    (incomingPieceDiffeomorph_mem_source x d S.completion b)
  · intro q
    rw [incomingPieceDiffeomorph_apply,incomingPieceDiffeomorph_apply]
  · rwa [incomingPieceDiffeomorph_target]
  · rwa [incomingPieceDiffeomorph_target]

theorem actualRetainedInverseMetric_anchor_independent :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀ (a b : retainedOriginalComplementOpen x d S.completion gamma)
    (p : ActualTwoCapComplement x d S.completion)
    (hp : p ∈ range (retainedOriginalComplementInclusion x d S.completion gamma)),
    partialInverseMetric (𝓡 4) (retainedPieceDiffeomorph x d S.completion gamma a)
        (actualRetainedMetricTensor x d n S gamma) p =
      partialInverseMetric (𝓡 4) (retainedPieceDiffeomorph x d S.completion gamma b)
        (actualRetainedMetricTensor x d n S gamma) p := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro a b p hp
  apply partialInverseMetric_eq_of_same_map (𝓡 4)
    (retainedPieceDiffeomorph x d S.completion gamma a)
    (retainedPieceDiffeomorph x d S.completion gamma b)
    (retainedPieceDiffeomorph_mem_source x d S.completion gamma a)
    (retainedPieceDiffeomorph_mem_source x d S.completion gamma b)
  · intro q
    rw [retainedPieceDiffeomorph_apply,retainedPieceDiffeomorph_apply]
  · rwa [retainedPieceDiffeomorph_target]
  · rwa [retainedPieceDiffeomorph_target]

/-- The two cap images cannot meet in the actual quotient. -/
theorem actualMetricPieceOpen_outgoing_incoming_disjoint :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀ (a : outgoingComplementOpen x d) (b : incomingComplementOpen),
    Disjoint (actualMetricPieceOpen x d n S gamma (.inl a) :
      Set (ActualTwoCapComplement x d S.completion))
      (actualMetricPieceOpen x d n S gamma (.inr (.inl b))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro a b
  apply Set.disjoint_left.mpr
  intro p hp hp'
  change p ∈ (outgoingPieceDiffeomorph x d S.completion a).target at hp
  change p ∈ (incomingPieceDiffeomorph x d S.completion b).target at hp'
  rw [outgoingPieceDiffeomorph_target] at hp
  rw [incomingPieceDiffeomorph_target] at hp'
  obtain ⟨q,hq⟩ := hp
  obtain ⟨r,hr⟩ := hp'
  have he := leftInclusion_injective (actualTwoCapOverlap x d S.completion)
    (congrArg Subtype.val (hq.trans hr.symm))
  cases he

/-- Actual derivatives of the quotient inclusions are invertible. -/
theorem actualOutgoingInclusion_derivative :
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀ (q : outgoingComplementOpen x d),
    (mfderiv (𝓡 4) (𝓡 4) (outgoingComplementInclusion x d S.completion) q).IsInvertible := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro q
  let e := outgoingPieceDiffeomorph x d S.completion q
  have he : (e : outgoingComplementOpen x d → ActualTwoCapComplement x d S.completion) =
      outgoingComplementInclusion x d S.completion :=
    funext (outgoingPieceDiffeomorph_apply x d S.completion q)
  rw [←he]
  exact ⟨(e.isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞
    (outgoingPieceDiffeomorph_mem_source x d S.completion q q)).mfderivToContinuousLinearEquiv (by simp),rfl⟩

#print axioms actualRetainedOriginalPoint_derivative_injective
#print axioms actualRetainedMetricTensor_quadratic_smooth
#print axioms actualMetricPieceOpen_cover
#print axioms actualOutgoingInverseMetric_anchor_independent
#print axioms actualIncomingInverseMetric_anchor_independent
#print axioms actualRetainedInverseMetric_anchor_independent
#print axioms actualMetricPieceOpen_outgoing_incoming_disjoint
#print axioms actualOutgoingInclusion_derivative
end KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
