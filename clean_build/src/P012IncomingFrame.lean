import P012IncomingReplay.SourceActualIncomingPhysicalSeam001
import P012IncomingReplay.SourceActualTwoCapEndFrameDeck
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingNativeDeckIsotropy001

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function Manifold
open scoped ContDiff Manifold Matrix.Norms.Elementwise
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.P012IncomingFrame
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint EndpointIndexContracts ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCollarIdentification
open SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualIncomingAttachment001 SourceActualIncomingNativeCapGauge001
open SourceActualIncomingAttachmentSmooth001 SourceActualTwoCapAdjointParallelGauge
open SourceActualIncomingRadialProjection001 SourceActualIncomingBoundaryNative001 SourceActualIncomingBallNative001 SourceActualTwoCapComplement
open SourceActualIncomingNativeBoundaryLift001 SourceActualIncomingCapAdjoint001 SourceActualIncomingBoundaryGauge001
open SourceActualIncomingPhysicalSeam001 SourceActualTwoCapEndFrame
open SourceActualTwoCapEndFrameDeck SourceActualTwoCapEndFrameSmooth SourceActualTwoCapFrameConnection
open SourceActualIncomingNativeDeckIsotropy001 SourceActualIncomingNativeDeck001
open ASDNormalConventions
open KnotHolonomy.Analysis.SU2AngularConnection

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
abbrev IncomingPuncturedCollarParameters := Complement unknotRepresentative × capAttachmentTimeOpen x d
local instance : Fact (Module.finrank ℝ KnotHolonomy.Dots.SharedGeometry.E4 = 3 + 1) := ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩
local notation "Ip" => (𝓡 3).prod 𝓘(ℝ,ℝ)
local notation "P" => IncomingPuncturedCollarParameters x d

theorem incomingWholePuncturedCapPosting_smooth :
    ContMDiff Ip (𝓡 4) ∞ (incomingAttachmentComplementPoint x d) := by
  apply (ContMDiff.subtypeVal_comp_iff incomingComplementOpen _).mp
  apply (ContMDiff.subtypeVal_comp_iff incomingCapBall _).mp
  have h1 : ContMDiff Ip (𝓡 3) ∞ (fun p : P => p.1) := contMDiff_fst
  have h2 : ContMDiff Ip 𝓘(ℝ,ℝ) ∞ (fun p : P => p.2) := contMDiff_snd
  have hp : ContMDiff Ip (𝓡 4) ∞ (fun p : P => (p.1.val : KnotHolonomy.Dots.SharedGeometry.E4)) :=
    (contMDiff_coe_sphere.comp (contMDiff_subtype_val (U := complementOpen unknotRepresentative))).comp h1
  have ht : ContMDiff Ip 𝓘(ℝ,ℝ) ∞ (fun p : P => p.2.val) :=
    (contMDiff_subtype_val (U := capAttachmentTimeOpen x d)).comp h2
  have hh : ContMDiff Ip 𝓘(ℝ,ℝ) ∞
      (fun p : P => p.2.val * (2 * capAttachmentWidth x d)⁻¹) :=
    ht.mul contMDiff_const
  have hl : ContMDiff Ip 𝓘(ℝ,ℝ) ∞
      (fun p : P => 1 - p.2.val / (2 * capAttachmentWidth x d)) := by
    simpa only [div_eq_mul_inv] using ((contMDiff_const (c := (1 : ℝ))).sub hh)
  have hs := hl.smul hp
  have he : (fun p : P => (incomingAttachmentComplementPoint x d p).val.val) =
      ((fun p : P => 1 - p.2.val / (2 * capAttachmentWidth x d)) •
        fun p : P => (p.1.val : KnotHolonomy.Dots.SharedGeometry.E4)) := by
    funext p
    change (incomingAttachmentComplementPoint x d p).val.val =
      (1 - p.2.val / (2 * capAttachmentWidth x d)) • (p.1.val : KnotHolonomy.Dots.SharedGeometry.E4)
    exact incomingComplementCollarPoint_value _ _ p
  change ContMDiff Ip (𝓡 4) ∞ (fun p : P => (incomingAttachmentComplementPoint x d p).val.val)
  rw [he]
  exact hs

private theorem originalIncomingNativeCapProjection_attachment (c : capAttachmentTimeOpen x d) (n : ℕ)
    (p : KnotHolonomy.Family.KnotComplement.Complement unknotRepresentative) :
    actualIncomingNativeCapProjection n (incomingAttachmentComplementPoint x d (p,c)) =
      incomingAttachmentComplementPoint x d (incomingNativeBoundaryMap n p,c) := by
  let b := capAttachmentWidth x d
  let l := 1 - c.val / (2*b)
  have hl : 0 < l := lt_trans (by norm_num)
    (incomingRadiusClock b (capAttachmentWidth_pos x d) c).property.1
  have ha (q : KnotHolonomy.Family.KnotComplement.Complement unknotRepresentative) : (incomingAttachmentComplementPoint x d (q,c)).val.val =
      l • (q.val : KnotHolonomy.Dots.SharedGeometry.E4) := incomingComplementCollarPoint_value b (capAttachmentWidth_pos x d) (q,c)
  apply Subtype.ext
  apply Subtype.ext
  calc
    _ = incomingNativeCover n ((incomingAttachmentComplementPoint x d (p,c)).val.val) :=
      actualIncomingNativeCapProjection_value n _
    _ = incomingNativeCover n (l • (p.val : KnotHolonomy.Dots.SharedGeometry.E4)) := congrArg (incomingNativeCover n) (ha p)
    _ = l • incomingNativeCover n (p.val : KnotHolonomy.Dots.SharedGeometry.E4) := incomingNativeCover_nonneg_smul n l hl.le _
    _ = l • ((incomingNativeBoundaryMap n p).val : KnotHolonomy.Dots.SharedGeometry.E4) :=
      congrArg (fun v : KnotHolonomy.Dots.SharedGeometry.E4 => l • v) (incomingNativeBoundaryMap_value n p).symm
    _ = _ := (ha (incomingNativeBoundaryMap n p)).symm


variable (n : ℕ) (G : Completion.Geometry d.disk)

/-- The true downstairs overlap posting before attaching the proof that it
lies off the original surface. -/
theorem incomingWholePuncturedRetainedPosting_value (p : P) :
    actualIncomingOverlap x d G
      ((actualIncomingNativeCapProjection n (incomingAttachmentComplementPoint x d p)).val) =
      incomingAttachmentOriginalPoint x d G ((incomingNativeBoundaryMap n p.1).val,p.2) := by
  rw [originalIncomingNativeCapProjection_attachment, incomingAttachmentComplementPoint_readback]
  exact actualIncomingOverlap_on x d G ((incomingNativeBoundaryMap n p.1).val,p.2)

def incomingWholePuncturedRetainedPosting (p : P) : ASDGeometry.Complement G :=
  ⟨(actualIncomingOverlap x d G
      ((actualIncomingNativeCapProjection n (incomingAttachmentComplementPoint x d p)).val)).val, by
    rw [incomingWholePuncturedRetainedPosting_value x d n G p]
    exact fun h => (incomingNativeBoundaryMap n p.1).property
      ((actualEndDiffeomorph_divisor_iff G false
        ((incomingNativeBoundaryMap n p.1).val,capAttachmentShift x d p.2)).mp h)⟩

theorem incomingWholePuncturedRetainedPosting_mem (p : P) :
    (incomingWholePuncturedRetainedPosting x d n G p).val ∈ actualEndOpen G false := by
  change (actualIncomingOverlap x d G
    ((actualIncomingNativeCapProjection n (incomingAttachmentComplementPoint x d p)).val)).val ∈ _
  rw [incomingWholePuncturedRetainedPosting_value x d n G p]
  exact (actualEndDiffeomorph G false
    ((incomingNativeBoundaryMap n p.1).val,capAttachmentShift x d p.2)).property

theorem incomingWholePuncturedRetainedPosting_smooth :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff Ip (𝓡 4) ∞ (incomingWholePuncturedRetainedPosting x d n G) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have h1 : ContMDiff Ip (𝓡 3) ∞ (fun p : P => p.1) := contMDiff_fst
  have h2 : ContMDiff Ip 𝓘(ℝ,ℝ) ∞ (fun p : P => p.2) := contMDiff_snd
  have hγ : ContMDiff Ip (𝓡 3) ∞ (fun p : P => (incomingNativeBoundaryMap n p.1).val) :=
    (contMDiff_subtype_val (U := complementOpen unknotRepresentative)).comp
      ((incomingNativeBoundaryMap_smooth n).comp h1)
  have hp : ContMDiff Ip SphereTimeModel ∞
      (fun p : P => ((incomingNativeBoundaryMap n p.1).val,p.2)) := hγ.prodMk h2
  have hv := (contMDiff_subtype_val (U := capAttachmentOriginalPiece x d G)).comp
    ((incomingAttachmentOriginalPoint_smooth x d G).comp hp)
  apply (ContMDiff.subtypeVal_comp_iff G.complementOpen _).mp
  have he : (fun p => (incomingWholePuncturedRetainedPosting x d n G p).val) =
      fun p => (incomingAttachmentOriginalPoint x d G ((incomingNativeBoundaryMap n p.1).val,p.2)).val :=
    funext (fun p => congrArg Subtype.val (incomingWholePuncturedRetainedPosting_value x d n G p))
  simpa only [Function.comp_def, he] using hv

theorem incomingWholePuncturedRetainedPosting_endBoundary (a : physicalEndOpen G false) (p : P) :
    endBoundary G false a (incomingWholePuncturedRetainedPosting x d n G p) =
      incomingNativeBoundaryMap n p.1 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let q := incomingWholePuncturedRetainedPosting x d n G p
  let e := actualEndDiffeomorph G false
  let y := ((incomingNativeBoundaryMap n p.1).val, capAttachmentShift x d p.2)
  have hq := incomingWholePuncturedRetainedPosting_mem x d n G p
  have hParam : endParameter G false a q = y := by
    apply e.injective
    apply Subtype.ext
    exact (endParameter_base G false a q hq).trans
      (congrArg Subtype.val (incomingWholePuncturedRetainedPosting_value x d n G p))
  apply Subtype.ext
  rw [endBoundary_eq G false a q hq]
  exact congrArg Prod.fst hParam

theorem incomingWholePuncturedRetainedPosting_actualLift (a : physicalEndOpen G false) (p : P) :
    actualIncomingBoundaryProjection n
      (actualIncomingNativeCapBoundaryLift n (incomingAttachmentComplementPoint x d p)) =
      endBoundary G false a (incomingWholePuncturedRetainedPosting x d n G p) := by
  rw [actualIncomingNativeCapBoundaryLift_projection, actualIncomingNativeCapProjection_radial,
    incomingRadialProjection_attachment, incomingWholePuncturedRetainedPosting_endBoundary]

universe u
variable {n} (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (theta : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (hAb : AbelianBoundary S)

/-- Genuine original incoming cap gauge on the entire punctured overlap:
the equation uses the literal raw connection and physical retained tangent
in every product direction, not a free caller-supplied matching. -/
theorem incomingWholePuncturedRetainedPosting_gauge_parallel (a : physicalEndOpen S.completion false)
    (p : P) (v : TangentSpace Ip p) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let W := incomingWholePuncturedRetainedPosting x d n S.completion
    let Q := incomingAttachmentComplementPoint x d
    let g := fun q => (actualIncomingNativeCapGauge S hS theta hR hAb q : Matrix (Fin 2) (Fin 2) ℂ)
    let B := endBoundary S.completion false a
    mvfderiv Ip (g ∘ Q) p v +
      (S.boundary false).val (B (W p))
        (mfderiv (𝓡 4) (𝓡 3) B (W p) (mfderiv Ip (𝓡 4) W p v)) * g (Q p) = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro W Q g B
  let F := fun q : incomingComplementOpen =>
    incomingRadialProjection (actualIncomingNativeCapProjection n q)
  have hQ := (incomingWholePuncturedCapPosting_smooth x d p).mdifferentiableAt (by simp)
  have hW := (incomingWholePuncturedRetainedPosting_smooth x d n S.completion p).mdifferentiableAt (by simp)
  have hF := ((incomingRadialProjection_smooth.comp
    (actualIncomingNativeCapProjection_smooth n)) (Q p)).mdifferentiableAt (by simp)
  have hB := (endBoundary_contMDiffAt S.completion false a (W p)
    (incomingWholePuncturedRetainedPosting_mem x d n S.completion p)).mdifferentiableAt (by simp)
  have hg := ((actualIncomingNativeCapGauge_matrix_smooth S hS theta hR hAb)
    (Q p)).mdifferentiableAt (by simp)
  have he : F ∘ Q = B ∘ W := by
    funext y
    change incomingRadialProjection (actualIncomingNativeCapProjection n
      (incomingAttachmentComplementPoint x d y)) = endBoundary S.completion false a
        (incomingWholePuncturedRetainedPosting x d n S.completion y)
    rw [actualIncomingNativeCapProjection_radial, incomingRadialProjection_attachment,
      incomingWholePuncturedRetainedPosting_endBoundary]
  have hd : mfderiv (𝓡 4) (𝓡 3) F (Q p) (mfderiv Ip (𝓡 4) Q p v) =
      mfderiv (𝓡 4) (𝓡 3) B (W p) (mfderiv Ip (𝓡 4) W p v) := by
    calc
      _ = mfderiv Ip (𝓡 3) (F ∘ Q) p v := (mfderiv_comp_apply_of_eq p hF hQ rfl v).symm
      _ = mfderiv Ip (𝓡 3) (B ∘ W) p v :=
        congrArg (fun f : P → Complement unknotRepresentative => mfderiv Ip (𝓡 3) f p v) he
      _ = _ := mfderiv_comp_apply_of_eq p hB hW rfl v
  have hp := actualIncomingNativeCapGauge_parallel S hS theta hR hAb (Q p)
    (mfderiv Ip (𝓡 4) Q p v)
  change mvfderiv (𝓡 4) g (Q p) (mfderiv Ip (𝓡 4) Q p v) +
    (S.boundary false).val (F (Q p)) (mfderiv (𝓡 4) (𝓡 3) F (Q p)
      (mfderiv Ip (𝓡 4) Q p v)) * g (Q p) = 0 at hp
  have hb : F (Q p) = B (W p) := congrFun he p
  have hval := congrArg
    (fun y : Complement unknotRepresentative => (S.boundary false).val y
      (mfderiv (𝓡 4) (𝓡 3) B (W p) (mfderiv Ip (𝓡 4) W p v))) hb
  rw [hd] at hp
  rw [mvfderiv_comp_apply_of_eq p hg hQ rfl v, ← hval]
  exact hp


/-- One physical frame on the whole original punctured incoming product collar.
    The target is the retained original bundle fibre at the actual overlap posting. -/
def frame (p : P) : AdjointModel ≃ₗᵢ[ℝ]
    Fiber S.bundle (incomingWholePuncturedRetainedPosting x d n S.completion p) :=
  (actualModelGaugeIsometry
    (actualIncomingNativeCapGauge S hS theta hR hAb (incomingAttachmentComplementPoint x d p))).trans
    (actualEndAdjointFrame S.bundle false
      (incomingWholePuncturedRetainedPosting x d n S.completion p)
      (incomingWholePuncturedRetainedPosting_mem x d n S.completion p)).symm

/-- The smooth chart representative of that actual physical frame. -/
def frameOperator (p : P) : AdjointModel →L[ℝ] AdjointModel :=
  actualModelGaugeOperator
    (actualIncomingNativeCapGauge S hS theta hR hAb (incomingAttachmentComplementPoint x d p))

/-- The true inverse representative; no independent inverse is selected. -/
def inverseOperator (p : P) : AdjointModel →L[ℝ] AdjointModel :=
  actualModelGaugeOperator
    ((actualIncomingNativeCapGauge S hS theta hR hAb (incomingAttachmentComplementPoint x d p))⁻¹)

theorem frame_readback (p : P) (A : AdjointModel) :
    actualEndAdjointFrame S.bundle false
      (incomingWholePuncturedRetainedPosting x d n S.completion p)
      (incomingWholePuncturedRetainedPosting_mem x d n S.completion p)
      (frame x d S hS theta hR hAb p A) = frameOperator x d S hS theta hR hAb p A :=
  LinearIsometryEquiv.apply_symm_apply _ _

theorem frame_norm (p : P) (A : AdjointModel) :
    ‖frame x d S hS theta hR hAb p A‖ = ‖A‖ :=
  (frame x d S hS theta hR hAb p).norm_map A

theorem inverse_readback (p : P)
    (A : Fiber S.bundle (incomingWholePuncturedRetainedPosting x d n S.completion p)) :
    (frame x d S hS theta hR hAb p).symm A =
      inverseOperator x d S hS theta hR hAb p
        (actualEndAdjointFrame S.bundle false
          (incomingWholePuncturedRetainedPosting x d n S.completion p)
          (incomingWholePuncturedRetainedPosting_mem x d n S.completion p) A) := by
  apply (frame x d S hS theta hR hAb p).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  change A = (actualEndAdjointFrame S.bundle false
      (incomingWholePuncturedRetainedPosting x d n S.completion p)
      (incomingWholePuncturedRetainedPosting_mem x d n S.completion p)).symm
    (actualModelGaugeOperator
      (actualIncomingNativeCapGauge S hS theta hR hAb (incomingAttachmentComplementPoint x d p))
      (actualModelGaugeOperator
        ((actualIncomingNativeCapGauge S hS theta hR hAb (incomingAttachmentComplementPoint x d p))⁻¹)
        (actualEndAdjointFrame S.bundle false
          (incomingWholePuncturedRetainedPosting x d n S.completion p)
          (incomingWholePuncturedRetainedPosting_mem x d n S.completion p) A)))
  rw [actualModelGaugeOperator_right_inverse, LinearIsometryEquiv.symm_apply_apply]

theorem frameOperator_smooth :
    ContMDiff Ip 𝓘(ℝ,AdjointModel →L[ℝ] AdjointModel) ∞
      (frameOperator x d S hS theta hR hAb) :=
  (actualIncomingNativeCapGauge_operator_smooth S hS theta hR hAb).comp
    (incomingWholePuncturedCapPosting_smooth x d)

theorem inverseOperator_smooth :
    ContMDiff Ip 𝓘(ℝ,AdjointModel →L[ℝ] AdjointModel) ∞
      (inverseOperator x d S hS theta hR hAb) :=
  (actualIncomingNativeCapGauge_inverse_operator_smooth S hS theta hR hAb).comp
    (incomingWholePuncturedCapPosting_smooth x d)

/-- Every product tangent, including the clock direction, obeys the original
    pulled-back reference equation. Its coefficient is the fixed S.boundary. -/
theorem frame_all_tangent_slots (a : physicalEndOpen S.completion false)
    (p : P) (v : TangentSpace Ip p) (A : AdjointModel) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let W := incomingWholePuncturedRetainedPosting x d n S.completion
    let b := endBoundary S.completion false a
    let u := mfderiv (𝓡 4) (𝓡 3) b (W p) (mfderiv Ip (𝓡 4) W p v)
    let B : su2 := ⟨(S.boundary false).val (b (W p)) u, (S.boundary false).property.1 (b (W p)) u⟩
    mvfderiv Ip (fun q => frameOperator x d S hS theta hR hAb q A) p v +
      actualEndModelCoefficient B (frameOperator x d S hS theta hR hAb p A) = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro W b u B
  let g := fun q : P =>
    actualIncomingNativeCapGauge S hS theta hR hAb (incomingAttachmentComplementPoint x d q)
  have hg : MDifferentiableAt Ip 𝓘(ℝ,Matrix (Fin 2) (Fin 2) ℂ)
      (fun q => (g q : Matrix (Fin 2) (Fin 2) ℂ)) p :=
    (((actualIncomingNativeCapGauge_matrix_smooth S hS theta hR hAb).comp
      (incomingWholePuncturedCapPosting_smooth x d)) p).mdifferentiableAt (by simp)
  exact actualModelGauge_parallel Ip g hg B v
    (incomingWholePuncturedRetainedPosting_gauge_parallel x d S hS theta hR hAb a p v) A

/-- Exact radial constancy in the physical end frame: the pre-existing clock
    and collar are preserved. -/
theorem frameOperator_clock (p : Complement unknotRepresentative)
    (t₀ t₁ : capAttachmentTimeOpen x d) :
    frameOperator x d S hS theta hR hAb (p,t₀) =
      frameOperator x d S hS theta hR hAb (p,t₁) := by
  unfold frameOperator
  congr 1
  rw [actualIncomingNativeCapGauge_boundary, actualIncomingNativeCapGauge_boundary,
    incomingRadialProjection_attachment, incomingRadialProjection_attachment]

/-- The original boundary-cover point extracted from the actual native cap
    point, retaining its original physical clock. -/
def originalLift (n : ℕ) (p : P) : ActualIncomingCollarCover x d n :=
  (actualIncomingNativeCapBoundaryLift n (incomingAttachmentComplementPoint x d p),p.2)

theorem originalLift_projection (p : P) :
    actualIncomingBoundaryProjection n (originalLift x d n p).1 =
      incomingNativeBoundaryMap n p.1 := by
  change actualIncomingBoundaryProjection n
    (actualIncomingNativeCapBoundaryLift n (incomingAttachmentComplementPoint x d p)) = _
  rw [actualIncomingNativeCapBoundaryLift_projection, actualIncomingNativeCapProjection_radial,
    incomingRadialProjection_attachment]

theorem originalLift_posting (p : P) :
    actualIncomingCollarOriginalPoint x d n S.completion (originalLift x d n p) =
      incomingWholePuncturedRetainedPosting x d n S.completion p := by
  apply Subtype.ext
  change _ = (actualIncomingOverlap x d S.completion
    (actualIncomingNativeCapProjection n (incomingAttachmentComplementPoint x d p)).val).val
  rw [incomingWholePuncturedRetainedPosting_value, actualIncomingCollarOriginalPoint_value,
    originalLift_projection]
  rfl

/-- Literal comparison with the source physical isometry; the equality of
    underlying points is used for dependent fibre transport. -/
theorem frame_eq_original_physical (p : P) (A : AdjointModel) :
    frame x d S hS theta hR hAb p A =
      originalLift_posting x d S p ▸
        actualIncomingPhysicalIsometry x d n S hS theta hR hAb (originalLift x d n p) A := by
  apply (actualEndAdjointFrame S.bundle false
    (incomingWholePuncturedRetainedPosting x d n S.completion p)
    (incomingWholePuncturedRetainedPosting_mem x d n S.completion p)).injective
  rw [frame_readback]
  have hc := actualEndAdjointFrame_transport S.bundle false
    (actualIncomingCollarOriginalPoint_end x d n S.completion (originalLift x d n p))
    (incomingWholePuncturedRetainedPosting_mem x d n S.completion p)
    (originalLift_posting x d S p)
    (actualIncomingPhysicalIsometry x d n S hS theta hR hAb (originalLift x d n p) A)
  rw [hc, actualIncomingPhysicalIsometry_readback]
  rfl

theorem originalLift_capPoint (p : P) :
    actualIncomingCollarCapPoint x d n (originalLift x d n p) =
      (actualIncomingNativeCapProjection n (incomingAttachmentComplementPoint x d p)).val := by
  rw [originalIncomingNativeCapProjection_attachment, incomingAttachmentComplementPoint_readback]
  change incomingAttachmentCapPoint x d
    ((actualIncomingBoundaryProjection n (originalLift x d n p).1).val,p.2) = _
  rw [originalLift_projection]

/-- The same cap-to-retained overlap arrow in the fixed compact two-cap base. -/
theorem cap_retained_same_physical_point (p : P) :
    SourceOpenCollarGluing.leftInclusion
      (SourceActualTwoCapGluing001.actualTwoCapOverlap x d S.completion)
      (.inr (actualIncomingNativeCapProjection n (incomingAttachmentComplementPoint x d p)).val) =
    SourceOpenCollarGluing.rightInclusion
      (SourceActualTwoCapGluing001.actualTwoCapOverlap x d S.completion)
      (incomingAttachmentOriginalPoint x d S.completion
        ((incomingNativeBoundaryMap n p.1).val,p.2)) := by
  have h := actualIncomingCollar_twoCap_identification x d n S.completion (originalLift x d n p)
  rw [originalLift_capPoint] at h
  simpa only [actualIncomingCollarParameter, originalLift,
    actualIncomingNativeCapBoundaryLift_projection, actualIncomingNativeCapProjection_radial,
    incomingRadialProjection_attachment] using h

/-- Native coordinates of the actual physical frame in any supported original
    chart. This is the coordinate representative used by the through-axis PDE. -/
theorem original_chart_readback (s : Completion.Surface d.disk) (p : P)
    (z : ActualOriginalOffAxis S.bundle (S.atlas.charts s))
    (he : incomingWholePuncturedRetainedPosting x d n S.completion p =
      coverPoint n (S.atlas.charts s).chart z) (A : AdjointModel) :
    actualEndToOriginalModelField S.bundle (S.atlas.charts s) false z.val
      (frameOperator x d S hS theta hR hAb p A) =
    (S.atlas.charts s).fiberIsometry z (he ▸ frame x d S hS theta hR hAb p A) := by
  have hz : (coverPoint n (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion false := by
    rw [← he]
    exact incomingWholePuncturedRetainedPosting_mem x d n S.completion p
  have hc := actualEndAdjointFrame_transport S.bundle false
    (incomingWholePuncturedRetainedPosting_mem x d n S.completion p) hz he
    (frame x d S hS theta hR hAb p A)
  rw [frame_readback] at hc
  rw [← hc]
  exact actualEndToOriginalModelField_physical S.bundle (S.atlas.charts s) false z hz _

/-- The original signed normal-deck rotation, leaving the selected physical clock fixed. -/
def deck (n : ℕ) (k : ℤ) (p : P) : P :=
  (actualIncomingBoundaryRotation (deckCircle n k) p.1,p.2)

theorem capPosting_deck (k : ℤ) (p : P) :
    incomingAttachmentComplementPoint x d (deck x d n k p) =
      actualIncomingNativeCapRotation (deckCircle n k) (incomingAttachmentComplementPoint x d p) := by
  apply Subtype.ext
  apply Subtype.ext
  have hp := incomingComplementCollarPoint_value (capAttachmentWidth x d)
    (capAttachmentWidth_pos x d) p
  change (incomingAttachmentComplementPoint x d p).val.val = _ at hp
  rw [actualIncomingNativeCapRotation_value, hp, actualIncomingNormalRotation_smul]
  change (incomingAttachmentComplementPoint x d (deck x d n k p)).val.val = _
  rw [← actualIncomingBoundaryRotation_value]
  exact incomingComplementCollarPoint_value (capAttachmentWidth x d)
    (capAttachmentWidth_pos x d) (deck x d n k p)

theorem deck_posting (hn : 0 < n) (k : ℤ) (p : P) :
    incomingWholePuncturedRetainedPosting x d n S.completion (deck x d n k p) =
      incomingWholePuncturedRetainedPosting x d n S.completion p := by
  apply Subtype.ext
  change (actualIncomingOverlap x d S.completion
    (actualIncomingNativeCapProjection n (incomingAttachmentComplementPoint x d (deck x d n k p))).val).val = _
  rw [capPosting_deck, actualIncomingNativeCapRotation_projection n hn]
  rfl

theorem frameOperator_signed_deck (hPos : PositiveNormalConvention S)
    (s : Completion.Surface d.disk) (k : ℤ) (p : P) (A : AdjointModel) :
    frameOperator x d S hS theta hR hAb (deck x d n k p) ((S.atlas.charts s).isotropy k A) =
      frameOperator x d S hS theta hR hAb p A := by
  unfold frameOperator
  rw [capPosting_deck]
  exact actualIncomingNativeCapGauge_original_isotropy S hS theta hAb hR hPos s k _ A

/-- Signed finite positive action in the same original physical fibre. The only
    transport is the proved equality of the two original posted base points. -/
theorem frame_signed_deck (hPos : PositiveNormalConvention S)
    (s : Completion.Surface d.disk) (k : ℤ) (p : P) (A : AdjointModel) :
    deck_posting x d S (S.atlas.charts s).positive_order k p ▸
      frame x d S hS theta hR hAb (deck x d n k p) ((S.atlas.charts s).isotropy k A) =
    frame x d S hS theta hR hAb p A := by
  apply (actualEndAdjointFrame S.bundle false
    (incomingWholePuncturedRetainedPosting x d n S.completion p)
    (incomingWholePuncturedRetainedPosting_mem x d n S.completion p)).injective
  rw [actualEndAdjointFrame_transport S.bundle false
    (incomingWholePuncturedRetainedPosting_mem x d n S.completion (deck x d n k p))
    (incomingWholePuncturedRetainedPosting_mem x d n S.completion p)
    (deck_posting x d S (S.atlas.charts s).positive_order k p)]
  rw [frame_readback, frame_readback]
  exact frameOperator_signed_deck x d S hS theta hR hAb hPos s k p A

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.P012IncomingFrame
