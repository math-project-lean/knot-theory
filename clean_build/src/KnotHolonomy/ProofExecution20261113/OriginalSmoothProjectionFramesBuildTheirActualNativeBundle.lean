import KnotHolonomy.ProofExecution20261113.OriginalSmoothCoulombProjectionHasItsNativeQuaternionicFrames
import KnotHolonomy.ProofExecution20261113.NativeSU2BundleFromSameFundamentalCocycle

noncomputable section
open Set Filter Matrix Manifold Bundle TopologicalSpace
open scoped _root_.Topology ContDiff BigOperators Manifold Bundle InnerProductSpace Matrix Matrix.Norms.L2Operator
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 600000

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothProjectionFramesBuildTheirActualNativeBundle

universe u v

open KnotHolonomy.FullContracts20261013.ASDSectors (NativeSU2Bundle SU2Model)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection
  (AmbientMatrix FrameColumn ActualCocycle actualWeight actualColumn localProjection)
open OriginalAmbientCoulombProjectionHasItsSmoothComparison (quaternionicConj)
open OriginalSmoothCoulombProjectionHasItsNativeQuaternionicFrames
  (NativeProjectionFrame actualNormalizedProjectedFrame)

abbrev AmbientFiber (I : Type u) := EuclideanSpace ℂ (I × Fin 2)

def frameEmbed {I : Type u} [Fintype I] (F : FrameColumn I) : SU2Model →ₗ[ℂ] AmbientFiber I :=
  Matrix.toEuclideanLin F

def frameRead {I : Type u} [Fintype I] [DecidableEq I] (F : FrameColumn I) : AmbientFiber I →ₗ[ℂ] SU2Model :=
  Matrix.toEuclideanLin Fᴴ

def ambientRead {I : Type u} [Fintype I] [DecidableEq I] (P : AmbientMatrix I) :
    AmbientFiber I →ₗ[ℂ] AmbientFiber I :=
  Matrix.toEuclideanLin P

def NativeRealizationOfProjectionFrames {I : Type u} [Fintype I] [DecidableEq I]
    {J : Type v} (Ω : Opens E4) (O : J → Set E4) (P : E4 → AmbientMatrix I)
    (F : J → E4 → FrameColumn I) (h : J → J → E4 → SU2)
    (indexAt : Ω → J) (N : NativeSU2Bundle.{0} Ω) : Prop :=
  ∃ (Zℝ : VectorBundleCore ℝ Ω SU2Model J) (Zℂ : VectorBundleCore ℂ Ω SU2Model J),
    Zℝ.baseSet = (fun i => Subtype.val ⁻¹' O i) ∧ Zℂ.baseSet = Zℝ.baseSet ∧
    Zℝ.indexAt = indexAt ∧ Zℂ.indexAt = indexAt ∧
    (∀ i j (x : Ω) v, Zℂ.coordChange i j x v =
      Matrix.toEuclideanLin (h j i x : Matrix2) v) ∧
    (∀ i j x, Zℝ.coordChange i j x = (Zℂ.coordChange i j x).restrictScalars ℝ) ∧
    Zℝ.toFiberBundleCore = Zℂ.toFiberBundleCore ∧ Zℝ.IsContMDiff (𝓡 4) ∞ ∧
    N.Fiber = Zℝ.Fiber ∧ HEq N.totalTopology Zℝ.toTopologicalSpace ∧
    HEq N.fiberBundle Zℝ.fiberBundle ∧
    HEq N.realVectorBundle Zℝ.vectorBundle ∧ HEq N.complexVectorBundle Zℂ.vectorBundle ∧
    (∀ x : Ω, HEq (N.normedFiber x) (inferInstance : NormedAddCommGroup SU2Model)) ∧
    (∀ x : Ω, HEq (N.hermitianFiber x) (inferInstance : InnerProductSpace ℂ SU2Model)) ∧
    (∀ x : Ω, ∃ L : SU2Model →ₗᵢ[ℂ] AmbientFiber I,
      Set.range L = {z | ambientRead (P x) z = z} ∧
      (∀ v, L v = frameEmbed (F (indexAt x) x) v) ∧
      ∀ i, (x : E4) ∈ O i → ∀ v,
        L (Zℂ.coordChange i (indexAt x) x v) = frameEmbed (F i x) v) ∧
    ∃ Δ : SU2Model [⋀^Fin 2]→L[ℂ] ℂ,
      (∀ v w : SU2Model, Δ ![v,w] = v 0 * w 1 - v 1 * w 0) ∧
      Δ ≠ 0 ∧ (∀ x : Ω, HEq (N.determinant x) Δ) ∧
      ∀ i j (x : Ω), (x : E4) ∈ O i → (x : E4) ∈ O j → ∀ v w : SU2Model,
        Δ ![Zℂ.coordChange i j x v, Zℂ.coordChange i j x w] = Δ ![v,w]

def ExpectedActualFrameEmbeddingIsItsOriginalHermitianIsometry : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (P : AmbientMatrix I) (F : FrameColumn I),
    NativeProjectionFrame P F →
    ∃ L : SU2Model →ₗᵢ[ℂ] AmbientFiber I, ∀ v, L v = frameEmbed F v

def ExpectedActualFrameReadsItsOwnProjectionImageWithBothInverses : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (P : AmbientMatrix I) (F : FrameColumn I),
    NativeProjectionFrame P F →
    (∀ v, frameRead F (frameEmbed F v) = v) ∧
    (∀ z, frameEmbed F (frameRead F z) = ambientRead P z) ∧
    Set.range (frameEmbed F) = {z | ambientRead P z = z}

def ExpectedActualFrameSwitchHasItsExactOriginalCoordinateOrientation : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (P : AmbientMatrix I) (F G : FrameColumn I)
    (h : SU2),
    NativeProjectionFrame P F → NativeProjectionFrame P G → (h : Matrix2) = Gᴴ * F →
    (∀ v, frameRead G (frameEmbed F v) = Matrix.toEuclideanLin (h : Matrix2) v) ∧
    (∀ v, frameEmbed G (Matrix.toEuclideanLin (h : Matrix2) v) = frameEmbed F v)

def ExpectedActualFrameReadsPreserveTheSameTwoVectorsGram : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (P : AmbientMatrix I) (F : FrameColumn I),
    NativeProjectionFrame P F →
    ∀ (z w : AmbientFiber I), ambientRead P z = z → ambientRead P w = w →
      inner ℂ (frameRead F z) (frameRead F w) = inner ℂ z w

def ExpectedActualProjectionAtlasHasItsOwnCoverIndex : Prop :=
  ∀ (J : Type v) (Ω : Opens E4) (O : J → Set E4),
    (↑Ω : Set E4) ⊆ ⋃ i, O i →
    ∃ indexAt : Ω → J, ∀ x : Ω, (x : E4) ∈ O (indexAt x)

def ExpectedActualOpenRestrictionOfSmoothOverlapHasItsManifoldEntries : Prop :=
  ∀ (Ω : Opens E4) (O : Set E4) (h : E4 → Matrix2),
    ContDiffOn ℝ ∞ h O →
    ∀ i j : Fin 2, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun x : Ω => h x i j) (Subtype.val ⁻¹' O)

def ExpectedActualProjectionFramesProduceTheSameSmoothCocycleEntries : Prop :=
  ∀ (I : Type u) (J : Type v) [Fintype I] [DecidableEq I]
    (Ω : Opens E4) (O : J → Set E4) (P : E4 → AmbientMatrix I) (F : J → E4 → FrameColumn I),
    (∀ i, ContDiffOn ℝ ∞ (F i) (O i)) →
    (∀ i x, x ∈ O i → NativeProjectionFrame (P x) (F i x)) →
    ∃ h : J → J → E4 → SU2, ActualCocycle O h ∧
      (∀ i j x, x ∈ O i → x ∈ O j → (h i j x : Matrix2) = (F i x)ᴴ * F j x) ∧
      ∀ i j a b, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
        (fun x : Ω => (h i j x : Matrix2) a b) (Subtype.val ⁻¹' (O i ∩ O j))

def ExpectedActualFrameDeterminantUsesTheSameTwoCoordinates : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (P : AmbientMatrix I) (F G : FrameColumn I)
    (h : SU2) (z w : AmbientFiber I),
    NativeProjectionFrame P F → NativeProjectionFrame P G → (h : Matrix2) = Gᴴ * F →
    ambientRead P z = z → ambientRead P w = w →
    (frameRead F z) 0 * (frameRead F w) 1 - (frameRead F z) 1 * (frameRead F w) 0 =
    (frameRead G z) 0 * (frameRead G w) 1 - (frameRead G z) 1 * (frameRead G w) 0

def ExpectedActualSmoothProjectionCocycleBuildsItsOwnNativeBundle : Prop :=
  ∀ (I : Type u) (J : Type v) [Fintype I] [DecidableEq I]
    (Ω : Opens E4) (O : J → Set E4) (P : E4 → AmbientMatrix I)
    (F : J → E4 → FrameColumn I) (h : J → J → E4 → SU2) (indexAt : Ω → J),
    (∀ i, IsOpen (O i)) → (∀ x : Ω, (x : E4) ∈ O (indexAt x)) →
    (∀ i x, x ∈ O i → NativeProjectionFrame (P x) (F i x)) →
    ActualCocycle O h →
    (∀ i j x, x ∈ O i → x ∈ O j → (h i j x : Matrix2) = (F i x)ᴴ * F j x) →
    (∀ i j, ContDiffOn ℝ ∞ (fun x => (h i j x : Matrix2)) (O i ∩ O j)) →
    ∃ N : NativeSU2Bundle.{0} Ω, NativeRealizationOfProjectionFrames Ω O P F h indexAt N

def ExpectedActualSmoothProjectionFramesGiveTheirOwnNativeBundle : Prop :=
  ∀ (I : Type u) (J : Type v) [Fintype I] [DecidableEq I]
    (Ω : Opens E4) (O : J → Set E4) (P : E4 → AmbientMatrix I) (F : J → E4 → FrameColumn I),
    (↑Ω : Set E4) ⊆ ⋃ i, O i → (∀ i, IsOpen (O i) ∧ ContDiffOn ℝ ∞ (F i) (O i)) →
    (∀ i x, x ∈ O i → NativeProjectionFrame (P x) (F i x)) →
    ∃ (h : J → J → E4 → SU2) (indexAt : Ω → J) (N : NativeSU2Bundle.{0} Ω),
      ActualCocycle O h ∧ (∀ x : Ω, (x : E4) ∈ O (indexAt x)) ∧
      (∀ i j x, x ∈ O i → x ∈ O j → (h i j x : Matrix2) = (F i x)ᴴ * F j x) ∧
      NativeRealizationOfProjectionFrames Ω O P F h indexAt N

def ExpectedActualProjectionDeckTransportUsesTheSameFiberCoordinates : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (P Q B : AmbientMatrix I)
    (F G : FrameColumn I) (k : SU2),
    NativeProjectionFrame P F → NativeProjectionFrame Q G → Bᴴ * B = 1 → B * Bᴴ = 1 →
    Q = B * P * Bᴴ → (k : Matrix2) = Gᴴ * (B * F) →
    (∀ v, frameEmbed G (Matrix.toEuclideanLin (k : Matrix2) v) = ambientRead B (frameEmbed F v)) ∧
    (∀ z, ambientRead P z = z →
      frameRead G (ambientRead B z) = Matrix.toEuclideanLin (k : Matrix2) (frameRead F z))

def ExpectedActualCompactSmoothProjectionGivesItsOwnNativeBundleNearTheSameSet : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (K U : Set E4) (O : I → Set E4)
    (P Q : E4 → AmbientMatrix I) (η : I → E4 → ℝ) (h : I → I → E4 → SU2),
    IsCompact K → IsOpen U → K ⊆ U → K ⊆ ⋃ i, O i →
    ContDiffOn ℝ ∞ Q U →
    (∀ x ∈ U, (Q x)ᴴ = Q x ∧ Q x * Q x = Q x ∧ quaternionicConj (Q x) = Q x) →
    (∀ x ∈ K, (∑ i, (actualWeight η i x)^2 = 1) ∧ ‖Q x - P x‖ < 1) →
    (∀ i x, x ∈ K → x ∈ O i → P x = localProjection η h i x) →
    ∃ (n : ℕ) (x₀ : Fin n → K) (i₀ : Fin n → I) (W : Fin n → Set E4) (Ω : Opens E4),
      let F := fun i x => actualNormalizedProjectedFrame (Q x) (actualColumn η h (i₀ i) (x₀ i))
      (↑Ω : Set E4) = ⋃ i, W i ∧ K ⊆ (↑Ω : Set E4) ∧ (↑Ω : Set E4) ⊆ U ∧
      (∀ i, (x₀ i : E4) ∈ W i ∧ (x₀ i : E4) ∈ O (i₀ i) ∧ IsOpen (W i) ∧
        ContDiffOn ℝ ∞ (F i) (W i) ∧ ∀ x ∈ W i, NativeProjectionFrame (Q x) (F i x)) ∧
      ∃ (h' : Fin n → Fin n → E4 → SU2) (indexAt : Ω → Fin n) (N : NativeSU2Bundle.{0} Ω),
        NativeRealizationOfProjectionFrames Ω W Q F h' indexAt N

open OriginalSmoothCoulombProjectionHasItsNativeQuaternionicFrames
  (the_actual_projection_frames_give_their_smooth_triple_cocycle
   the_actual_compact_projection_has_its_finite_native_seed_windows)
open NativeSU2BundleFromSameFundamentalCocycle (same_fundamental_cocycle_builds_native_SU2_bundle)

/-! ### The ambient frame and its two inverse operations -/

private theorem matrix_action_mul {m n l : Type*} [Fintype n] [DecidableEq n]
    [Fintype l] [DecidableEq l] (A : Matrix m n ℂ) (B : Matrix n l ℂ)
    (v : EuclideanSpace ℂ l) :
    Matrix.toEuclideanLin (A * B) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) :=
  congrArg (fun L : EuclideanSpace ℂ l →ₗ[ℂ] EuclideanSpace ℂ m => L v)
    (Matrix.toLpLin_mul_same (p := 2) A B)

private theorem matrix_action_one {n : Type*} [Fintype n] [DecidableEq n]
    (v : EuclideanSpace ℂ n) : Matrix.toEuclideanLin (1 : Matrix n n ℂ) v = v := by
  change Matrix.toLpLin 2 2 (1 : Matrix n n ℂ) v = v
  simp only [Matrix.toLpLin_one, LinearMap.id_apply]

private theorem projection_frame_fixed {I : Type u} [Fintype I] [DecidableEq I]
    {P : AmbientMatrix I} {F : FrameColumn I} (hF : NativeProjectionFrame P F) :
    P * F = F := by
  rw [← hF.2.1, Matrix.mul_assoc, hF.1, Matrix.mul_one]

theorem the_actual_frame_reads_its_own_projection_image_with_both_inverses :
    ExpectedActualFrameReadsItsOwnProjectionImageWithBothInverses.{u} := by
  intro I _ _ P F hF
  have hLeft (v : SU2Model) : frameRead F (frameEmbed F v) = v := by
    change Matrix.toEuclideanLin Fᴴ (Matrix.toEuclideanLin F v) = v
    rw [← matrix_action_mul, hF.1, matrix_action_one]
  have hRight (z : AmbientFiber I) : frameEmbed F (frameRead F z) = ambientRead P z := by
    change Matrix.toEuclideanLin F (Matrix.toEuclideanLin Fᴴ z) = Matrix.toEuclideanLin P z
    rw [← matrix_action_mul, hF.2.1]
  refine ⟨hLeft, hRight, ?_⟩
  ext z
  constructor
  · rintro ⟨v, rfl⟩
    change ambientRead P (frameEmbed F v) = frameEmbed F v
    rw [← hRight, hLeft]
  · intro hz
    exact ⟨frameRead F z, (hRight z).trans hz⟩

theorem the_actual_frame_embedding_is_its_original_hermitian_isometry :
    ExpectedActualFrameEmbeddingIsItsOriginalHermitianIsometry.{u} := by
  intro I _ _ P F hF
  have hLeft := (the_actual_frame_reads_its_own_projection_image_with_both_inverses I P F hF).1
  have hInner (v w : SU2Model) :
      inner ℂ (frameEmbed F v) (frameEmbed F w) = inner ℂ v w := by
    calc
      _ = inner ℂ v (frameRead F (frameEmbed F w)) := by
        unfold frameRead frameEmbed
        rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      _ = _ := by rw [hLeft]
  exact ⟨(frameEmbed F).isometryOfInner hInner, fun _ => rfl⟩

theorem the_actual_frame_switch_has_its_exact_original_coordinate_orientation :
    ExpectedActualFrameSwitchHasItsExactOriginalCoordinateOrientation.{u} := by
  intro I _ _ P F G h hF hG hh
  refine ⟨?_, ?_⟩
  · intro v
    change Matrix.toEuclideanLin Gᴴ (Matrix.toEuclideanLin F v) = _
    rw [hh, matrix_action_mul]
  · intro v
    change Matrix.toEuclideanLin G (Matrix.toEuclideanLin (h : Matrix2) v) =
      Matrix.toEuclideanLin F v
    rw [hh, ← matrix_action_mul, ← Matrix.mul_assoc, hG.2.1, projection_frame_fixed hF]

theorem the_actual_frame_reads_preserve_the_same_two_vectors_gram :
    ExpectedActualFrameReadsPreserveTheSameTwoVectorsGram.{u} := by
  intro I _ _ P F hF z w hz hw
  obtain ⟨L, hL⟩ := the_actual_frame_embedding_is_its_original_hermitian_isometry I P F hF
  have hRight := (the_actual_frame_reads_its_own_projection_image_with_both_inverses I P F hF).2.1
  have h := L.inner_map_map (frameRead F z) (frameRead F w)
  simpa only [hL, hRight, hz, hw] using h.symm

/-! ### Coefficients of the actual changes of frame -/

theorem the_actual_projection_atlas_has_its_own_cover_index :
    ExpectedActualProjectionAtlasHasItsOwnCoverIndex.{v} := by
  intro J Ω O hCover
  have hMem (x : Ω) : ∃ i, (x : E4) ∈ O i :=
    Set.mem_iUnion.mp (hCover x.property)
  exact ⟨fun x => (hMem x).choose, fun x => (hMem x).choose_spec⟩

theorem the_actual_open_restriction_of_smooth_overlap_has_its_manifold_entries :
    ExpectedActualOpenRestrictionOfSmoothOverlapHasItsManifoldEntries := by
  intro Ω O h hs i j
  let entry : Matrix2 →ₗ[ℝ] ℂ :=
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : ContDiffOn ℝ ∞ (fun x => h x i j) O :=
    entry.toContinuousLinearMap.contDiff.comp_contDiffOn hs
  have hSub : ContMDiff (𝓡 4) (𝓡 4) ∞ (Subtype.val : Ω → E4) := contMDiff_subtype_val
  exact hf.contMDiffOn.comp hSub.contMDiffOn (fun _ hx => hx)

theorem the_actual_projection_frames_produce_the_same_smooth_cocycle_entries :
    ExpectedActualProjectionFramesProduceTheSameSmoothCocycleEntries.{u,v} := by
  intro I J _ _ Ω O P F hSmooth hFrame
  obtain ⟨h, hCocycle, hDiff, hValue⟩ :=
    the_actual_projection_frames_give_their_smooth_triple_cocycle I J O P F hSmooth hFrame
  exact ⟨h, hCocycle, hValue, fun i j =>
    the_actual_open_restriction_of_smooth_overlap_has_its_manifold_entries Ω (O i ∩ O j)
      (fun x => (h i j x : Matrix2)) (hDiff i j)⟩

private theorem su2_coordinate_det (h : SU2) (v w : SU2Model) :
    (Matrix.toEuclideanLin (h : Matrix2) v) 0 * (Matrix.toEuclideanLin (h : Matrix2) w) 1 -
        (Matrix.toEuclideanLin (h : Matrix2) v) 1 * (Matrix.toEuclideanLin (h : Matrix2) w) 0 =
      v 0 * w 1 - v 1 * w 0 := by
  let A : Matrix2 := h
  have hDet : A.det = 1 := h.property.2
  calc
    _ = A.det * (v 0 * w 1 - v 1 * w 0) := by
      change (A.mulVec v.ofLp) 0 * (A.mulVec w.ofLp) 1 -
        (A.mulVec v.ofLp) 1 * (A.mulVec w.ofLp) 0 =
        A.det * (v.ofLp 0 * w.ofLp 1 - v.ofLp 1 * w.ofLp 0)
      simp only [Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    _ = _ := by rw [hDet, one_mul]

theorem the_actual_frame_determinant_uses_the_same_two_coordinates :
    ExpectedActualFrameDeterminantUsesTheSameTwoCoordinates.{u} := by
  intro I _ _ P F G h z w hF hG hValue hz hw
  have hRight := (the_actual_frame_reads_its_own_projection_image_with_both_inverses I P F hF).2.1
  have hSwitch :=
    (the_actual_frame_switch_has_its_exact_original_coordinate_orientation I P F G h hF hG hValue).1
  have hRead (x : AmbientFiber I) (hx : ambientRead P x = x) :
      frameRead G x = Matrix.toEuclideanLin (h : Matrix2) (frameRead F x) := by
    simpa only [hRight, hx] using hSwitch (frameRead F x)
  rw [hRead z hz, hRead w hw, su2_coordinate_det]


/-! ### The same real and complex bundle cores on the open subset -/

theorem the_actual_smooth_projection_cocycle_builds_its_own_native_bundle :
    ExpectedActualSmoothProjectionCocycleBuildsItsOwnNativeBundle.{u,v} := by
  intro I J _ _ Ω O P F h indexAt hOpen hIndex hFrame hCocycle hValue hSmooth
  let U : J → Set Ω := fun i => Subtype.val ⁻¹' O i
  let g : J → J → Ω → Matrix2 := fun i j x => h i j x
  have hU (i : J) : IsOpen (U i) := (hOpen i).preimage continuous_subtype_val
  have hIdentity (i : J) (x : Ω) (hx : x ∈ U i) : g i i x = 1 :=
    congrArg (fun a : SU2 => (a : Matrix2)) (hCocycle.1 i x hx)
  have hCompose (i j k : J) (x : Ω) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
      g i j x * g j k x = g i k x :=
    congrArg (fun a : SU2 => (a : Matrix2)) (hCocycle.2 i j k x hi hj hk)
  have hEntries (i j : J) (a b : Fin 2) : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun x : Ω => g i j x a b) (U i ∩ U j) := by
    simpa only [U, Set.preimage_inter] using
      the_actual_open_restriction_of_smooth_overlap_has_its_manifold_entries Ω
        (O i ∩ O j) (fun x => (h i j x : Matrix2)) (hSmooth i j) a b
  have hSpecial (i j : J) (x : Ω) (_hi : x ∈ U i) (_hj : x ∈ U j) :
      g i j x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := (h i j x).property
  obtain ⟨Zℝ, Zℂ, hBaseℝ, hBaseℂ, hIndexℝ, hIndexℂ, hCoordℂ, hCoordℝ, hCore, hSmoothCore,
    Δ, hΔValue, hΔNe, _hΔNorm, hΔPreserve, N, hFiber, hTopology, hBundle, hBundleℝ, hBundleℂ,
    hNorm, hHermitian, _hNormℝ, hDet⟩ :=
    same_fundamental_cocycle_builds_native_SU2_bundle Ω J U indexAt g
      hU hIndex hIdentity hCompose hEntries hSpecial
  have hCoord (i j : J) (x : Ω) (z : SU2Model) :
      Zℂ.coordChange i j x z = Matrix.toEuclideanLin (h j i x : Matrix2) z :=
    congrArg (fun A : SU2Model →L[ℂ] SU2Model => A z) (hCoordℂ i j x)
  refine ⟨N, Zℝ, Zℂ, hBaseℝ, hBaseℂ.trans hBaseℝ.symm, hIndexℝ, hIndexℂ,
    hCoord, hCoordℝ, hCore, hSmoothCore, hFiber, hTopology, hBundle, hBundleℝ, hBundleℂ,
    hNorm, hHermitian, ?_, Δ, hΔValue, hΔNe, hDet, ?_⟩
  · intro x
    have hx := hIndex x
    have hAt := hFrame (indexAt x) x hx
    obtain ⟨L, hL⟩ :=
      the_actual_frame_embedding_is_its_original_hermitian_isometry I (P x) (F (indexAt x) x) hAt
    have hRange : Set.range L = {z | ambientRead (P x) z = z} := by
      rw [show (L : SU2Model → AmbientFiber I) = frameEmbed (F (indexAt x) x) from funext hL]
      exact (the_actual_frame_reads_its_own_projection_image_with_both_inverses
        I (P x) (F (indexAt x) x) hAt).2.2
    refine ⟨L, hRange, hL, ?_⟩
    intro i hi z
    rw [hL, hCoord]
    exact (the_actual_frame_switch_has_its_exact_original_coordinate_orientation
      I (P x) (F i x) (F (indexAt x) x) (h (indexAt x) i x)
      (hFrame i x hi) hAt (hValue (indexAt x) i x hx hi)).2 z
  · intro i j x hi hj z w
    exact (hΔPreserve i j x hi hj z w).2

theorem the_actual_smooth_projection_frames_give_their_own_native_bundle :
    ExpectedActualSmoothProjectionFramesGiveTheirOwnNativeBundle.{u,v} := by
  intro I J _ _ Ω O P F hCover hOpen hFrame
  obtain ⟨indexAt, hIndex⟩ := the_actual_projection_atlas_has_its_own_cover_index J Ω O hCover
  obtain ⟨h, hCocycle, hSmooth, hValue⟩ :=
    the_actual_projection_frames_give_their_smooth_triple_cocycle
      I J O P F (fun i => (hOpen i).2) hFrame
  obtain ⟨N, hN⟩ :=
    the_actual_smooth_projection_cocycle_builds_its_own_native_bundle
      I J Ω O P F h indexAt (fun i => (hOpen i).1) hIndex hFrame hCocycle hValue hSmooth
  exact ⟨h, indexAt, N, hCocycle, hIndex, hValue, hN⟩

/-! ### Deck coordinates and the compact-window consumer -/

theorem the_actual_projection_deck_transport_uses_the_same_fiber_coordinates :
    ExpectedActualProjectionDeckTransportUsesTheSameFiberCoordinates.{u} := by
  intro I _ _ P Q B F G k hF hG hB _hB' hQ hk
  have hFixed : Q * (B * F) = B * F := by
    rw [hQ]
    calc
      _ = B * (P * ((Bᴴ * B) * F)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hB, Matrix.one_mul, projection_frame_fixed hF]
  have hEmbed (v : SU2Model) :
      frameEmbed G (Matrix.toEuclideanLin (k : Matrix2) v) = ambientRead B (frameEmbed F v) := by
    change Matrix.toEuclideanLin G (Matrix.toEuclideanLin (k : Matrix2) v) =
      Matrix.toEuclideanLin B (Matrix.toEuclideanLin F v)
    rw [hk, ← matrix_action_mul, ← Matrix.mul_assoc, hG.2.1, hFixed, matrix_action_mul]
  refine ⟨hEmbed, ?_⟩
  intro z hz
  let v := frameRead F z
  have hRight := (the_actual_frame_reads_its_own_projection_image_with_both_inverses I P F hF).2.1
  have hLeft := (the_actual_frame_reads_its_own_projection_image_with_both_inverses I Q G hG).1
  have hv : frameEmbed F v = z := (hRight z).trans hz
  calc
    _ = frameRead G (ambientRead B (frameEmbed F v)) :=
      congrArg (fun x => frameRead G (ambientRead B x)) hv.symm
    _ = frameRead G (frameEmbed G (Matrix.toEuclideanLin (k : Matrix2) v)) :=
      congrArg (frameRead G) (hEmbed v).symm
    _ = _ := hLeft _

theorem the_actual_compact_smooth_projection_gives_its_own_native_bundle_near_the_same_set :
    ExpectedActualCompactSmoothProjectionGivesItsOwnNativeBundleNearTheSameSet.{u} := by
  intro I _ _ K U O P Q η h hK hU hKU hKO hQ hProj hNear hLocal
  obtain ⟨n, x₀, i₀, W, hCover, hWindows⟩ :=
    the_actual_compact_projection_has_its_finite_native_seed_windows I K U O P Q η h
      hK hU hKU hKO hQ hProj hNear hLocal
  let Ω : Opens E4 := ⟨⋃ i, W i, isOpen_iUnion (fun i => (hWindows i).2.2.1)⟩
  let F : Fin n → E4 → FrameColumn I :=
    fun i x => actualNormalizedProjectedFrame (Q x) (actualColumn η h (i₀ i) (x₀ i))
  have hSubset : (↑Ω : Set E4) ⊆ U :=
    iUnion_subset (fun i => (hWindows i).2.2.2.1)
  have hOpen (i : Fin n) : IsOpen (W i) ∧ ContDiffOn ℝ ∞ (F i) (W i) :=
    ⟨(hWindows i).2.2.1, (hWindows i).2.2.2.2.1⟩
  have hFrame (i : Fin n) (x : E4) (hx : x ∈ W i) : NativeProjectionFrame (Q x) (F i x) :=
    (hWindows i).2.2.2.2.2 x hx
  obtain ⟨g, indexAt, N, _, _, _, hN⟩ :=
    the_actual_smooth_projection_frames_give_their_own_native_bundle I (Fin n) Ω W Q F
      (fun _ hx => hx) hOpen hFrame
  refine ⟨n, x₀, i₀, W, Ω, rfl, hCover, hSubset, ?_, g, indexAt, N, hN⟩
  intro i
  exact ⟨(hWindows i).1, (hWindows i).2.1, (hOpen i).1, (hOpen i).2, hFrame i⟩

end KnotHolonomy.ProofExecution20261113.OriginalSmoothProjectionFramesBuildTheirActualNativeBundle
