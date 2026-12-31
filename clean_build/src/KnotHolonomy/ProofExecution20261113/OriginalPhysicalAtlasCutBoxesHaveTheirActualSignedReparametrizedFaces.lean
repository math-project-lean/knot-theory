import KnotHolonomy.ProofExecution20261113.OriginalProductCollarBoxesSupplyTheirActualCommonFaceRefinement

noncomputable section

open Set Filter MeasureTheory Function Manifold
open scoped Topology ContDiff BigOperators Manifold Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalAtlasCutBoxesHaveTheirActualSignedReparametrizedFaces

universe u
open OriginalPhysicalAtlasCutBoxesHaveTheirActualCommonInternalFaces
open OriginalPhysicalAtlasCutBoxesHaveTheirActualVanishingOuterFaces
open OriginalPhysicalAtlasCutBoxesSupplyTheirActualRelativeStokes
open OriginalPhysicalAtlasPartitionSuppliesItsActualRelativeBoundary

open private rank_two_outer_read_and_trace_integral ordered_line_outer_read_and_trace_integral from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalAtlasCutBoxesHaveTheirActualCommonInternalFaces

open OriginalProductCollarBoxesSupplyTheirActualCommonFaceRefinement
open private rank_two_read_and_original_face_maps line_read_and_original_face_maps from
  KnotHolonomy.ProofExecution20261113.OriginalProductCollarBoxesSupplyTheirActualCommonFaceRefinement

abbrev Plane (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev RankMatrix := Matrix (Fin 2) (Fin 2) ℂ
abbrev RegularForm := Fin 4 → Plane 4 → RankMatrix
abbrev AxisForm := Fin 2 → Plane 2 → ℂ
abbrev RelativeRankForm := RegularForm → RegularForm → Plane 4 → (Plane 4) [⋀^Fin 3]→L[ℝ] ℂ

abbrev pack {n : ℕ} : (Fin n → ℝ) ≃ᵐ Plane n := MeasurableEquiv.toLp 2 (Fin n → ℝ)

/-- The same two actual box readouts as the two chosen oriented parametrizations.
Only coordinate packing is measure preserving, not the physical rechart. -/
def SignedFaceAlignment {n : ℕ} (U : Set (Plane n)) (ψ : Plane n → Plane n)
    (D₀ D₁ : Set (Fin n → ℝ)) (f₀ f₁ : (Fin n → ℝ) → ℝ)
    (l r : Plane n → ℝ) : Prop :=
  MeasurableSet D₀ ∧
  MeasurableSet D₁ ∧
  (pack (n := n)) '' D₀ ⊆ U ∧
  ψ '' ((pack (n := n)) '' D₀) = (pack (n := n)) '' D₁ ∧
  InjOn ψ ((pack (n := n)) '' D₀) ∧
  ∃ σ α β : ℝ,
    (σ = 1 ∨ σ = -1) ∧
    (∀ z ∈ (pack (n := n)) '' D₀, 0 ≤ σ * LinearMap.det (fderiv ℝ ψ z).toLinearMap) ∧
    (α = 1 ∨ α = -1) ∧ (β = 1 ∨ β = -1) ∧ α * σ = -β ∧
    EqOn f₀ (fun z => α * l (pack z)) D₀ ∧ EqOn f₁ (fun z => β * r (pack z)) D₁

private theorem signed_face_integrals_of_alignment {n : ℕ} {U : Set (Plane n)}
    {ψ : Plane n → Plane n} {D₀ D₁ : Set (Fin n → ℝ)}
    {f₀ f₁ : (Fin n → ℝ) → ℝ} {l r : Plane n → ℝ}
    (hA : SignedFaceAlignment U ψ D₀ D₁ f₀ f₁ l r)
    (hCOV : ∀ (D : Set (Plane n)) (σ : ℝ), MeasurableSet D → D ⊆ U → InjOn ψ D →
      (σ = 1 ∨ σ = -1) → (∀ z ∈ D, 0 ≤ σ * LinearMap.det (fderiv ℝ ψ z).toLinearMap) →
      (∫ z in D, l z) = σ * (∫ y in ψ '' D, r y)) :
    (∫ z in D₀, f₀ z) = -(∫ z in D₁, f₁ z) := by
  delta SignedFaceAlignment at hA
  obtain ⟨hD₀, hD₁, hD, hImage, hInj, σ, α, β, hσ, hSign, _hα, _hβ, hOpp, h₀, h₁⟩ := hA
  let e : (Fin n → ℝ) ≃ᵐ Plane n := pack
  have hm : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin n)
  have hD₀' : MeasurableSet (e '' D₀) := e.measurableEmbedding.measurableSet_image' hD₀
  have p₀ : (∫ z in D₀, f₀ z) = α * (∫ z in e '' D₀, l z) := by
    rw [setIntegral_congr_fun hD₀ h₀, integral_const_mul, ← hm.setIntegral_image_emb e.measurableEmbedding]
  have p₁ : (∫ z in D₁, f₁ z) = β * (∫ z in e '' D₁, r z) := by
    rw [setIntegral_congr_fun hD₁ h₁, integral_const_mul, ← hm.setIntegral_image_emb e.measurableEmbedding]
  rw [p₀, p₁, hCOV (e '' D₀) σ hD₀' hD hInj hσ hSign, hImage, ← mul_assoc, hOpp, neg_mul]

private abbrev unitCoord {n : ℕ} (j : Fin n) : Plane n := EuclideanSpace.single j 1

/-- The source transition is the actual rechart on the physical face. Its smooth
collar representative is the input already used by the parent chart contract. -/
def ActualRegularRechartedFace {M : Type u} {I : Type}
    (U : I → Set (Plane 4)) (g h : I → Plane 4 → RankMatrix) (form : RelativeRankForm)
    (fromChart : I → Plane 4 → M) (rechart : I → I → Plane 4 → Plane 4) (i j : I)
    (pos₀ pos₁ : (Fin 3 → ℝ) → Plane 4) (D₀ D₁ : Set (Fin 3 → ℝ))
    (f₀ f₁ : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∃ (V : Set (Plane 4)) (q : Plane 4 → Plane 4) (A B Acommon Bcommon : RegularForm)
    (χ η : Plane 4 → ℝ),
    IsOpen V ∧ MapsTo q (U i) V ∧ ContDiffOn ℝ ∞ q (U i) ∧
    (∀ k, ContDiffOn ℝ ∞ (A k) V ∧ ContDiffOn ℝ ∞ (B k) V) ∧
    (∀ k, ContDiffOn ℝ ∞ (Acommon k) V ∧ ContDiffOn ℝ ∞ (Bcommon k) V) ∧
    ContDiffOn ℝ ∞ χ V ∧ ContDiffOn ℝ ∞ η V ∧
    let transform := fun (C : RegularForm) (k : Fin 4) (x : Plane 4) =>
      g i x * (∑ j : Fin 4, (fderiv ℝ q x (unitCoord k)) j • C j (q x)) * h i x -
        fderiv ℝ (g i) x (unitCoord k) * h i x
    let patch := fun (C D : RegularForm) k x => (1 - χ x) • C k x + χ x • D k x
    let patchSrc := fun (C D : RegularForm) k x =>
      (1 - χ (q x)) • transform C k x + χ (q x) • transform D k x
    ∃ (V₀ V₁ : Set (Plane 3)) (src dst : Plane 3 → Plane 4) (ψ : Plane 3 → Plane 3),
      IsOpen V₀ ∧ IsOpen V₁ ∧ MapsTo src V₀ (U i) ∧ MapsTo dst V₁ V ∧ MapsTo ψ V₀ V₁ ∧
      ContDiffOn ℝ ∞ src V₀ ∧ ContDiffOn ℝ ∞ dst V₁ ∧ ContDiffOn ℝ ∞ ψ V₀ ∧
      EqOn (q ∘ src) (dst ∘ ψ) V₀ ∧ EqOn (q ∘ src) (rechart i j ∘ src) V₀ ∧
      EqOn (fromChart i ∘ src) (fromChart j ∘ dst ∘ ψ) V₀ ∧
      let l := fun z : Plane 3 => η (q (src z)) *
        ((form (patchSrc A Acommon) (patchSrc B Bcommon) (src z)
          (fun k => fderiv ℝ src z (unitCoord k))).re / (8 * Real.pi ^ 2))
      let r := fun z : Plane 3 => η (dst z) *
        ((form (patch A Acommon) (patch B Bcommon) (dst z)
          (fun k => fderiv ℝ dst z (unitCoord k))).re / (8 * Real.pi ^ 2))
      EqOn src (pos₀ ∘ pack.symm) (pack '' D₀) ∧
      EqOn dst (pos₁ ∘ pack.symm) (pack '' D₁) ∧
      SignedFaceAlignment V₀ ψ D₀ D₁ f₀ f₁ l r

/-- The same ordered first line, with an actual axis transition lifting to the
same ambient rechart on this face. -/
def ActualAxisRechartedFace {M : Type u} {I : Type}
    (Oaxis : I → Set (Plane 2)) (axisEmbed : I → Plane 2 → Plane 4) (g : I → Plane 2 → Circle)
    (fromChart : I → Plane 4 → M) (rechart : I → I → Plane 4 → Plane 4) (i j : I)
    (pos₀ pos₁ : (Fin 1 → ℝ) → Plane 2) (D₀ D₁ : Set (Fin 1 → ℝ))
    (f₀ f₁ : (Fin 1 → ℝ) → ℝ) : Prop :=
  ∃ (V : Set (Plane 2)) (q : Plane 2 → Plane 2) (A B Acommon Bcommon : AxisForm)
    (χ η : Plane 2 → ℝ),
    IsOpen V ∧ MapsTo q (Oaxis i) V ∧ ContDiffOn ℝ ∞ q (Oaxis i) ∧
    (∀ k, ContDiffOn ℝ ∞ (A k) V ∧ ContDiffOn ℝ ∞ (B k) V) ∧
    (∀ k, ContDiffOn ℝ ∞ (Acommon k) V ∧ ContDiffOn ℝ ∞ (Bcommon k) V) ∧
    ContDiffOn ℝ ∞ χ V ∧ ContDiffOn ℝ ∞ η V ∧
    let transform := fun (C : AxisForm) (k : Fin 2) (x : Plane 2) =>
      (g i x : ℂ) * (∑ j : Fin 2, (fderiv ℝ q x (unitCoord k)) j • C j (q x)) * (g i x : ℂ)⁻¹ -
        fderiv ℝ (fun y => (g i y : ℂ)) x (unitCoord k) * (g i x : ℂ)⁻¹
    let patch := fun (C D : AxisForm) k x => (1 - χ x) • C k x + χ x • D k x
    let patchSrc := fun (C D : AxisForm) k x =>
      (1 - χ (q x)) • transform C k x + χ (q x) • transform D k x
    let rel := fun (A B : AxisForm) (x v : Plane 2) =>
      (Complex.I * (∑ i : Fin 2, (v i) • (A i x - B i x))).re / (2 * Real.pi)
    ∃ (V₀ V₁ : Set (Plane 1)) (src dst : Plane 1 → Plane 2) (ψ : Plane 1 → Plane 1),
      IsOpen V₀ ∧ IsOpen V₁ ∧ MapsTo src V₀ (Oaxis i) ∧ MapsTo dst V₁ V ∧ MapsTo ψ V₀ V₁ ∧
      ContDiffOn ℝ ∞ src V₀ ∧ ContDiffOn ℝ ∞ dst V₁ ∧ ContDiffOn ℝ ∞ ψ V₀ ∧
      EqOn (q ∘ src) (dst ∘ ψ) V₀ ∧
      EqOn (axisEmbed j ∘ q ∘ src) (rechart i j ∘ axisEmbed i ∘ src) V₀ ∧
      EqOn (fromChart i ∘ axisEmbed i ∘ src) (fromChart j ∘ axisEmbed j ∘ dst ∘ ψ) V₀ ∧
      let l := fun z : Plane 1 => η (q (src z)) *
        rel (patchSrc A Acommon) (patchSrc B Bcommon) (src z) (fderiv ℝ src z (unitCoord 0))
      let r := fun z : Plane 1 => η (dst z) *
        rel (patch A Acommon) (patch B Bcommon) (dst z) (fderiv ℝ dst z (unitCoord 0))
      EqOn src (pos₀ ∘ pack.symm) (pack '' D₀) ∧
      EqOn dst (pos₁ ∘ pack.symm) (pack '' D₁) ∧
      SignedFaceAlignment V₀ ψ D₀ D₁ f₀ f₁ l r

/-- Same incidence bookkeeping as B2722: only the two genuine sides of an
interior pair are supplied by local physical reparametrizations. -/
def PhysicalReparametrizedPartFaces {ι : Type} [Fintype ι] {d nParts nFaces : ℕ}
    (cells paired outside : Fin nParts → ℕ) (left right : Fin nFaces → Fin nParts)
    (part : ι → Fin nParts) (T : Fin nFaces → ℝ) (charge : ι → ℤ)
    (face : ∀ p, Fin (cells p) → Fin d → Bool → ℝ)
    (marked : ∀ p, Fin (cells p) → Fin d → Bool → Prop)
    (P : ∀ p, (Fin (cells p) × Fin d × Bool) → (Fin (cells p) × Fin d × Bool) → Prop) : Prop :=
  ∀ p, ∃ (faces : (Fin (cells p) × Fin d × Bool) ≃
      (Fin (paired p) × Bool) ⊕
      ({b : ι // part b = p} ⊕
        ({f : Fin nFaces // left f = p} ⊕
          ({f : Fin nFaces // right f = p} ⊕ Fin (outside p))))),
    (∀ j : Fin (paired p), P p (faces.symm (.inl (j, true))) (faces.symm (.inl (j, false)))) ∧
    ∀ x : Fin (cells p) × Fin d × Bool,
      match faces x with
      | .inl _ => True
      | .inr (.inl b) => (if x.2.2 then face p x.1 x.2.1 true else -face p x.1 x.2.1 false) =
        (charge b.1 : ℝ)
      | .inr (.inr (.inl f)) => (if x.2.2 then face p x.1 x.2.1 true else -face p x.1 x.2.1 false) = T f.1
      | .inr (.inr (.inr (.inl f))) => (if x.2.2 then face p x.1 x.2.1 true else -face p x.1 x.2.1 false) = -T f.1
      | .inr (.inr (.inr (.inr _))) => marked p x.1 x.2.1 x.2.2

private abbrev signedRead {X : Type} {d nParts : ℕ} {cells : Fin nParts → ℕ}
    (f : ∀ p, Fin (cells p) → Fin d → Bool → X → ℝ)
    (p : Fin nParts) (x : Fin (cells p) × Fin d × Bool) (z : X) : ℝ :=
  if x.2.2 then f p x.1 x.2.1 true z else -f p x.1 x.2.1 false z

private theorem outer_marks_of_physical_pairs {ι X : Type} [Fintype ι] [MeasurableSpace X]
    {μ : Measure X} {d nParts nFaces : ℕ} {cells paired outside : Fin nParts → ℕ}
    {left right : Fin nFaces → Fin nParts} {part : ι → Fin nParts}
    {T : Fin nFaces → ℝ} {charge : ι → ℤ}
    {face : ∀ p, Fin (cells p) → Fin d → Bool → ℝ}
    {marked : ∀ p, Fin (cells p) → Fin d → Bool → Prop}
    {domain : ∀ p, Fin (cells p) → Fin d → Bool → Set X}
    {trace : ∀ p, Fin (cells p) → Fin d → Bool → X → ℝ}
    {P : ∀ p, (Fin (cells p) × Fin d × Bool) → (Fin (cells p) × Fin d × Bool) → Prop}
    (hFaces : PhysicalReparametrizedPartFaces cells paired outside left right part T charge face marked P)
    (hRead : ∀ p c i t, face p c i t = ∫ z in domain p c i t, trace p c i t z ∂μ)
    (hPair : ∀ p x y, P p x y →
      (∫ z in domain p x.1 x.2.1 x.2.2, signedRead trace p x z ∂μ) =
        -(∫ z in domain p y.1 y.2.1 y.2.2, signedRead trace p y z ∂μ)) :
    OrientedPartFaceReadWithOuterMarks cells paired outside left right part T charge face marked := by
  intro p
  obtain ⟨faces, hShared, hOther⟩ := hFaces p
  let value (x : Fin (cells p) × Fin d × Bool) :=
    if x.2.2 then face p x.1 x.2.1 true else -face p x.1 x.2.1 false
  have hIntegral (x : Fin (cells p) × Fin d × Bool) :
      value x = ∫ z in domain p x.1 x.2.1 x.2.2, signedRead trace p x z ∂μ := by
    rcases x with ⟨c, i, t⟩
    cases t
    · change -face p c i false = ∫ z in domain p c i false, -trace p c i false z ∂μ
      rw [integral_neg, hRead p c i false]
    · exact hRead p c i true
  let internal (j : Fin (paired p)) := value (faces.symm (.inl (j, true)))
  have hOpp (j : Fin (paired p)) :
      value (faces.symm (.inl (j, true))) = -value (faces.symm (.inl (j, false))) := by
    rw [hIntegral, hIntegral]
    exact hPair p _ _ (hShared j)
  refine ⟨internal, faces, ?_⟩
  intro x
  have hOtherX := hOther x
  rcases hFace : faces x with y | (b | (l | (r | o))) <;> rw [hFace] at hOtherX
  · have hx := congrArg faces.symm hFace
    rw [faces.symm_apply_apply] at hx
    change value x = if y.2 then internal y.1 else -internal y.1
    rw [hx]
    rcases y with ⟨j, t⟩
    cases t
    · change value (faces.symm (.inl (j, false))) = -internal j
      have h := congrArg (fun v : ℝ => -v) (hOpp j)
      simpa only [internal, neg_neg] using h.symm
    · rfl
  · exact hOtherX
  · exact hOtherX
  · exact hOtherX
  · exact hOtherX

set_option linter.unusedVariables false in
def ExpectedWholeB2739 : Prop :=
  let E := EuclideanSpace ℝ (Fin 4)
  let E2 := EuclideanSpace ℝ (Fin 2)
  let A := ASDAdjoint.AdjointModel
  let V := SU2Model
  let Op := V →L[ℂ] V
  let Mat := Matrix (Fin 2) (Fin 2) ℂ
  let b := fun j : Fin 2 => (EuclideanSpace.single j (1 : ℂ) : V)
  let toOp : A → Op := ASDAdjoint.AdjointFiber.toEnd V
  let twoDet := fun (v w : V) => v 0 * w 1 - v 1 * w 0
  let SU := fun (g : Op) =>
    (∀ v w : V, inner ℂ (g v) (g w) = inner ℂ v w) ∧
    ∀ v w : V, twoDet (g v) (g w) = twoDet v w
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
    [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
    (I : Type) [Fintype I],
    ∀ (physicalCore : Set M) (physicalCover : I → Set M) (fromChart : I → E → M),
    IsCompact physicalCore → (∀ j, IsOpen (physicalCover j)) →
    physicalCore ⊆ ⋃ j, physicalCover j →
    ∀
    (K U Z F : I → Set E) (retract : I → E → E) (log : I → E → A)
    (cartan : I → A →L[ℝ] A) (χ η : I → E → ℝ)
    (overlap : I → I → Set E) (rechart : I → I → E → E)
    (changeFrame : I → I → E → A →L[ℝ] A)
    (radius ε : ℝ)
    (original : I → E → Op) (c firstLine : I → Op)
    (frame frameInv : I → I → E → Op)
    (Oaxis : I → Set E2) (axisEmbed : I → E2 → E),
    (∀ i, IsOpen (Oaxis i) ∧ MapsTo (axisEmbed i) (Oaxis i) (Z i) ∧
      ContDiffOn ℝ ∞ (axisEmbed i) (Oaxis i)) →
    (∀ i, ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (fromChart i) (U i)) →
    (∀ i x, x ∈ K i → fromChart i x ∈ physicalCore) →
    (∀ i j x, x ∈ U i → fromChart i x ∈ physicalCover j → x ∈ overlap i j) →
    (∀ i j x, x ∈ K i → x ∈ overlap i j →
      fromChart j (rechart i j x) = fromChart i x) →
    (∀ i, IsCompact (K i) ∧ IsOpen (U i) ∧ K i ⊆ U i ∧ Z i ⊆ K i ∧ F i ⊆ K i) →
    (∀ i, ContinuousOn (log i) (U i) ∧ ContDiff ℝ ∞ (retract i) ∧
      ContDiff ℝ ∞ (χ i) ∧ ContDiff ℝ ∞ (η i)) →
    (∀ i z, z ∈ Z i → retract i z = z ∧ χ i z = 1) →
    (∀ i x, x ∈ K i → χ i x ≠ 0 → retract i x ∈ Z i) →
    (∀ i x, x ∈ K i → 0 ≤ χ i x ∧ χ i x ≤ 1 ∧ 0 ≤ η i x ∧ η i x ≤ 1) →
    (∀ i x, x ∈ F i → η i x = 0) →
    (∀ i x, x ∈ K i → η i x • log i x = log i x) →
    (∀ i a, cartan i (cartan i a) = cartan i a) →
    (∀ i z, z ∈ Z i → cartan i (log i z) = log i z) →
    (∀ i j, IsOpen (overlap i j) ∧ ContDiffOn ℝ ∞ (rechart i j) (overlap i j) ∧
      ContDiffOn ℝ ∞ (changeFrame i j) (overlap i j)) →
    (∀ i j x, x ∈ K i → x ∈ overlap i j →
      rechart i j x ∈ K j ∧
      changeFrame i j x (log j (rechart i j x)) = log i x ∧
      ∀ a : A, ‖changeFrame i j x a‖ = ‖a‖) →
    (∀ i j k x, x ∈ K i → x ∈ overlap i j → fromChart i x ∈ physicalCover k →
      rechart j k (rechart i j x) = rechart i k x ∧
      (changeFrame i j x).comp (changeFrame j k (rechart i j x)) = changeFrame i k x) →
    (∀ i j z, z ∈ Z i → fromChart i z ∈ physicalCover j → rechart i j z ∈ Z j ∧
      ∀ a : A, cartan i (changeFrame i j z a) = changeFrame i j z (cartan j a)) →
    (∀ i j x, x ∈ F i → fromChart i x ∈ physicalCover j → rechart i j x ∈ F j) →
    0 < ε → ε ≤ radius / 2 → (∀ i x, x ∈ K i → ‖log i x‖ ≤ radius / 2) →
    (∀ i v, firstLine i v = EuclideanSpace.single (0 : Fin 2) (v 0)) →
    (∀ i a, cartan i a = a → Commute (firstLine i) (toOp a)) →
    (∀ i, SU (c i) ∧ Commute (firstLine i) (c i)) →
    (∀ i x, x ∈ K i → original i x = c i * NormedSpace.exp (toOp (log i x))) →
    (∀ i j x, x ∈ K i → x ∈ overlap i j →
      SU (frame i j x) ∧ frame i j x * frameInv i j x = 1 ∧
      frameInv i j x * frame i j x = 1 ∧
      SemiconjBy (frame i j x) (c j) (c i) ∧
      ∀ a, SemiconjBy (frame i j x) (toOp a) (toOp (changeFrame i j x a))) →
    ∃ (ρ : SmoothPartitionOfUnity I (𝓘(ℝ, E)) M physicalCore)
      (localSmooth smooth : I → E → A),
      ρ.IsSubordinate physicalCover ∧
      let weight := fun i j x => ρ j (fromChart i x)
      (∀ i j, ContDiffOn ℝ ∞ (weight i j) (U i) ∧
        tsupport (weight i j) ∩ U i ⊆ overlap i j) ∧
      (∀ i x, x ∈ K i → (∀ j, 0 ≤ weight i j x) ∧ (∑ j : I, weight i j x) = 1) ∧
      (∀ i j k x, x ∈ K i → x ∈ overlap i j →
        weight i k x = weight j k (rechart i j x)) ∧
      (∀ i x, x ∈ U i → fromChart i x ∈ interior physicalCore →
        (∑ j : I, fderiv ℝ (weight i j) x) = 0) ∧
      (∀ i, ContDiff ℝ ∞ (localSmooth i)) ∧
      (∀ i x, smooth i x =
        ∑ j : I, weight i j x • changeFrame i j x (localSmooth j (rechart i j x))) ∧
      (∀ i, ContDiffOn ℝ ∞ (smooth i) (U i)) ∧
      (∀ i x, x ∈ K i → ‖smooth i x - log i x‖ < ε) ∧
      let path := fun i (p : ℝ × E) => (1 - p.1) • log i p.2 + p.1 • smooth i p.2
      let H := fun i (p : ℝ × E) => c i * NormedSpace.exp (toOp (path i p))
      let smoothGauge := fun i x => c i * NormedSpace.exp (toOp (smooth i x))
      (∀ i, ContDiffOn ℝ ∞ (smoothGauge i) (U i)) ∧
      (∀ i, ContinuousOn (H i) (Icc (0 : ℝ) 1 ×ˢ K i)) ∧
      (∀ i x, x ∈ K i → H i (0, x) = original i x ∧ H i (1, x) = smoothGauge i x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i x, x ∈ K i → SU (H i (t,x)) ∧ ‖path i (t,x)‖ < radius) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i j x, x ∈ K i → x ∈ overlap i j →
        H i (t,x) = frame i j x * H j (t,rechart i j x) * frameInv i j x) ∧
      (∀ i j x, x ∈ K i → x ∈ overlap i j →
        smoothGauge i x = frame i j x * smoothGauge j (rechart i j x) * frameInv i j x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i z, z ∈ Z i →
        Commute (firstLine i) (H i (t,z)) ∧
        ∀ v : V, H i (t,z) (EuclideanSpace.single (0 : Fin 2) (v 0)) =
          EuclideanSpace.single (0 : Fin 2) ((H i (t,z)) v 0)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i x, x ∈ F i → H i (t,x) = c i) ∧
      (∀ i x, SU (smoothGauge i x)) ∧
      ∃ (matrix : Op →L[ℝ] Mat) (axisPhase : I → E2 → Circle),
        (∀ f i j, matrix f i j = f (b j) i) ∧
        matrix 1 = 1 ∧ (∀ f g : Op, matrix (f * g) = matrix f * matrix g) ∧
        let g := fun i x => matrix (smoothGauge i x)
        let h := fun i x => (g i x)ᴴ
        (∀ i, ContDiffOn ℝ ∞ (g i) (U i) ∧ ContDiffOn ℝ ∞ (h i) (U i) ∧
          ∀ x ∈ U i, g i x * h i x = 1 ∧ h i x * g i x = 1 ∧ (g i x).det = 1) ∧
        (∀ i j x, x ∈ K i → x ∈ overlap i j →
          g i x = matrix (frame i j x) * g j (rechart i j x) * matrix (frameInv i j x)) ∧
        (∀ i x, x ∈ F i → g i x = matrix (c i)) ∧
        (∀ i, ContDiffOn ℝ ∞ (fun z => (axisPhase i z : ℂ)) (Oaxis i) ∧
          (∀ z ∈ Oaxis i,
            (axisPhase i z : ℂ) = g i (axisEmbed i z) 0 0 ∧
            g i (axisEmbed i z) = Matrix.diagonal ![(axisPhase i z : ℂ), (axisPhase i z : ℂ)⁻¹]) ∧
          (∀ z ∈ Oaxis i, ∀ w : E2, fderiv ℝ (fun y => (axisPhase i y : ℂ)) z w =
            fderiv ℝ (fun y => g i (axisEmbed i y) 0 0) z w) ∧
          ∀ z ∈ Oaxis i, axisEmbed i z ∈ F i → (axisPhase i z : ℂ) = matrix (c i) 0 0) ∧
        let gauge4 := g
        let inverse4 := h
        let gauge2 := axisPhase
        ∃ form : RelativeRankForm,
        (
            let E4 := EuclideanSpace ℝ (Fin 4);
            let K := Matrix (Fin 2) (Fin 2) ℂ;
            let OneForm := Fin 4 → E4 → K;
            let b := fun i : Fin 4 => (EuclideanSpace.single i (1 : ℝ) : E4);
            let d := fun (i : Fin 4) (f : E4 → K) (x : E4) => fderiv ℝ f x (b i);
            let dc := fun (i : Fin 4) (f : E4 → ℂ) (x : E4) => fderiv ℝ f x (b i);
            let da := fun (A : OneForm) (i j : Fin 4) (x : E4) => d i (A j) x - d j (A i) x;
            let F := fun (A : OneForm) (i j : Fin 4) (x : E4) =>
              da A i j x + A i x * A j x - A j x * A i x;
            let cyc := fun (C : OneForm) (Q : Fin 4 → Fin 4 → E4 → K) (i j k : Fin 4) (x : E4) =>
              C i x * Q j k x + C j x * Q k i x + C k x * Q i j x;
            let sq := fun (A : OneForm) (i j : Fin 4) (x : E4) =>
              A i x * A j x - A j x * A i x;
            let CS := fun (A : OneForm) (i j k : Fin 4) (x : E4) =>
              Matrix.trace (cyc A (da A) i j k x + (2 / 3 : ℂ) • cyc A (sq A) i j k x);
            let a := fun (A B : OneForm) (i : Fin 4) (x : E4) => A i x - B i x;
            let Da := fun (A B : OneForm) (i j : Fin 4) (x : E4) =>
              da (a A B) i j x + B i x * a A B j x - a A B j x * B i x
                - B j x * a A B i x + a A B i x * B j x;
            let T := fun (A B : OneForm) (i j k : Fin 4) (x : E4) =>
              Matrix.trace (2 • cyc (a A B) (F B) i j k x +
                cyc (a A B) (Da A B) i j k x + (2 / 3 : ℂ) • cyc (a A B) (sq (a A B)) i j k x);
            let Q := fun (A B : OneForm) (i j : Fin 4) (x : E4) =>
              Matrix.trace (B i x * a A B j x - B j x * a A B i x);
            let dQ := fun (A B : OneForm) (i j k : Fin 4) (x : E4) =>
              dc i (Q A B j k) x - dc j (Q A B i k) x + dc k (Q A B i j) x;
            let dT := fun (A B : OneForm) (x : E4) =>
              dc 0 (T A B 1 2 3) x - dc 1 (T A B 0 2 3) x + dc 2 (T A B 0 1 3) x - dc 3 (T A B 0 1 2) x;
            let wedge := fun (A : OneForm) (x : E4) => (2 : ℂ) * Matrix.trace
              (F A 0 1 x * F A 2 3 x - F A 0 2 x * F A 1 3 x + F A 0 3 x * F A 1 2 x);
            let E3 := EuclideanSpace ℝ (Fin 3);
            let e := fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : E3);
            let normChar := fun z : ℂ => z.re / (8 * Real.pi ^ 2);
            let density := fun (A B : OneForm) (x : E4) => normChar (wedge A x - wedge B x);
              (∀ (A B : OneForm) (x : E4) (i j k : Fin 4), form A B x ![b i, b j, b k] = T A B i j k x) ∧
              ∀ (c : I) (V : Set E4) (q : E4 → E4) (A B Acommon Bcommon : OneForm) (χ η : E4 → ℝ),
                let O := U c
                let g := gauge4 c
                let h := inverse4 c
                IsOpen V → MapsTo q O V → ContDiffOn ℝ ∞ q O →
                (∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V) →
                (∀ i : Fin 4, ContDiffOn ℝ ∞ (Acommon i) V ∧ ContDiffOn ℝ ∞ (Bcommon i) V) →
                ContDiffOn ℝ ∞ χ V → ContDiffOn ℝ ∞ η V →
                let pull := fun (C : OneForm) (i : Fin 4) (x : E4) =>
                  ∑ j : Fin 4, (fderiv ℝ q x (b i)) j • C j (q x);
                let transform := fun (C : OneForm) (i : Fin 4) (x : E4) =>
                  g x * pull C i x * h x - d i g x * h x;
                let patch := fun (C D : OneForm) i x => (1 - χ x) • C i x + χ x • D i x;
                let patchSrc := fun (C D : OneForm) i x =>
                  (1 - χ (q x)) • transform C i x + χ (q x) • transform D i x;
                let A₀ := patch A Acommon;
                let B₀ := patch B Bcommon;
                let A' := patchSrc A Acommon;
                let B' := patchSrc B Bcommon;
                (∀ (C D : OneForm), patchSrc C D = transform (patch C D)) ∧
                (∀ x, χ (q x) = 1 → ∀ i, A' i x = transform Acommon i x ∧ B' i x = transform Bcommon i x) ∧
                (∀ x, χ (q x) = 0 → ∀ i, A' i x = transform A i x ∧ B' i x = transform B i x) ∧
                (∀ x ∈ O, density A' B' x = (LinearMap.det (fderiv ℝ q x).toLinearMap) * density A₀ B₀ (q x)) ∧
                (∀ x ∈ O, ∀ v : Fin 3 → E4,
                  η (q x) * normChar (form A' B' x v) =
                    η (q x) * normChar (form A₀ B₀ (q x) (fun i => fderiv ℝ q x (v i)))) ∧
                (∀ (D : Set E4) (sign : ℝ), MeasurableSet D → D ⊆ O → InjOn q D →
                  (sign = 1 ∨ sign = -1) →
                  (∀ x ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ q x).toLinearMap) →
                  (∫ x in D, η (q x) * density A' B' x) =
                    sign * (∫ y in q '' D, η y * density A₀ B₀ y)) ∧
                ∀ (U W : Set E3) (src dst : E3 → E4) (ψ : E3 → E3),
                  IsOpen U → IsOpen W → MapsTo src U O → MapsTo dst W V → MapsTo ψ U W →
                  ContDiffOn ℝ ∞ src U → ContDiffOn ℝ ∞ dst W → ContDiffOn ℝ ∞ ψ U →
                  EqOn (q ∘ src) (dst ∘ ψ) U →
                  let left := fun z : E3 => η (q (src z)) *
                    normChar (form A' B' (src z) (fun i => fderiv ℝ src z (e i)));
                  let right := fun z : E3 => η (dst z) *
                    normChar (form A₀ B₀ (dst z) (fun i => fderiv ℝ dst z (e i)));
                  (∀ z ∈ U, left z = LinearMap.det (fderiv ℝ ψ z).toLinearMap * right (ψ z)) ∧
                  ∀ (D : Set E3) (sign : ℝ), MeasurableSet D → D ⊆ U → InjOn ψ D →
                    (sign = 1 ∨ sign = -1) →
                    (∀ z ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ ψ z).toLinearMap) →
                    (∫ z in D, left z) = sign * (∫ y in ψ '' D, right y)
        ) ∧ (
            let E2 := EuclideanSpace ℝ (Fin 2)
            let OneForm := Fin 2 → E2 → ℂ
            let e := fun i : Fin 2 => (EuclideanSpace.single i (1 : ℝ) : E2)
            let d := fun (i : Fin 2) (f : E2 → ℂ) (x : E2) => fderiv ℝ f x (e i)
            let curv := fun (A : OneForm) (x : E2) => d 0 (A 1) x - d 1 (A 0) x
            let firstChern := fun z : ℂ => (Complex.I * z).re / (2 * Real.pi)
            let E1 := EuclideanSpace ℝ (Fin 1)
            let b := fun i : Fin 1 => (EuclideanSpace.single i (1 : ℝ) : E1)
            let density := fun (A B : OneForm) (x : E2) => firstChern (curv A x - curv B x)
            let rel := fun (A B : OneForm) (x : E2) (v : E2) =>
              firstChern (∑ i : Fin 2, (v i) • (A i x - B i x))
            ∀ (c : I) (V : Set E2) (q : E2 → E2) (A B Acommon Bcommon : OneForm) (χ η : E2 → ℝ),
              let O := Oaxis c
              let g := gauge2 c
              IsOpen V → MapsTo q O V → ContDiffOn ℝ ∞ q O →
              (∀ i : Fin 2, ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V) →
              (∀ i : Fin 2, ContDiffOn ℝ ∞ (Acommon i) V ∧ ContDiffOn ℝ ∞ (Bcommon i) V) →
              ContDiffOn ℝ ∞ χ V → ContDiffOn ℝ ∞ η V →
              let pull := fun (C : OneForm) (i : Fin 2) (x : E2) =>
                ∑ j : Fin 2, (fderiv ℝ q x (e i)) j • C j (q x)
              let transform := fun (C : OneForm) (i : Fin 2) (x : E2) =>
                (g x : ℂ) * pull C i x * (g x : ℂ)⁻¹ -
                  d i (fun y => (g y : ℂ)) x * (g x : ℂ)⁻¹
              let patch := fun (C D : OneForm) i x => (1 - χ x) • C i x + χ x • D i x
              let patchSrc := fun (C D : OneForm) i x =>
                (1 - χ (q x)) • transform C i x + χ (q x) • transform D i x
              let A₀ := patch A Acommon
              let B₀ := patch B Bcommon
              let A' := patchSrc A Acommon
              let B' := patchSrc B Bcommon
              (∀ (C D : OneForm), patchSrc C D = transform (patch C D)) ∧
              (∀ x, χ (q x) = 1 → ∀ i, A' i x = transform Acommon i x ∧ B' i x = transform Bcommon i x) ∧
              (∀ x, χ (q x) = 0 → ∀ i, A' i x = transform A i x ∧ B' i x = transform B i x) ∧
              (∀ x ∈ O, density A' B' x = LinearMap.det (fderiv ℝ q x).toLinearMap * density A₀ B₀ (q x)) ∧
              (∀ x ∈ O, ∀ v : E2,
                η (q x) * rel A' B' x v = η (q x) * rel A₀ B₀ (q x) (fderiv ℝ q x v)) ∧
              (∀ (D : Set E2) (sign : ℝ), MeasurableSet D → D ⊆ O → InjOn q D →
                (sign = 1 ∨ sign = -1) →
                (∀ x ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ q x).toLinearMap) →
                (∫ x in D, η (q x) * density A' B' x) =
                  sign * (∫ y in q '' D, η y * density A₀ B₀ y)) ∧
              ∀ (U W : Set E1) (src dst : E1 → E2) (ψ : E1 → E1),
                IsOpen U → IsOpen W → MapsTo src U O → MapsTo dst W V → MapsTo ψ U W →
                ContDiffOn ℝ ∞ src U → ContDiffOn ℝ ∞ dst W → ContDiffOn ℝ ∞ ψ U →
                EqOn (q ∘ src) (dst ∘ ψ) U →
                let left := fun z : E1 => η (q (src z)) * rel A' B' (src z) (fderiv ℝ src z (b 0))
                let right := fun z : E1 => η (dst z) * rel A₀ B₀ (dst z) (fderiv ℝ dst z (b 0))
                (∀ z ∈ U, left z = LinearMap.det (fderiv ℝ ψ z).toLinearMap * right (ψ z)) ∧
                ∀ (D : Set E1) (sign : ℝ), MeasurableSet D → D ⊆ U → InjOn ψ D →
                  (sign = 1 ∨ sign = -1) →
                  (∀ z ∈ D, 0 ≤ sign * LinearMap.det (fderiv ℝ ψ z).toLinearMap) →
                  (∫ z in D, left z) = sign * (∫ y in ψ '' D, right y)
        ) ∧
        (∀ (c : I) (O : Set E), IsOpen O → O ⊆ K c →
          ActualRankTwoPartitionBoundary I O (weight c)) ∧
        (∀ c : I,
          ActualOrderedLinePartitionBoundary I (Oaxis c) (fun j => weight c j ∘ axisEmbed c)) ∧
        (∀ (ι : Type) [Fintype ι] (nParts nFaces : ℕ)
          (left right : Fin nFaces → Fin nParts) (part : ι → Fin nParts)
          (T₃ T₁ : Fin nFaces → ℝ) (k m : ι → ℤ)
          (kb kr mb mr : Fin nParts → ℤ)
          (cells₄ paired₄ outside₄ cells₂ paired₂ outside₂ : Fin nParts → ℕ)
          (chart₄ : ∀ p, Fin (cells₄ p) → I) (chart₂ : ∀ p, Fin (cells₂ p) → I)
          (O₄ : ∀ p, Fin (cells₄ p) → Set E)
          (bulk₄ : ∀ p, Fin (cells₄ p) → ℝ) (bulk₂ : ∀ p, Fin (cells₂ p) → ℝ)
          (face₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → ℝ)
          (face₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → ℝ),
          (∀ p c, IsOpen (O₄ p c) ∧ O₄ p c ⊆ K (chart₄ p c) ∧
            ActualRankTwoBoxRead (O₄ p c) (bulk₄ p c) (face₄ p c)) →
          (∀ p c, ActualOrderedLineBoxRead (Oaxis (chart₂ p c)) (bulk₂ p c) (face₂ p c)) →
          OrientedPartFaceRead cells₄ paired₄ outside₄ left right part T₃ k face₄ →
          OrientedPartFaceRead cells₂ paired₂ outside₂ left right part T₁ m face₂ →
          (∀ p, (kb p : ℝ) - (kr p : ℝ) = ∑ c, bulk₄ p c) →
          (∀ p, (mb p : ℝ) - (mr p : ℝ) = ∑ c, bulk₂ p c) →
          (∀ p, (kb p : ℝ) - (kr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (k b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₃ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₃ f)) ∧
          (∀ p, (mb p : ℝ) - (mr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (m b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₁ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₁ f))) ∧
        (∀ (ι : Type) [Fintype ι] (nParts nFaces : ℕ)
          (left right : Fin nFaces → Fin nParts) (part : ι → Fin nParts)
          (T₃ T₁ : Fin nFaces → ℝ) (k m : ι → ℤ)
          (kb kr mb mr : Fin nParts → ℤ)
          (cells₄ paired₄ outside₄ cells₂ paired₂ outside₂ : Fin nParts → ℕ)
          (chart₄ : ∀ p, Fin (cells₄ p) → I) (chart₂ : ∀ p, Fin (cells₂ p) → I)
          (O₄ : ∀ p, Fin (cells₄ p) → Set E)
          (bulk₄ : ∀ p, Fin (cells₄ p) → ℝ) (bulk₂ : ∀ p, Fin (cells₂ p) → ℝ)
          (face₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → ℝ)
          (face₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → ℝ)
          (marked₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → Prop)
          (marked₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → Prop),
          (∀ p c, IsOpen (O₄ p c) ∧ O₄ p c ⊆ K (chart₄ p c) ∧
            ActualRankTwoBoxReadWithOuterAgreement (O₄ p c) (bulk₄ p c) (face₄ p c) (marked₄ p c)) →
          (∀ p c, ActualOrderedLineBoxReadWithOuterAgreement (Oaxis (chart₂ p c)) (bulk₂ p c) (face₂ p c) (marked₂ p c)) →
          OrientedPartFaceReadWithOuterMarks cells₄ paired₄ outside₄ left right part T₃ k face₄ marked₄ →
          OrientedPartFaceReadWithOuterMarks cells₂ paired₂ outside₂ left right part T₁ m face₂ marked₂ →
          (∀ p, (kb p : ℝ) - (kr p : ℝ) = ∑ c, bulk₄ p c) →
          (∀ p, (mb p : ℝ) - (mr p : ℝ) = ∑ c, bulk₂ p c) →
          (∀ p, (kb p : ℝ) - (kr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (k b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₃ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₃ f)) ∧
          (∀ p, (mb p : ℝ) - (mr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (m b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₁ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₁ f))) ∧
        (∀ (ι : Type) [Fintype ι] (nParts nFaces : ℕ)
          (left right : Fin nFaces → Fin nParts) (part : ι → Fin nParts)
          (T₃ T₁ : Fin nFaces → ℝ) (k m : ι → ℤ)
          (kb kr mb mr : Fin nParts → ℤ)
          (cells₄ paired₄ outside₄ cells₂ paired₂ outside₂ : Fin nParts → ℕ)
          (lo₄ hi₄ : ∀ p, Fin (cells₄ p) → Fin 4 → ℝ)
          (lo₂ hi₂ : ∀ p, Fin (cells₂ p) → Fin 2 → ℝ)
          (chart₄ : ∀ p, Fin (cells₄ p) → I) (chart₂ : ∀ p, Fin (cells₂ p) → I)
          (O₄ : ∀ p, Fin (cells₄ p) → Set E)
          (bulk₄ : ∀ p, Fin (cells₄ p) → ℝ) (bulk₂ : ∀ p, Fin (cells₂ p) → ℝ)
          (face₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → ℝ)
          (face₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → ℝ)
          (marked₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → Prop)
          (marked₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → Prop)
          (domain₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → Set (Fin 3 → ℝ))
          (domain₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → Set (Fin 1 → ℝ))
          (trace₄ : ∀ p, Fin (cells₄ p) → Fin 4 → Bool → (Fin 3 → ℝ) → ℝ)
          (trace₂ : ∀ p, Fin (cells₂ p) → Fin 2 → Bool → (Fin 1 → ℝ) → ℝ),
          let P₄ := fun p (x y : Fin (cells₄ p) × Fin 4 × Bool) =>
            ActualRegularRechartedFace U gauge4 inverse4 form fromChart rechart
              (chart₄ p x.1) (chart₄ p y.1)
              (boxFacePoint (lo₄ p x.1) (hi₄ p x.1) x.2.1 x.2.2)
              (boxFacePoint (lo₄ p y.1) (hi₄ p y.1) y.2.1 y.2.2)
              (domain₄ p x.1 x.2.1 x.2.2) (domain₄ p y.1 y.2.1 y.2.2)
              (signedRead trace₄ p x) (signedRead trace₄ p y)
          let P₂ := fun p (x y : Fin (cells₂ p) × Fin 2 × Bool) =>
            ActualAxisRechartedFace Oaxis axisEmbed gauge2 fromChart rechart
              (chart₂ p x.1) (chart₂ p y.1)
              (boxFacePoint (lo₂ p x.1) (hi₂ p x.1) x.2.1 x.2.2)
              (boxFacePoint (lo₂ p y.1) (hi₂ p y.1) y.2.1 y.2.2)
              (domain₂ p x.1 x.2.1 x.2.2) (domain₂ p y.1 y.2.1 y.2.2)
              (signedRead trace₂ p x) (signedRead trace₂ p y)
          (∀ p c, IsOpen (O₄ p c) ∧ O₄ p c ⊆ K (chart₄ p c) ∧
            ActualLocatedRankTwoBoxReadWithTrace (O₄ p c) (bulk₄ p c) (face₄ p c) (marked₄ p c)
              (domain₄ p c) (trace₄ p c) (lo₄ p c) (hi₄ p c)) →
          (∀ p c, ActualLocatedOrderedLineBoxReadWithTrace (Oaxis (chart₂ p c)) (bulk₂ p c) (face₂ p c)
              (marked₂ p c) (domain₂ p c) (trace₂ p c) (lo₂ p c) (hi₂ p c)) →
          PhysicalReparametrizedPartFaces cells₄ paired₄ outside₄ left right part T₃ k face₄ marked₄ P₄ →
          PhysicalReparametrizedPartFaces cells₂ paired₂ outside₂ left right part T₁ m face₂ marked₂ P₂ →
          (∀ p, (kb p : ℝ) - (kr p : ℝ) = ∑ c, bulk₄ p c) →
          (∀ p, (mb p : ℝ) - (mr p : ℝ) = ∑ c, bulk₂ p c) →
          (∀ p, (kb p : ℝ) - (kr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (k b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₃ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₃ f)) ∧
          (∀ p, (mb p : ℝ) - (mr p : ℝ) =
            (∑ b ∈ Finset.univ.filter (fun b => part b = p), (m b : ℝ)) +
            (∑ f ∈ Finset.univ.filter (fun f => left f = p), T₁ f) -
            (∑ f ∈ Finset.univ.filter (fun f => right f = p), T₁ f)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem the_same_original_atlas_boxes_supply_their_actual_signed_reparametrized_faces :
    ExpectedWholeB2739.{u} := by
  delta ExpectedWholeB2739
  intro E E2 A V Op Mat b toOp twoDet SU M _ _ _ _ _ I _ physicalCore physicalCover fromChart
    hCoreCompact hCoverOpen hCover K U Z F retract log cartan χ η overlap rechart changeFrame
    radius ε original c firstLine frame frameInv Oaxis axisEmbed hAxis
    hFrom hFromCore hIntoOverlap hPhysicalRead
    hSets hInputs hRetAxis hRetInto hRange hEtaZero hEtaLog hIdem hAxisLog
    hOverlap hRead hCocycle hAxisTransport hOuterTransport hε hεRadius hRadius
    hFirst hCartComm hSUc hOriginal hFrame
  obtain ⟨ρ, localSmooth, smooth, hSubordinate, hWeightSupport, hWeightSum, hWeightOverlap,
    hWeightDeriv, hLocalSmooth, hSmoothFormula, hSmooth, hApproximation,
    hSmoothGauge, hHomotopy, hEndpoints, hHomotopySU, hHomotopyOverlap, hGaugeOverlap,
    hHomotopyLine, hHomotopyOuter, hGaugeSU, matrix, axisPhase, hMatrix, hMatrixOne, hMatrixMul,
    hMatrixGauge, hMatrixOverlap, hMatrixOuter, hAxisPhase, hPatch4, hPatch2, hBox4, hBox2,
    hStokes, hStokesOuter⟩ :=
    the_same_physical_atlas_cut_boxes_have_their_actual_vanishing_outer_faces.{u}
      M I physicalCore physicalCover fromChart hCoreCompact hCoverOpen hCover
      K U Z F retract log cartan χ η overlap rechart changeFrame
      radius ε original c firstLine frame frameInv Oaxis axisEmbed hAxis
      hFrom hFromCore hIntoOverlap hPhysicalRead
      hSets hInputs hRetAxis hRetInto hRange hEtaZero hEtaLog hIdem hAxisLog
      hOverlap hRead hCocycle hAxisTransport hOuterTransport hε hεRadius hRadius
      hFirst hCartComm hSUc hOriginal hFrame
  obtain ⟨form, hForm, hRankPatch⟩ := hPatch4
  refine ⟨ρ, localSmooth, smooth, hSubordinate, hWeightSupport, hWeightSum, hWeightOverlap,
    hWeightDeriv, hLocalSmooth, hSmoothFormula, hSmooth, hApproximation,
    hSmoothGauge, hHomotopy, hEndpoints, hHomotopySU, hHomotopyOverlap, hGaugeOverlap,
    hHomotopyLine, hHomotopyOuter, hGaugeSU, matrix, axisPhase, hMatrix, hMatrixOne, hMatrixMul,
    hMatrixGauge, hMatrixOverlap, hMatrixOuter, hAxisPhase, form, ⟨hForm, hRankPatch⟩,
    hPatch2, hBox4, hBox2, hStokes, hStokesOuter, ?_⟩
  intro ι _ nParts nFaces left right part T₃ T₁ k m kb kr mb mr
    cells₄ paired₄ outside₄ cells₂ paired₂ outside₂ lo₄ hi₄ lo₂ hi₂
    chart₄ chart₂ O₄ bulk₄ bulk₂ face₄ face₂ marked₄ marked₂ domain₄ domain₂ trace₄ trace₂
    P₄ P₂ hRankTwo hAxisRead hFaces4 hFaces2 hRankTwoBulk hAxisBulk
  have hLoc4 (p : Fin nParts) (cell : Fin (cells₄ p)) :=
    rank_two_outer_read_and_trace_integral
      (rank_two_read_and_original_face_maps (hRankTwo p cell).2.2).1
  have hLoc2 (p : Fin nParts) (cell : Fin (cells₂ p)) :=
    ordered_line_outer_read_and_trace_integral
      (line_read_and_original_face_maps (hAxisRead p cell)).1
  have hRegularPair p x y (hPair : P₄ p x y) :
      (∫ z in domain₄ p x.1 x.2.1 x.2.2, signedRead trace₄ p x z) =
        -(∫ z in domain₄ p y.1 y.2.1 y.2.2, signedRead trace₄ p y z) := by
    dsimp only [P₄] at hPair
    delta ActualRegularRechartedFace at hPair
    obtain ⟨V, q, A, B, Acommon, Bcommon, χ, η, hV, hMap, hq, hAB, hABcommon, hχ, hη,
      V₀, V₁, src, dst, ψ, hV₀, hV₁, hSrc, hDst, hψ, hSrcSmooth, hDstSmooth,
      hψSmooth, hSame, _hActualRechart, _hSamePhysicalW, _hSrcFace, _hDstFace, hAlign⟩ := hPair
    have patchResult := hRankPatch (chart₄ p x.1) V q A B Acommon Bcommon χ η
      hV hMap hq hAB hABcommon hχ hη
    have faceResult := patchResult.2.2.2.2.2.2 V₀ V₁ src dst ψ hV₀ hV₁
      hSrc hDst hψ hSrcSmooth hDstSmooth hψSmooth hSame
    exact signed_face_integrals_of_alignment hAlign faceResult.2
  have hAxisPair p x y (hPair : P₂ p x y) :
      (∫ z in domain₂ p x.1 x.2.1 x.2.2, signedRead trace₂ p x z) =
        -(∫ z in domain₂ p y.1 y.2.1 y.2.2, signedRead trace₂ p y z) := by
    dsimp only [P₂] at hPair
    delta ActualAxisRechartedFace at hPair
    obtain ⟨V, q, A, B, Acommon, Bcommon, χ, η, hV, hMap, hq, hAB, hABcommon, hχ, hη,
      V₀, V₁, src, dst, ψ, hV₀, hV₁, hSrc, hDst, hψ, hSrcSmooth, hDstSmooth,
      hψSmooth, hSame, _hAxisLift, _hSamePhysicalW, _hSrcFace, _hDstFace, hAlign⟩ := hPair
    have patchResult := hPatch2 (chart₂ p x.1) V q A B Acommon Bcommon χ η
      hV hMap hq hAB hABcommon hχ hη
    have faceResult := patchResult.2.2.2.2.2.2 V₀ V₁ src dst ψ hV₀ hV₁
      hSrc hDst hψ hSrcSmooth hDstSmooth hψSmooth hSame
    exact signed_face_integrals_of_alignment hAlign faceResult.2
  have hOuter4 := outer_marks_of_physical_pairs hFaces4 (fun p cell => (hLoc4 p cell).2) hRegularPair
  have hOuter2 := outer_marks_of_physical_pairs hFaces2 (fun p cell => (hLoc2 p cell).2) hAxisPair
  exact hStokesOuter ι nParts nFaces left right part T₃ T₁ k m kb kr mb mr
    cells₄ paired₄ outside₄ cells₂ paired₂ outside₂ chart₄ chart₂ O₄ bulk₄ bulk₂ face₄ face₂
    marked₄ marked₂
    (fun p cell => ⟨(hRankTwo p cell).1, (hRankTwo p cell).2.1, (hLoc4 p cell).1⟩)
    (fun p cell => (hLoc2 p cell).1) hOuter4 hOuter2 hRankTwoBulk hAxisBulk

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalAtlasCutBoxesHaveTheirActualSignedReparametrizedFaces
