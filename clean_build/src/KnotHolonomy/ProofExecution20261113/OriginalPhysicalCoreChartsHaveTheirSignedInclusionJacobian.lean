import KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000
open Set Function Filter Bundle Manifold MeasureTheory
open scoped _root_.Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalProperSourceCurrentReferenceStokes
open OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoreChartsHaveTheirSignedInclusionJacobian

open private physicalCoord physicalCoord_forward_inverse from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open private chartLift from
  KnotHolonomy.ProofExecution20261113.OriginalScalarNormalCurvatureHasItsProperSourceIntrinsicIntegral

local notation "E" => Model 2
local notation "G₀" => CompletionGeometryAssembly.geometryData
local notation "χ" => CompletionOrientedNormalFrame.surfaceChart
local notation "I" => 𝓡∂ 2
local notation "J" => 𝓘(ℝ,E)
local notation "TF" => TangentSpace (𝓡∂ 2)
local notation "CF" => TangentSpace (𝓡 2)

section Native
variable {K : Representative} (d : ImmersedDisk K)
local instance : ChartedSpace (Model 4) (Completion.Ambient d) := (G₀ d).ambientCharts
local instance : IsManifold (𝓡 4) ∞ (Completion.Ambient d) := (G₀ d).ambientManifold
local instance : ChartedSpace E (Completion.Surface d) := (G₀ d).surfaceCharts
local instance : IsManifold (𝓡 2) ∞ (Completion.Surface d) := (G₀ d).surfaceManifold
local notation "Core" => PuncturedSource d
local notation "Σ" => Completion.Surface d

private theorem basis_as_vectors :
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis : Fin 2 → E) = basis2 := by
  funext i
  change EuclideanSpace.basisFun (Fin 2) ℝ i = basis2 i
  exact EuclideanSpace.basisFun_apply _ _ i

private theorem ordered_pair :
    (![basis2 0, basis2 1] : Fin 2 → E) = basis2 := by
  funext i
  fin_cases i <;> rfl

/-- Evaluate in the ordered Euclidean basis before changing coordinates.
The determinant here acts on columns, including for a singular family. -/
private theorem ordered_evaluation (β : E [⋀^Fin 2]→L[ℝ] ℝ) (u : Fin 2 → E) :
    β u = β basis2 * (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det u := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have h := β.toAlternatingMap.eq_smul_basis_det b
  have hu := congrArg (fun f : E [⋀^Fin 2]→ₗ[ℝ] ℝ => f u) h
  change β u = β b * b.det u at hu
  rw [show ⇑b = basis2 from basis_as_vectors] at hu
  exact hu

private theorem standard_columns (D : E →L[ℝ] E) :
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      (fun i => D (basis2 i)) = D.det := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  change b.det (fun i => D (basis2 i)) = LinearMap.det D.toLinearMap
  rw [← LinearMap.det_toMatrix b, Module.Basis.det_apply]
  congr 1

private theorem ordered_transport (D : E →L[ℝ] E)
    (β : E [⋀^Fin 2]→L[ℝ] ℝ) :
    β (fun i => D (basis2 i)) = β basis2 * D.det := by
  rw [ordered_evaluation β (fun i => D (basis2 i)), standard_columns]

private theorem ordered_transport_family (D : E →L[ℝ] E)
    (β : E [⋀^Fin 2]→L[ℝ] ℝ) (u : Fin 2 → E) :
    β (fun i => D (u i)) =
      β basis2 * D.det * (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det u := by
  have h := ordered_evaluation (β.compContinuousLinearMap D) u
  change β (fun i => D (u i)) = β (fun i => D (basis2 i)) * _ at h
  rw [ordered_transport D β] at h
  exact h

private def inclusionFrame (p : Core) : Fin 2 → TF p :=
  fun i => (properSourceInclusionEquiv d p).symm (basis2 i)

private theorem inclusionFrame_image (p : Core) :
    (fun i => mvfderiv I (Subtype.val : Core → E) p (inclusionFrame d p i)) =
      basis2 := by
  funext i
  let W := properSourceInclusionEquiv d p
  change W (W.symm (basis2 i)) = basis2 i
  exact W.apply_symm_apply _

private theorem inclusionFrame_positive (p : Core) :
    Completion.PositiveSourceFrame d p (inclusionFrame d p) := by
  unfold Completion.PositiveSourceFrame
  rw [inclusionFrame_image d p, ← basis_as_vectors, Module.Basis.det_self]
  exact zero_lt_one

private theorem inclusionFrame_ratio (p : Core) (α : TF p [⋀^Fin 2]→L[ℝ] ℝ) :
    properSourceFormRatio d p α = α (inclusionFrame d p) := by
  rw [properSourceFormRatio_inclusion_coefficient, ordered_pair]
  rfl

private theorem pulled_ratio (p : Core) (L : TF p →L[ℝ] E)
    (β : E [⋀^Fin 2]→L[ℝ] ℝ) :
    properSourceFormRatio d p (β.compContinuousLinearMap L) =
      β basis2 * (L.comp (properSourceInclusionEquiv d p).symm.toContinuousLinearMap).det := by
  rw [inclusionFrame_ratio]
  exact ordered_transport (L.comp (properSourceInclusionEquiv d p).symm.toContinuousLinearMap) β

/-- The corresponding density equality uses both absolute values.
It can be used with a measure change that forgets chart orientation. -/
private theorem absolute_ratio (p : Core) (L : TF p →L[ℝ] E)
    (β : E [⋀^Fin 2]→L[ℝ] ℝ) :
    |properSourceFormRatio d p (β.compContinuousLinearMap L)| =
      |β basis2| * |(L.comp (properSourceInclusionEquiv d p).symm.toContinuousLinearMap).det| := by
  rw [pulled_ratio d p L β, abs_mul]

private def localJacobian (a : Σ) (p : Core) : E →L[ℝ] E :=
  (mvfderiv I (physicalCoord d a) p).comp
    (properSourceInclusionEquiv d p).symm.toContinuousLinearMap

private def chartOrientation (a : Σ) (y : E) : E [⋀^Fin 2]→L[ℝ] ℝ :=
  ((G₀ d).surfaceOrientation.topForm (χ d a y)).compContinuousLinearMap
    (chartLift d a y)

private def coreOrientation (p : Core) : TF p [⋀^Fin 2]→L[ℝ] ℝ :=
  ((G₀ d).surfaceOrientation.topForm (Completion.surfaceCore d p)).compContinuousLinearMap
    (mfderiv I (𝓡 2) (Completion.surfaceCore d) p)

/-- Equality in the ambient model of the tangent spaces is sufficient
once the base point of the top form is also identified. -/
private theorem orientation_at_core (a : Σ) (p : Core)
    (hp : p ∈ goodCorePatch d a) (v : Fin 2 → TF p) :
    chartOrientation d a (physicalCoord d a p)
      (fun i => mvfderiv I (physicalCoord d a) p (v i)) =
    coreOrientation d p v := by
  let y := physicalCoord d a p
  let u := fun i => mvfderiv I (physicalCoord d a) p (v i)
  have hf (i : Fin 2) : chartLift d a y (u i) =
      mfderiv I (𝓡 2) (Completion.surfaceCore d) p (v i) :=
    physicalCoord_forward_inverse d a p hp (v i)
  have he : χ d a y = Completion.surfaceCore d p := (χ d a).right_inv hp
  change (G₀ d).surfaceOrientation.topForm (χ d a y)
    (fun i => chartLift d a y (u i)) = _
  have hu : (fun i => chartLift d a y (u i)) =
      (fun i => mfderiv I (𝓡 2) (Completion.surfaceCore d) p (v i)) := funext hf
  rw [hu, he]
  rfl

private theorem orientation_on_inclusionFrame (a : Σ) (p : Core)
    (hp : p ∈ goodCorePatch d a) :
    coreOrientation d p (inclusionFrame d p) =
      chartOrientation d a (physicalCoord d a p) basis2 * (localJacobian d a p).det := by
  rw [← orientation_at_core d a p hp]
  exact ordered_transport (localJacobian d a p) (chartOrientation d a (physicalCoord d a p))

private theorem orientation_product_pos (a : Σ) (p : Core)
    (hp : p ∈ goodCorePatch d a) :
    0 < chartOrientation d a (physicalCoord d a p) basis2 *
      (localJacobian d a p).det := by
  rw [← orientation_on_inclusionFrame d a p hp]
  exact (G₀ d).surfaceOrientation_core p (inclusionFrame d p)
    (inclusionFrame_positive d p)

private theorem jacobian_on_source_vector (a : Σ) (p : Core) (v : TF p) :
    localJacobian d a p (properSourceInclusionEquiv d p v) =
      mvfderiv I (physicalCoord d a) p v := by
  let W := properSourceInclusionEquiv d p
  change mvfderiv I (physicalCoord d a) p (W.symm (W v)) = _
  rw [W.symm_apply_apply]

/-- This equality still applies to degenerate frames. In particular
the coordinate comparison does not divide by the area of the frame. -/
private theorem orientation_on_family (a : Σ) (p : Core)
    (hp : p ∈ goodCorePatch d a) (v : Fin 2 → TF p) :
    coreOrientation d p v =
      chartOrientation d a (physicalCoord d a p) basis2 *
        (localJacobian d a p).det *
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
          (fun i => properSourceInclusionEquiv d p (v i)) := by
  let u : Fin 2 → E := fun i => properSourceInclusionEquiv d p (v i)
  have h := ordered_transport_family (localJacobian d a p)
    (chartOrientation d a (physicalCoord d a p)) u
  have he : (fun i => localJacobian d a p (u i)) =
      (fun i => mvfderiv I (physicalCoord d a) p (v i)) := by
    funext i
    exact jacobian_on_source_vector d a p (v i)
  rw [he, orientation_at_core d a p hp] at h
  exact h

private theorem positive_product_sign (t j : ℝ) (h : 0 < t * j) :
    j ≠ 0 ∧ t ≠ 0 ∧ Real.sign t * |j| = j := by
  have hj : j ≠ 0 := by
    intro he
    rw [he, mul_zero] at h
    exact lt_irrefl _ h
  have ht : t ≠ 0 := by
    intro he
    rw [he, zero_mul] at h
    exact lt_irrefl _ h
  refine ⟨hj, ht, ?_⟩
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have hjneg : j < 0 := by
      by_contra! hnonneg
      exact h.not_ge (mul_nonpos_of_nonpos_of_nonneg hneg.le hnonneg)
    rw [Real.sign_of_neg hneg, abs_of_neg hjneg, neg_one_mul, neg_neg]
  · have hjpos : 0 < j := by
      by_contra! hnonpos
      exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos hpos.le hnonpos)
    rw [Real.sign_of_pos hpos, abs_of_pos hjpos, one_mul]

private theorem positive_source_iff (a : Σ) (p : Core)
    (hp : p ∈ goodCorePatch d a) (v : Fin 2 → TF p) :
    Completion.PositiveSourceFrame d p v ↔ 0 < coreOrientation d p v := by
  have h := orientation_product_pos d a p hp
  let r := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
    (fun i => properSourceInclusionEquiv d p (v i))
  change 0 < r ↔ 0 < coreOrientation d p v
  rw [orientation_on_family d a p hp v]
  constructor
  · exact fun hr => mul_pos h hr
  · intro hprod
    by_contra! hn
    exact hprod.not_ge (mul_nonpos_of_nonneg_of_nonpos h.le hn)

private theorem source_sign_on_positive_frame (a : Σ) (p : Core)
    (hp : p ∈ goodCorePatch d a) (v : Fin 2 → TF p)
    (hv : Completion.PositiveSourceFrame d p v) :
    let u := fun i => mvfderiv I (physicalCoord d a) p (v i)
    let j := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det u
    j ≠ 0 ∧ Real.sign (chartOrientation d a (physicalCoord d a p) basis2) * |j| = j := by
  let β := chartOrientation d a (physicalCoord d a p)
  let u := fun i => mvfderiv I (physicalCoord d a) p (v i)
  let j := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det u
  have h0 := (positive_source_iff d a p hp v).mp hv
  have h : 0 < β u := by
    rw [← orientation_at_core d a p hp v] at h0
    exact h0
  have hprod : 0 < β basis2 * j := by
    rw [ordered_evaluation β u] at h
    exact h
  obtain ⟨hn, _, hs⟩ := positive_product_sign (β basis2) j hprod
  exact ⟨hn, hs⟩

end Native

/-- The coordinate Jacobian is measured against the physical inclusion
of the punctured disk. Its sign is fixed by the actual surface orientation
evaluated on the two forward chart pushes. Both coefficient changes are
given on the entire chart patch, with no interior restriction. -/
theorem physical_core_charts_have_their_signed_inclusion_jacobian :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (a : Completion.Surface d) (p : PuncturedSource d), p ∈ goodCorePatch d a →
    let e := CompletionOrientedNormalFrame.surfaceChart d a
    let θ := e.symm ∘ Completion.surfaceCore d
    let y := θ p
    let L := mvfderiv (𝓡∂ 2) θ p
    let D := L.comp (properSourceInclusionEquiv d p).symm.toContinuousLinearMap
    let F := (mfderiv 𝓘(ℝ,Model 2) (𝓡 2) e y).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
    let t := G.surfaceOrientation.topForm (e y) (fun i => F (basis2 i))
    D.det ≠ 0 ∧ t ≠ 0 ∧ Real.sign t * |D.det| = D.det ∧
    0 < t * D.det ∧
    (∀ β : (Model 2) [⋀^Fin 2]→L[ℝ] ℝ,
      β (fun i => D (basis2 i)) = β basis2 * D.det) ∧
    (∀ β : (Model 2) [⋀^Fin 2]→L[ℝ] ℝ,
      properSourceFormRatio d p (β.compContinuousLinearMap L) = β basis2 * D.det) ∧
    (∀ v : Fin 2 → TangentSpace (𝓡∂ 2) p,
      G.surfaceOrientation.topForm (Completion.surfaceCore d p)
        (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (v i)) =
      t * D.det * (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
        (fun i => properSourceInclusionEquiv d p (v i))) ∧
    (∀ v : Fin 2 → TangentSpace (𝓡∂ 2) p,
      Completion.PositiveSourceFrame d p v ↔
        0 < G.surfaceOrientation.topForm (Completion.surfaceCore d p)
          (fun i => mfderiv (𝓡∂ 2) (𝓡 2) (Completion.surfaceCore d) p (v i))) ∧
    (∀ v : Fin 2 → TangentSpace (𝓡∂ 2) p, Completion.PositiveSourceFrame d p v →
      let j := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det (fun i => L (v i))
      j ≠ 0 ∧ Real.sign t * |j| = j) ∧
    (∀ β : (Model 2) [⋀^Fin 2]→L[ℝ] ℝ,
      |properSourceFormRatio d p (β.compContinuousLinearMap L)| =
        |β basis2| * |D.det|) := by
  intro K d
  let G := G₀ d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  dsimp only
  intro a p hp
  let y := physicalCoord d a p
  let D := localJacobian d a p
  let t := chartOrientation d a y basis2
  have hpos : 0 < t * D.det := orientation_product_pos d a p hp
  obtain ⟨hj, ht, hsign⟩ := positive_product_sign t D.det hpos
  refine ⟨hj, ht, hsign, hpos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ordered_transport D
  · exact pulled_ratio d p (mvfderiv I (physicalCoord d a) p)
  · exact orientation_on_family d a p hp
  · exact positive_source_iff d a p hp
  · exact source_sign_on_positive_frame d a p hp
  · exact absolute_ratio d p (mvfderiv I (physicalCoord d a) p)

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoreChartsHaveTheirSignedInclusionJacobian
