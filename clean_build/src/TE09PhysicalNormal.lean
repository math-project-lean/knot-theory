import TE09NormalFrameOrientation
import GP041070AlgebraicSplittingV3
import GP041073PositiveNormalTransitionV5
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set Function Manifold Filter
open scoped ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09PhysicalNormal

section QuotientCoordinates
variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

/-- Coordinates on the literal quotient, obtained from an explicitly verified kernel. -/
def quotientCoordinates (T : Submodule ℝ F) (K : F →ₗ[ℝ] E)
    (hker : T = LinearMap.ker K) (hsurj : Surjective K) : (F ⧸ T) ≃ₗ[ℝ] E :=
  LinearEquiv.ofBijective (T.liftQ K hker.le) ⟨by
    exact LinearMap.ker_eq_bot.mp (T.ker_liftQ_eq_bot' K hker), by
    intro w
    obtain ⟨v, hv⟩ := hsurj w
    exact ⟨T.mkQ v, hv⟩⟩

@[simp] theorem quotientCoordinates_mkQ (T : Submodule ℝ F) (K : F →ₗ[ℝ] E)
    (hker : T = LinearMap.ker K) (hsurj : Surjective K) (v : F) :
    quotientCoordinates T K hker hsurj (T.mkQ v) = K v := rfl

/-- Bottom coordinates after the fixed ambient chart and an invertible adapted block map. -/
def quotientCoordinateMap (B : (E × E) ≃ₗ[ℝ] F) (R : F ≃ₗ[ℝ] F) : F →ₗ[ℝ] E :=
  (LinearMap.snd ℝ E E).comp (B.symm.toLinearMap.comp R.toLinearMap)

@[simp] theorem quotientCoordinateMap_apply (B : (E × E) ≃ₗ[ℝ] F)
    (R : F ≃ₗ[ℝ] F) (v : F) : quotientCoordinateMap B R v = (B.symm (R v)).2 := rfl

theorem quotientCoordinateMap_surjective (B : (E × E) ≃ₗ[ℝ] F)
    (R : F ≃ₗ[ℝ] F) : Surjective (quotientCoordinateMap B R) := by
  intro w
  refine ⟨R.symm (B (0, w)), ?_⟩
  simp

/-- The first-block identity identifies the kernel with the range of the original derivative. -/
theorem quotientCoordinateMap_kernel (L : E →ₗ[ℝ] F) (S : E ≃ₗ[ℝ] E)
    (B : (E × E) ≃ₗ[ℝ] F) (R : F ≃ₗ[ℝ] F)
    (hfirst : ∀ a, B (S a, 0) = R (L a)) :
    LinearMap.range L = LinearMap.ker (quotientCoordinateMap B R) := by
  ext v
  constructor
  · rintro ⟨a, rfl⟩
    change (B.symm (R (L a))).2 = 0
    rw [← hfirst, B.symm_apply_apply]
  · intro hv
    change (B.symm (R v)).2 = 0 at hv
    refine ⟨S.symm (B.symm (R v)).1, ?_⟩
    apply R.injective
    rw [← hfirst, S.apply_symm_apply]
    have hp : ((B.symm (R v)).1, (0 : E)) = B.symm (R v) := by
      apply Prod.ext <;> simp [hv]
    rw [hp, B.apply_symm_apply]

/-- The literal normal quotient coordinate system attached to a fixed-chart adapted block. -/
def adaptedQuotientCoordinates (L : E →ₗ[ℝ] F) (S : E ≃ₗ[ℝ] E)
    (B : (E × E) ≃ₗ[ℝ] F) (R : F ≃ₗ[ℝ] F)
    (hfirst : ∀ a, B (S a, 0) = R (L a)) :
    (F ⧸ LinearMap.range L) ≃ₗ[ℝ] E :=
  quotientCoordinates (LinearMap.range L) (quotientCoordinateMap B R)
    (quotientCoordinateMap_kernel L S B R hfirst)
    (quotientCoordinateMap_surjective B R)

@[simp] theorem adaptedQuotientCoordinates_mkQ (L : E →ₗ[ℝ] F)
    (S : E ≃ₗ[ℝ] E) (B : (E × E) ≃ₗ[ℝ] F) (R : F ≃ₗ[ℝ] F)
    (hfirst : ∀ a, B (S a, 0) = R (L a)) (v : F) :
    adaptedQuotientCoordinates L S B R hfirst ((LinearMap.range L).mkQ v) =
      (B.symm (R v)).2 := rfl

/-- The inverse coordinate vector is the class of the specified fixed-chart lift. -/
theorem adaptedQuotientCoordinates_symm (L : E →ₗ[ℝ] F)
    (S : E ≃ₗ[ℝ] E) (B : (E × E) ≃ₗ[ℝ] F) (R : F ≃ₗ[ℝ] F)
    (hfirst : ∀ a, B (S a, 0) = R (L a)) (w : E) :
    (adaptedQuotientCoordinates L S B R hfirst).symm w =
      (LinearMap.range L).mkQ (R.symm (B (0, w))) := by
  apply (adaptedQuotientCoordinates L S B R hfirst).injective
  rw [LinearEquiv.apply_symm_apply, adaptedQuotientCoordinates_mkQ]
  simp

/-- Exact overlap formula on the same quotient, with no replacement carrier. -/
theorem adaptedQuotientCoordinates_transition (L : E →ₗ[ℝ] F)
    (S₁ S₂ : E ≃ₗ[ℝ] E) (B₁ B₂ : (E × E) ≃ₗ[ℝ] F)
    (R₁ R₂ : F ≃ₗ[ℝ] F)
    (h₁ : ∀ a, B₁ (S₁ a, 0) = R₁ (L a))
    (h₂ : ∀ a, B₂ (S₂ a, 0) = R₂ (L a)) (w : E) :
    adaptedQuotientCoordinates L S₂ B₂ R₂ h₂
      ((adaptedQuotientCoordinates L S₁ B₁ R₁ h₁).symm w) =
      (B₂.symm (R₂ (R₁.symm (B₁ (0, w))))).2 := by
  rw [adaptedQuotientCoordinates_symm, adaptedQuotientCoordinates_mkQ]

end QuotientCoordinates

section SmoothBlockCoordinates
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def invertibleEquiv (K : E →L[ℝ] F) (hK : K.IsInvertible) : E ≃L[ℝ] F :=
  hK.choose

@[simp] theorem invertibleEquiv_coe (K : E →L[ℝ] F) (hK : K.IsInvertible) :
    (invertibleEquiv K hK : E →L[ℝ] F) = K := hK.choose_spec

@[simp] theorem invertibleEquiv_apply (K : E →L[ℝ] F) (hK : K.IsInvertible) (v : E) :
    invertibleEquiv K hK v = K v := congrArg (fun A : E →L[ℝ] F => A v) hK.choose_spec

@[simp] theorem invertibleEquiv_symm (K : E →L[ℝ] F) (hK : K.IsInvertible) :
    ((invertibleEquiv K hK).symm : F →L[ℝ] E) = K.inverse := by
  rw [← ContinuousLinearMap.inverse_equiv, invertibleEquiv_coe]

@[simp] theorem invertibleEquiv_symm_apply (K : E →L[ℝ] F) (hK : K.IsInvertible)
    (v : F) : (invertibleEquiv K hK).symm v = K.inverse v :=
  congrArg (fun A : F →L[ℝ] E => A v) (invertibleEquiv_symm K hK)

/-- Fixed complement columns Q, with only the inclusion-derivative block varying. -/
def blockMap (A Q : E →L[ℝ] F) : (E × E) →L[ℝ] F :=
  A.comp (ContinuousLinearMap.fst ℝ E E) + Q.comp (ContinuousLinearMap.snd ℝ E E)

@[simp] theorem blockMap_apply (A Q : E →L[ℝ] F) (v w : E) :
    blockMap A Q (v, w) = A v + Q w := rfl

theorem blockMap_contDiffOn {A : G → E →L[ℝ] F} {U : Set G}
    (hA : ContDiffOn ℝ ∞ A U) (Q : E →L[ℝ] F) :
    ContDiffOn ℝ ∞ (fun u => blockMap (A u) Q) U :=
  (hA.clm_comp contDiffOn_const).add contDiffOn_const

theorem blockMap_eq_at (A : E →L[ℝ] F) (B : (E × E) ≃L[ℝ] F)
    (hfirst : ∀ v, B (v, 0) = A v) :
    blockMap A (B.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ E E)) =
      B.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  rintro ⟨v, w⟩
  change A v + B (0, w) = B (v, w)
  rw [← hfirst, ← map_add]
  simp

/-- A constant complement remains a complement on an actual open neighborhood. -/
theorem exists_open_complement [CompleteSpace E] {A : G → E →L[ℝ] F}
    {U : Set G} (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    {u₀ : G} (hu₀ : u₀ ∈ U) (B₀ : (E × E) ≃L[ℝ] F)
    (hfirst : ∀ v, B₀ (v, 0) = A u₀ v) :
    ∃ V : Set G, IsOpen V ∧ u₀ ∈ V ∧ V ⊆ U ∧
      ∀ u ∈ V, (blockMap (A u)
        (B₀.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ E E))).IsInvertible := by
  let Q := B₀.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ E E)
  let B := fun u => blockMap (A u) Q
  have hB : ContinuousOn B U := (blockMap_contDiffOn hA Q).continuousOn
  have hB₀ : (B u₀).IsInvertible := by
    dsimp [B, Q]
    rw [blockMap_eq_at (A u₀) B₀ hfirst]
    exact ContinuousLinearMap.isInvertible_equiv
  have he : ∀ᶠ u in 𝓝 u₀, (B u).IsInvertible :=
    (hB.continuousAt (hU.mem_nhds hu₀)).eventually hB₀.eventually_nhds
  obtain ⟨V, hVU, hV, huV⟩ := mem_nhds_iff.mp (inter_mem he (hU.mem_nhds hu₀))
  exact ⟨V, hV, huV, fun u hu => (hVU hu).2, fun u hu => (hVU hu).1⟩

/-- The inverse adapted block depends smoothly on the fixed base coordinates. -/
theorem blockInverse_contDiffOn [CompleteSpace E] {A : G → E →L[ℝ] F}
    {U : Set G} (hA : ContDiffOn ℝ ∞ A U) (Q : E →L[ℝ] F)
    (hInv : ∀ u ∈ U, (blockMap (A u) Q).IsInvertible) :
    ContDiffOn ℝ ∞ (fun u => (blockMap (A u) Q).inverse) U := by
  intro u hu
  exact (hInv u hu).contDiffAt_map_inverse.comp_contDiffWithinAt u
    (blockMap_contDiffOn hA Q u hu)

/-- Smoothness of the actual displayed bottom-block overlap formula. -/
theorem bottomTransition_contDiffOn [CompleteSpace E]
    {B₁ B₂ : G → (E × E) →L[ℝ] F} {R : G → F →L[ℝ] F} {U : Set G}
    (hB₁ : ContDiffOn ℝ ∞ B₁ U) (hB₂ : ContDiffOn ℝ ∞ B₂ U)
    (hR : ContDiffOn ℝ ∞ R U) (hInv : ∀ u ∈ U, (B₂ u).IsInvertible) :
    ContDiffOn ℝ ∞ (fun u => (ContinuousLinearMap.snd ℝ E E).comp
      ((B₂ u).inverse.comp ((R u).comp
        ((B₁ u).comp (ContinuousLinearMap.inr ℝ E E))))) U := by
  have hi : ContDiffOn ℝ ∞ (fun u => (B₂ u).inverse) U := by
    intro u hu
    exact (hInv u hu).contDiffAt_map_inverse.comp_contDiffWithinAt u (hB₂ u hu)
  exact contDiffOn_const.clm_comp (hi.clm_comp (hR.clm_comp
    (hB₁.clm_comp contDiffOn_const)))

/-- Open coordinate neighborhood carrying invertible fixed-complement blocks. -/
structure SmoothComplementPatch (A : G → E →L[ℝ] F) (Q : E →L[ℝ] F)
    (U : Set G) (u₀ : G) where
  domain : Set G
  domain_open : IsOpen domain
  anchor_mem : u₀ ∈ domain
  domain_subset : domain ⊆ U
  block_invertible : ∀ u ∈ domain, (blockMap (A u) Q).IsInvertible

end SmoothBlockCoordinates

section FixedChartDerivative
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]

/-- Domain of a pair of fixed ordinary charts for the actual inclusion. -/
def fixedChartSource (f : M → N) (x₀ : M) : Set M :=
  (chartAt E x₀).source ∩ f ⁻¹' (chartAt F (f x₀)).source

def fixedChartDomain (f : M → N) (x₀ : M) : Set E :=
  extChartAt 𝓘(ℝ, E) x₀ '' fixedChartSource (E := E) (F := F) f x₀

def fixedChartMap (f : M → N) (x₀ : M) : E → F :=
  extChartAt 𝓘(ℝ, F) (f x₀) ∘ f ∘ (extChartAt 𝓘(ℝ, E) x₀).symm

theorem fixedChartSource_open {f : M → N} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (x₀ : M) : IsOpen (fixedChartSource (E := E) (F := F) f x₀) :=
  (chartAt E x₀).open_source.inter ((chartAt F (f x₀)).open_source.preimage hf.continuous)

theorem fixedChartSource_anchor (f : M → N) (x₀ : M) : x₀ ∈ fixedChartSource (E := E) (F := F) f x₀ :=
  ⟨mem_chart_source E x₀, mem_chart_source F (f x₀)⟩

theorem fixedChartDomain_open {f : M → N} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (x₀ : M) : IsOpen (fixedChartDomain (E := E) (F := F) f x₀) := by
  change IsOpen ((chartAt E x₀) '' fixedChartSource (E := E) (F := F) f x₀)
  exact (chartAt E x₀).isOpen_image_of_subset_source (fixedChartSource_open hf x₀)
    inter_subset_left

theorem fixedChartMap_contDiffOn {f : M → N}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) (x₀ : M) :
    ContDiffOn ℝ ∞ (fixedChartMap (E := E) (F := F) f x₀) (fixedChartDomain (E := E) (F := F) f x₀) := by
  exact ((contMDiffOn_iff_of_subset_source
    (show fixedChartSource (E := E) (F := F) f x₀ ⊆ (chartAt E x₀).source from inter_subset_left)
    (show MapsTo f (fixedChartSource (E := E) (F := F) f x₀) (chartAt F (f x₀)).source from
      fun _ h => h.2)).mp hf.contMDiffOn).2

theorem fixedChartDerivative_contDiffOn {f : M → N}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) (x₀ : M) :
    ContDiffOn ℝ ∞ (fderiv ℝ (fixedChartMap (E := E) (F := F) f x₀)) (fixedChartDomain (E := E) (F := F) f x₀) :=
  (fixedChartMap_contDiffOn hf x₀).fderiv_of_isOpen (fixedChartDomain_open hf x₀) (by simp)

/-- At the anchor, fixed-coordinate derivative is the original raw manifold derivative. -/
theorem fixedChartDerivative_anchor {f : M → N}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) (x₀ : M) :
    fderiv ℝ (fixedChartMap (E := E) (F := F) f x₀) (extChartAt 𝓘(ℝ, E) x₀ x₀) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x₀ := by
  have h := ((hf x₀).mdifferentiableAt (by simp)).mfderiv_abuse
  simpa only [fixedChartMap, writtenInExtChartAt, ModelWithCorners.range_eq_univ,
    fderivWithin_univ] using h.symm

/-- Exact fixed-chart/raw-tangent chain rule at every point of the common chart domain. -/
theorem fixedChartDerivative_readback {f : M → N}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) (x₀ : M) {y : M}
    (hy : y ∈ fixedChartSource (E := E) (F := F) f x₀) :
    (fderiv ℝ (fixedChartMap (E := E) (F := F) f x₀)
      (extChartAt 𝓘(ℝ, E) x₀ y)).comp
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) y) =
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) (f x₀)) (f y)).comp
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f y) := by
  let a := extChartAt 𝓘(ℝ, E) x₀
  let b := extChartAt 𝓘(ℝ, F) (f x₀)
  have hya : y ∈ a.source := by simpa only [a, extChartAt_source] using hy.1
  have hyb : f y ∈ b.source := by
    simpa only [b, extChartAt_source, Set.mem_preimage] using hy.2
  have ht : a y ∈ a.target := a.map_source hya
  have ha : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) a.symm (a y) := by
    simpa only [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] using
      (mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, E)) ht)
  have hb : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) b (f y) :=
    mdifferentiableAt_extChartAt hy.2
  have hfy : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f y :=
    (hf y).mdifferentiableAt (by simp)
  have hc := mfderiv_comp_of_eq (hb.comp y hfy) ha (a.left_inv hya)
  have hd := mfderiv_comp y hb hfy
  change (show E →L[ℝ] F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) ((b ∘ f) ∘ a.symm) (a y)) =
    (show E →L[ℝ] F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (b ∘ f) (a.symm (a y))).comp
      (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) a.symm (a y)) at hc
  rw [a.left_inv hya] at hc
  change (show E →L[ℝ] F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (b ∘ f) y) =
    (show F →L[ℝ] F from mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) b (f y)).comp
      (show E →L[ℝ] F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f y) at hd
  have hi : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) a.symm (a y)).comp
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) a y) = ContinuousLinearMap.id ℝ E := by
    have h0 := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, E)) hya
    change (show E →L[ℝ] E from mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) a.symm
      (range 𝓘(ℝ, E)) (a y)).comp
      (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) a y) =
      (ContinuousLinearMap.id ℝ E) at h0
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using h0
  change (fderiv ℝ (b ∘ f ∘ a.symm) (a y)).comp
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) a y) = _
  have hcoord : fderiv ℝ (b ∘ f ∘ a.symm) (a y) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (b ∘ f ∘ a.symm) (a y) := by
    exact (mfderiv_eq_fderiv (𝕜 := ℝ)).symm
  rw [hcoord]
  change ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) ((b ∘ f) ∘ a.symm) (a y)).comp
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) a y)) = _
  change (show E →L[ℝ] F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F)
      ((b ∘ f) ∘ a.symm) (a y)).comp
      (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) a y) =
    (show F →L[ℝ] F from mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) b (f y)).comp
      (show E →L[ℝ] F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f y)
  rw [hc, hd, ContinuousLinearMap.comp_assoc]
  erw [hi]
  exact ContinuousLinearMap.comp_id _

end FixedChartDerivative

section FixedTangentTransitions
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]

def chartDifferential (a z : N) : F →L[ℝ] F :=
  mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) a) z

theorem chartDifferential_inverse (a z : N) (hz : z ∈ (chartAt F a).source) :
    (chartDifferential (F := F) a z).inverse =
      (show F →L[ℝ] F from mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F)
        (extChartAt 𝓘(ℝ, F) a).symm (extChartAt 𝓘(ℝ, F) a z)) := by
  have h1 := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' (I := 𝓘(ℝ, F))
    (by simpa only [extChartAt_source] using hz)
  have h2 := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, F))
    (by simpa only [extChartAt_source] using hz)
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h1 h2
  change (show F →L[ℝ] F from mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) a) z).comp
    (show F →L[ℝ] F from mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) a).symm
      (extChartAt 𝓘(ℝ, F) a z)) = ContinuousLinearMap.id ℝ F at h1
  change (show F →L[ℝ] F from mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) a).symm
      (extChartAt 𝓘(ℝ, F) a z)).comp
    (show F →L[ℝ] F from mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) a) z) =
      ContinuousLinearMap.id ℝ F at h2
  exact ContinuousLinearMap.inverse_eq h1 h2

/-- The comparison of two raw tangent coordinates is the derivative of the fixed chart change. -/
theorem chartDifferential_transition (a b z : N)
    (ha : z ∈ (chartAt F a).source) (hb : z ∈ (chartAt F b).source) :
    (chartDifferential (F := F) a z).comp (chartDifferential (F := F) b z).inverse =
      fderiv ℝ ((extChartAt 𝓘(ℝ, F) a) ∘ (extChartAt 𝓘(ℝ, F) b).symm)
        (extChartAt 𝓘(ℝ, F) b z) := by
  have hbc : z ∈ (extChartAt 𝓘(ℝ, F) b).source := by
    simpa only [extChartAt_source] using hb
  have hbs : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F)
      (extChartAt 𝓘(ℝ, F) b).symm (extChartAt 𝓘(ℝ, F) b z) := by
    simpa only [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] using
      (mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, F))
        ((extChartAt 𝓘(ℝ, F) b).map_source hbc))
  have hc := mfderiv_comp_of_eq (mdifferentiableAt_extChartAt ha) hbs
    ((extChartAt 𝓘(ℝ, F) b).left_inv hbc)
  rw [mfderiv_eq_fderiv] at hc
  have hc' : fderiv ℝ ((extChartAt 𝓘(ℝ, F) a) ∘ (extChartAt 𝓘(ℝ, F) b).symm)
      (extChartAt 𝓘(ℝ, F) b z) =
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) a)
        ((extChartAt 𝓘(ℝ, F) b).symm (extChartAt 𝓘(ℝ, F) b z))).comp
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) b).symm
        (extChartAt 𝓘(ℝ, F) b z)) := by
    convert! hc using 1
  rw [(extChartAt 𝓘(ℝ, F) b).left_inv hbc] at hc'
  rw [chartDifferential_inverse (F := F) b z hb]
  exact hc'.symm

def fixedTangentOverlap (a b : N) : Set F :=
  (extChartAt 𝓘(ℝ, F) a).target ∩ (extChartAt 𝓘(ℝ, F) a).symm ⁻¹' (chartAt F b).source

theorem fixedTangentOverlap_open (a b : N) : IsOpen (fixedTangentOverlap (F := F) a b) := by
  simpa only [fixedTangentOverlap, mfld_simps] using
    (chartAt F a).symm.isOpen_inter_preimage (chartAt F b).open_source

theorem fixedTangentTransition_smooth (a b : N) :
    ContDiffOn ℝ ∞ ((extChartAt 𝓘(ℝ, F) b) ∘ (extChartAt 𝓘(ℝ, F) a).symm)
      (fixedTangentOverlap (F := F) a b) := by
  apply ContMDiffOn.contDiffOn
  exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, F)) (x := b)).comp
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, F)) (x := a)).mono inter_subset_left)
    (fun _ hu => hu.2)

/-- The fixed ambient tangent-coordinate change is smooth as a function of the ambient point. -/
theorem chartDifferential_transition_smooth (a b : N) :
    ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F →L[ℝ] F) ∞
      (fun z => (chartDifferential (F := F) a z).comp (chartDifferential (F := F) b z).inverse)
      ((chartAt F a).source ∩ (chartAt F b).source) := by
  have hd := (fixedTangentTransition_smooth (F := F) b a).fderiv_of_isOpen
    (fixedTangentOverlap_open (F := F) b a) (m := ∞) (by simp)
  have hb := (contMDiffOn_extChartAt (I := 𝓘(ℝ, F)) (n := ∞) (x := b)).mono
    (show (chartAt F a).source ∩ (chartAt F b).source ⊆ (chartAt F b).source from
      inter_subset_right)
  refine (hd.contMDiffOn.comp hb ?_).congr ?_
  · intro z hz
    have hbc : z ∈ (extChartAt 𝓘(ℝ, F) b).source := by
      simpa only [extChartAt_source] using hz.2
    refine ⟨(extChartAt 𝓘(ℝ, F) b).map_source hbc, ?_⟩
    change (extChartAt 𝓘(ℝ, F) b).symm (extChartAt 𝓘(ℝ, F) b z) ∈ (chartAt F a).source
    rw [(extChartAt 𝓘(ℝ, F) b).left_inv hbc]
    exact hz.1
  · intro z hz
    exact chartDifferential_transition (F := F) a b z hz.1 hz.2

end FixedTangentTransitions

section ActualOriginal
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Geometry.SurfaceLocalGeometry
local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2
local notation "I4" => 𝓡 4
open SourceActualTwoCapDivisor001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045ReadbackV2
universe u
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open SourceActualIncomingBallNative001 SourceNativeComplexCover
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031060
open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 Geometry.GG02.FullFamily809
open Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013.ASDGeometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031062
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031063
open Geometry.GG02.Outgoing809
open SourceCapBranchedCarrier SourceActualCapCyclicCover SourceActualCapNormalCharts
open GP031057 GP031065 GP031061
variable (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
variable (D7 : GG07Data x d n S hn)
local instance : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion


open GP031067Consumer GP041070

/-- A complement at the original point, used only to fix constant local columns.
The quotient itself remains the original tangent-image quotient. -/
def actualAdaptedBlock (P : GP03Data x d n S hn D7)
    (y : OriginalSigma x d S.completion) : (V2 × V2) ≃L[ℝ] V4 := by
  let e : V2 ≃ₗ[ℝ] physicalNormalFiber x d n S y :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [physicalNormal_rank_two x d n S hn D7 P y]
      simp)
  exact (((LinearEquiv.refl ℝ V2).prodCongr e).trans
    (tangentNormalSplitting x d n S hn D7 P y)).toContinuousLinearEquiv

theorem actualAdaptedBlock_first (P : GP03Data x d n S hn D7)
    (y : OriginalSigma x d S.completion) (v : V2) :
    actualAdaptedBlock x d n S hn D7 P y (v, 0) =
      mfderiv (𝓡 2) (𝓡 4)
        (Subtype.val : OriginalSigma x d S.completion → ActualTwoCapAttachment x d S.completion)
        y v := by
  simp [actualAdaptedBlock, tangentNormalSplitting_apply]

/-- Exact local linear coordinates on the original physical fiber at the anchor point. -/
def actualAnchorCoordinates (P : GP03Data x d n S hn D7)
    (y : OriginalSigma x d S.completion) : physicalNormalFiber x d n S y ≃ₗ[ℝ] V2 :=
  adaptedQuotientCoordinates
    (mfderiv (𝓡 2) (𝓡 4)
      (Subtype.val : OriginalSigma x d S.completion → ActualTwoCapAttachment x d S.completion)
      y).toLinearMap
    (LinearEquiv.refl ℝ V2)
    (actualAdaptedBlock x d n S hn D7 P y).toLinearEquiv
    (LinearEquiv.refl ℝ V4)
    (actualAdaptedBlock_first x d n S hn D7 P y)

@[simp] theorem actualAnchorCoordinates_projection (P : GP03Data x d n S hn D7)
    (y : OriginalSigma x d S.completion) (v : V4) :
    actualAnchorCoordinates x d n S hn D7 P y (physicalNormalProjection x d n S y v) =
      ((actualAdaptedBlock x d n S hn D7 P y).symm v).2 := rfl

def actualFixedMap (y₀ : OriginalSigma x d S.completion) : V2 → V4 :=
  fixedChartMap (E := V2) (F := V4)
    (Subtype.val : OriginalSigma x d S.completion → ActualTwoCapAttachment x d S.completion) y₀

def actualFixedDomain (y₀ : OriginalSigma x d S.completion) : Set V2 :=
  fixedChartDomain (E := V2) (F := V4)
    (Subtype.val : OriginalSigma x d S.completion → ActualTwoCapAttachment x d S.completion) y₀

theorem actualFixedDomain_open (P : GP03Data x d n S hn D7)
    (y₀ : OriginalSigma x d S.completion) : IsOpen (actualFixedDomain x d n S y₀) := by
  letI := P.closedSurface.2.1
  letI := actualOrdinaryIsManifold x d S.completion
    (GP031044Record.actual_same_completion x d n S)
  exact fixedChartDomain_open P.closedSurface.2.2.1 y₀

theorem actualFixedDerivative_smooth (P : GP03Data x d n S hn D7)
    (y₀ : OriginalSigma x d S.completion) :
    ContDiffOn ℝ ∞ (fderiv ℝ (actualFixedMap x d n S y₀))
      (actualFixedDomain x d n S y₀) := by
  letI := P.closedSurface.2.1
  letI := actualOrdinaryIsManifold x d S.completion
    (GP031044Record.actual_same_completion x d n S)
  exact fixedChartDerivative_contDiffOn P.closedSurface.2.2.1 y₀

def actualConstantComplement (P : GP03Data x d n S hn D7)
    (y₀ : OriginalSigma x d S.completion) : V2 →L[ℝ] V4 :=
  (actualAdaptedBlock x d n S hn D7 P y₀).toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ V2 V2)

/-- The original inclusion produces a smooth invertible adapted block on an open
coordinate neighborhood. No local-normal-frame hypothesis is supplied. -/
theorem actual_exists_open_complement (P : GP03Data x d n S hn D7)
    (y₀ : OriginalSigma x d S.completion) :
    ∃ V : Set V2, IsOpen V ∧ extChartAt (𝓡 2) y₀ y₀ ∈ V ∧
      V ⊆ actualFixedDomain x d n S y₀ ∧
      (∀ u ∈ V, (blockMap (fderiv ℝ (actualFixedMap x d n S y₀) u)
        (actualConstantComplement x d n S hn D7 P y₀)).IsInvertible) ∧
      ContDiffOn ℝ ∞ (fun u => (blockMap (fderiv ℝ (actualFixedMap x d n S y₀) u)
        (actualConstantComplement x d n S hn D7 P y₀)).inverse) V := by
  letI := P.closedSurface.2.1
  letI := actualOrdinaryIsManifold x d S.completion
    (GP031044Record.actual_same_completion x d n S)
  have hf := P.closedSurface.2.2.1
  have hanchor : extChartAt (𝓡 2) y₀ y₀ ∈ actualFixedDomain x d n S y₀ :=
    ⟨y₀, fixedChartSource_anchor (E := V2) (F := V4) _ y₀, rfl⟩
  have hfirst (v : V2) : actualAdaptedBlock x d n S hn D7 P y₀ (v, 0) =
      fderiv ℝ (actualFixedMap x d n S y₀) (extChartAt (𝓡 2) y₀ y₀) v := by
    rw [actualAdaptedBlock_first]
    exact congrArg (fun A : V2 →L[ℝ] V4 => A v)
      (fixedChartDerivative_anchor hf y₀).symm
  obtain ⟨V, hV, hv, hsub, hi⟩ := exists_open_complement
    (actualFixedDomain_open x d n S hn D7 P y₀)
    (actualFixedDerivative_smooth x d n S hn D7 P y₀) hanchor
    (actualAdaptedBlock x d n S hn D7 P y₀) hfirst
  refine ⟨V, hV, hv, hsub, hi, ?_⟩
  exact blockInverse_contDiffOn
    ((actualFixedDerivative_smooth x d n S hn D7 P y₀).mono hsub)
    (actualConstantComplement x d n S hn D7 P y₀) hi

/-- Data chosen from the proven original-inclusion complement neighborhood. -/
abbrev ActualNormalPatch (P : GP03Data x d n S hn D7)
    (y₀ : OriginalSigma x d S.completion) :=
  SmoothComplementPatch (fderiv ℝ (actualFixedMap x d n S y₀))
    (actualConstantComplement x d n S hn D7 P y₀)
    (actualFixedDomain x d n S y₀) (extChartAt (𝓡 2) y₀ y₀)

def actualNormalPatch (P : GP03Data x d n S hn D7)
    (y₀ : OriginalSigma x d S.completion) : ActualNormalPatch x d n S hn D7 P y₀ :=
  let h := actual_exists_open_complement x d n S hn D7 P y₀
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.1,
    h.choose_spec.2.2.2.1⟩

def actualBaseChange (y₀ y : OriginalSigma x d S.completion) : V2 →L[ℝ] V2 :=
  mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) y₀) y

def actualAmbientChange (y₀ y : OriginalSigma x d S.completion) : V4 →L[ℝ] V4 :=
  mfderiv (𝓡 4) (𝓡 4) (extChartAt (𝓡 4) y₀.val) y.val

theorem actualBaseChange_invertible (P : GP03Data x d n S hn D7)
    (y₀ y : OriginalSigma x d S.completion) (hy : y ∈ (chartAt V2 y₀).source) :
    (actualBaseChange x d n S y₀ y).IsInvertible := by
  letI := P.closedSurface.2.1
  exact isInvertible_mfderiv_extChartAt (I := 𝓡 2)
    (by simpa only [extChartAt_source] using hy)

theorem actualAmbientChange_invertible (P : GP03Data x d n S hn D7)
    (y₀ y : OriginalSigma x d S.completion) (hy : y.val ∈ (chartAt V4 y₀.val).source) :
    (actualAmbientChange x d n S y₀ y).IsInvertible := by
  letI := actualOrdinaryIsManifold x d S.completion
    (GP031044Record.actual_same_completion x d n S)
  exact isInvertible_mfderiv_extChartAt (I := 𝓡 4)
    (by simpa only [extChartAt_source] using hy)

namespace ActualNormalPatch
variable {x d n S hn D7} {P : GP03Data x d n S hn D7}
  {y₀ : OriginalSigma x d S.completion}

def source (p : ActualNormalPatch x d n S hn D7 P y₀) : Set (OriginalSigma x d S.completion) :=
  fixedChartSource (E := V2) (F := V4)
    (Subtype.val : OriginalSigma x d S.completion → ActualTwoCapAttachment x d S.completion) y₀ ∩
    ((chartAt V2 y₀).source ∩ (chartAt V2 y₀) ⁻¹' p.domain)

theorem source_open (p : ActualNormalPatch x d n S hn D7 P y₀) : IsOpen p.source := by
  letI := P.closedSurface.2.1
  letI := actualOrdinaryIsManifold x d S.completion
    (GP031044Record.actual_same_completion x d n S)
  exact (fixedChartSource_open P.closedSurface.2.2.1 y₀).inter
    ((chartAt V2 y₀).isOpen_inter_preimage p.domain_open)

theorem source_anchor (p : ActualNormalPatch x d n S hn D7 P y₀) : y₀ ∈ p.source := by
  exact ⟨⟨mem_chart_source V2 y₀, mem_chart_source V4 y₀.val⟩,
    mem_chart_source V2 y₀, p.anchor_mem⟩

def block (p : ActualNormalPatch x d n S hn D7 P y₀)
    (y : OriginalSigma x d S.completion) : (V2 × V2) →L[ℝ] V4 :=
  blockMap (fderiv ℝ (actualFixedMap x d n S y₀) (extChartAt (𝓡 2) y₀ y))
    (actualConstantComplement x d n S hn D7 P y₀)

theorem block_invertible_at (p : ActualNormalPatch x d n S hn D7 P y₀)
    (y : OriginalSigma x d S.completion) (hy : y ∈ p.source) : (p.block y).IsInvertible :=
  p.block_invertible _ hy.2.2

theorem block_first (p : ActualNormalPatch x d n S hn D7 P y₀)
    (y : OriginalSigma x d S.completion) (hy : y ∈ p.source) (v : V2) :
    p.block y (actualBaseChange x d n S y₀ y v, 0) =
      actualAmbientChange x d n S y₀ y
        (mfderiv (𝓡 2) (𝓡 4)
          (Subtype.val : OriginalSigma x d S.completion → ActualTwoCapAttachment x d S.completion) y v) := by
  letI := P.closedSurface.2.1
  letI := actualOrdinaryIsManifold x d S.completion
    (GP031044Record.actual_same_completion x d n S)
  have h := fixedChartDerivative_readback P.closedSurface.2.2.1 y₀ hy.1
  change blockMap _ _ (_, 0) = _
  simp only [blockMap_apply, map_zero, add_zero]
  exact congrArg (fun A : V2 →L[ℝ] V4 => A v) h

/-- The exact quotient frame over this original-surface neighborhood. -/
def frameOn (p : ActualNormalPatch x d n S hn D7 P y₀)
    (y : OriginalSigma x d S.completion) (hy : y ∈ p.source) :
    physicalNormalFiber x d n S y ≃ₗ[ℝ] V2 := by
  let SB := invertibleEquiv (actualBaseChange x d n S y₀ y)
    (actualBaseChange_invertible x d n S hn D7 P y₀ y hy.1.1)
  let RB := invertibleEquiv (actualAmbientChange x d n S y₀ y)
    (actualAmbientChange_invertible x d n S hn D7 P y₀ y hy.1.2)
  let BB := invertibleEquiv (p.block y) (p.block_invertible_at y hy)
  refine adaptedQuotientCoordinates
    (mfderiv (𝓡 2) (𝓡 4)
      (Subtype.val : OriginalSigma x d S.completion → ActualTwoCapAttachment x d S.completion)
      y).toLinearMap SB.toLinearEquiv BB.toLinearEquiv RB.toLinearEquiv ?_
  intro v
  change BB (SB v, 0) = RB _
  simp only [BB, SB, RB, invertibleEquiv_apply]
  exact p.block_first y hy v

theorem frameOn_projection (p : ActualNormalPatch x d n S hn D7 P y₀)
    (y : OriginalSigma x d S.completion) (hy : y ∈ p.source) (v : V4) :
    p.frameOn y hy (physicalNormalProjection x d n S y v) =
      ((p.block y).inverse (actualAmbientChange x d n S y₀ y v)).2 := by
  change ((invertibleEquiv (p.block y) (p.block_invertible_at y hy)).symm
    (invertibleEquiv (actualAmbientChange x d n S y₀ y)
      (actualAmbientChange_invertible x d n S hn D7 P y₀ y hy.1.2) v)).2 = _
  simp only [invertibleEquiv_symm_apply, invertibleEquiv_apply]

/-- Only the values off the patch are extended arbitrarily; the original fibers are unchanged. -/
def frame (p : ActualNormalPatch x d n S hn D7 P y₀)
    (y : OriginalSigma x d S.completion) : physicalNormalFiber x d n S y ≃ₗ[ℝ] V2 := by
  classical
  exact if hy : y ∈ p.source then p.frameOn y hy else actualAnchorCoordinates x d n S hn D7 P y

theorem frame_projection (p : ActualNormalPatch x d n S hn D7 P y₀)
    (y : OriginalSigma x d S.completion) (hy : y ∈ p.source) (v : V4) :
    p.frame y (physicalNormalProjection x d n S y v) =
      ((p.block y).inverse (actualAmbientChange x d n S y₀ y v)).2 := by
  rw [frame, dif_pos hy]
  exact p.frameOn_projection y hy v

/-- The inverse quotient frame has the actual fixed-complement ambient lift. -/
theorem frame_symm (p : ActualNormalPatch x d n S hn D7 P y₀)
    (y : OriginalSigma x d S.completion) (hy : y ∈ p.source) (w : V2) :
    (p.frame y).symm w = physicalNormalProjection x d n S y
      ((actualAmbientChange x d n S y₀ y).inverse
        (actualConstantComplement x d n S hn D7 P y₀ w)) := by
  apply (p.frame y).injective
  rw [LinearEquiv.apply_symm_apply, p.frame_projection y hy]
  rw [(actualAmbientChange_invertible x d n S hn D7 P y₀ y hy.1.2).self_apply_inverse]
  have h : p.block y (0, w) = actualConstantComplement x d n S hn D7 P y₀ w := by
    simp [block]
  rw [← h, (p.block_invertible_at y hy).inverse_apply_self]

/-- The exact frame is continuous for the original quotient topology. -/
theorem frame_continuous (p : ActualNormalPatch x d n S hn D7 P y₀)
    (y : OriginalSigma x d S.completion) (hy : y ∈ p.source) :
    Continuous (p.frame y) := by
  apply (actualTangentPlane x d n S y).isQuotientMap_mkQ.continuous_iff.mpr
  change Continuous (fun v : V4 => p.frame y (physicalNormalProjection x d n S y v))
  simp_rw [p.frame_projection y hy]
  exact (ContinuousLinearMap.snd ℝ V2 V2).continuous.comp
    ((p.block y).inverse.continuous.comp (actualAmbientChange x d n S y₀ y).continuous)

/-- Its inverse is continuous through the original quotient projection. -/
theorem frame_symm_continuous (p : ActualNormalPatch x d n S hn D7 P y₀)
    (y : OriginalSigma x d S.completion) (hy : y ∈ p.source) :
    Continuous (p.frame y).symm := by
  have hc := ((actualTangentPlane x d n S y).continuous_mkQ.comp
    (actualAmbientChange x d n S y₀ y).inverse.continuous).comp
    (actualConstantComplement x d n S hn D7 P y₀).continuous
  exact hc.congr (fun w => (p.frame_symm y hy w).symm)

/-- A local homeomorphism of each original quotient fiber with its model fiber. -/
def continuousFrame (p : ActualNormalPatch x d n S hn D7 P y₀)
    (y : OriginalSigma x d S.completion) (hy : y ∈ p.source) :
    physicalNormalFiber x d n S y ≃L[ℝ] V2 :=
  { p.frame y with
    continuous_toFun := p.frame_continuous y hy
    continuous_invFun := p.frame_symm_continuous y hy }


/-- Exact overlap formula for two frames of the same literal physical quotient. -/
theorem frame_change_apply {z₀ : OriginalSigma x d S.completion}
    (p : ActualNormalPatch x d n S hn D7 P y₀)
    (q : ActualNormalPatch x d n S hn D7 P z₀)
    (y : OriginalSigma x d S.completion) (hy : y ∈ p.source) (hz : y ∈ q.source) (w : V2) :
    p.frame y ((q.frame y).symm w) =
      ((p.block y).inverse (actualAmbientChange x d n S y₀ y
        ((actualAmbientChange x d n S z₀ y).inverse
          (actualConstantComplement x d n S hn D7 P z₀ w)))).2 := by
  rw [q.frame_symm y hz, p.frame_projection y hy]


/-- The inverse adapted block varies smoothly in the original surface. -/
theorem block_inverse_contMDiffOn (p : ActualNormalPatch x d n S hn D7 P y₀) :
    ContMDiffOn (𝓡 2) 𝓘(ℝ, V4 →L[ℝ] (V2 × V2)) ∞
      (fun y => (p.block y).inverse) p.source := by
  letI := P.closedSurface.2.1
  have h := blockInverse_contDiffOn
    ((actualFixedDerivative_smooth x d n S hn D7 P y₀).mono p.domain_subset)
    (actualConstantComplement x d n S hn D7 P y₀) p.block_invertible
  exact h.contMDiffOn.comp
    ((contMDiffOn_extChartAt (I := 𝓡 2) (x := y₀)).mono (fun _ hy => hy.1.1))
    (fun _ hy => hy.2.2)

def frameChange {z₀ : OriginalSigma x d S.completion}
    (p : ActualNormalPatch x d n S hn D7 P y₀)
    (q : ActualNormalPatch x d n S hn D7 P z₀)
    (y : OriginalSigma x d S.completion) : V2 →L[ℝ] V2 :=
  ((q.frame y).symm.trans (p.frame y)).toContinuousLinearEquiv

/-- Smooth compatibility of the actual physical-normal quotient frames. -/
theorem frame_change_contMDiffOn {z₀ : OriginalSigma x d S.completion}
    (p : ActualNormalPatch x d n S hn D7 P y₀)
    (q : ActualNormalPatch x d n S hn D7 P z₀) :
    ContMDiffOn (𝓡 2) 𝓘(ℝ, V2 →L[ℝ] V2) ∞
      (p.frameChange q) (p.source ∩ q.source) := by
  letI := P.closedSurface.2.1
  letI := actualOrdinaryIsManifold x d S.completion
    (GP031044Record.actual_same_completion x d n S)
  have hR : ContMDiffOn (𝓡 2) 𝓘(ℝ, V4 →L[ℝ] V4) ∞
      (fun y => (actualAmbientChange x d n S y₀ y).comp
        (actualAmbientChange x d n S z₀ y).inverse) (p.source ∩ q.source) :=
    (chartDifferential_transition_smooth (F := V4) y₀.val z₀.val).comp
      P.closedSurface.2.2.1.contMDiffOn (fun _ hy => ⟨hy.1.1.2, hy.2.1.2⟩)
  have hQ : ContMDiffOn (𝓡 2) 𝓘(ℝ, V2 →L[ℝ] V4) ∞
      (fun _ : OriginalSigma x d S.completion => actualConstantComplement x d n S hn D7 P z₀)
      (p.source ∩ q.source) := contMDiffOn_const
  have hS : ContMDiffOn (𝓡 2) 𝓘(ℝ, (V2 × V2) →L[ℝ] V2) ∞
      (fun _ : OriginalSigma x d S.completion => ContinuousLinearMap.snd ℝ V2 V2)
      (p.source ∩ q.source) := contMDiffOn_const
  refine (hS.clm_comp ((p.block_inverse_contMDiffOn.mono inter_subset_left).clm_comp
    (hR.clm_comp hQ))).congr ?_
  intro y hy
  apply ContinuousLinearMap.ext
  intro w
  exact p.frame_change_apply q y hy.1 hy.2 w


end ActualNormalPatch

/-- A smooth local frame cover constructed on the literal original physical quotient bundle. -/
def actualFrameCover (P : GP03Data x d n S hn D7) :
    TE09.SmoothFrameCover (physicalNormalFiber x d n S : OriginalSigma x d S.completion → Type _) := by
  letI := P.closedSurface.2.1
  exact {
    Index := OriginalSigma x d S.completion
    source := fun y₀ => (actualNormalPatch x d n S hn D7 P y₀).source
    source_open := fun y₀ => (actualNormalPatch x d n S hn D7 P y₀).source_open
    frame := fun y₀ => (actualNormalPatch x d n S hn D7 P y₀).frame
    cover := by
      intro y _
      exact mem_iUnion.mpr ⟨y, (actualNormalPatch x d n S hn D7 P y).source_anchor⟩
    change_smooth := fun y₀ z₀ =>
      (actualNormalPatch x d n S hn D7 P y₀).frame_change_contMDiffOn
        (actualNormalPatch x d n S hn D7 P z₀)
  }

end ActualOriginal

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09PhysicalNormal

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09PhysicalNormal.actualFrameCover
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09PhysicalNormal.ActualNormalPatch.continuousFrame
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09PhysicalNormal.ActualNormalPatch.frame_change_contMDiffOn
