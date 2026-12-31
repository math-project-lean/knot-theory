import KnotHolonomy.Geometry.RadialDiskReparametrization
import KnotHolonomy.Geometry.ImmersedDiskBoundarySeparation
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Actual map, determinant and image transport under source diffeomorphisms
and positive ambient scaling. Exact interior-image transport requires strict
interior coverage of old coincidence sources; mere closed-image coverage can
place an old source on the new boundary and remove its interior-counted image.
No boundary/collar or classical disk-class comparison is asserted here. -/

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff EuclideanSpace InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace KnotHolonomy.Geometry.ImmersedDiskReparametrization
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.DoublePointTransversality
open KnotHolonomy.Geometry.RadialDiskReparametrization

/-- Actual standard source-coordinate matrix of an actual real tangent map. -/
def sourceMatrix (P : E2 →L[ℝ] E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => P (basis2 j) i

/-- Actual independent source-coordinate changes on the two actual sheets. -/
def sourceBlocks (P Q : E2 →L[ℝ] E2) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.reindex (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) finSumFinEquiv
    (Matrix.fromBlocks (sourceMatrix P) 0 0 (sourceMatrix Q))

theorem sourceBlocks_eq (P Q : E2 →L[ℝ] E2) : sourceBlocks P Q =
    !![sourceMatrix P 0 0, sourceMatrix P 0 1, 0, 0;
       sourceMatrix P 1 0, sourceMatrix P 1 1, 0, 0;
       0, 0, sourceMatrix Q 0 0, sourceMatrix Q 0 1;
       0, 0, sourceMatrix Q 1 0, sourceMatrix Q 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem sourceBlocks_det (P Q : E2 →L[ℝ] E2) :
    (sourceBlocks P Q).det = (sourceMatrix P).det * (sourceMatrix Q).det := by
  unfold sourceBlocks
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

/-- Literal multiplication of the actual four tangent columns by the actual
two independent two-dimensional source matrices. -/
theorem tangentMatrix_comp (A B : E2 →L[ℝ] E4) (P Q : E2 →L[ℝ] E2) :
    tangentMatrix (A.comp P) (B.comp Q) = tangentMatrix A B * sourceBlocks P Q := by
  rw [sourceBlocks_eq]
  ext i j
  fin_cases j
  · change A (P (basis2 0)) i = _
    rw [tangentMap_apply_eq_coordinates A (P (basis2 0))]
    simp [tangentMatrix, Matrix.mul_apply, Fin.sum_univ_succ, sourceMatrix]
    ring
  · change A (P (basis2 1)) i = _
    rw [tangentMap_apply_eq_coordinates A (P (basis2 1))]
    simp [tangentMatrix, Matrix.mul_apply, Fin.sum_univ_succ, sourceMatrix]
    ring
  · change B (Q (basis2 0)) i = _
    rw [tangentMap_apply_eq_coordinates B (Q (basis2 0))]
    simp [tangentMatrix, Matrix.mul_apply, Fin.sum_univ_succ, sourceMatrix]
    ring
  · change B (Q (basis2 1)) i = _
    rw [tangentMap_apply_eq_coordinates B (Q (basis2 1))]
    simp [tangentMatrix, Matrix.mul_apply, Fin.sum_univ_succ, sourceMatrix]
    ring

theorem tangentMatrix_comp_det (A B : E2 →L[ℝ] E4) (P Q : E2 →L[ℝ] E2) :
    (tangentMatrix (A.comp P) (B.comp Q)).det =
      (tangentMatrix A B).det * (sourceMatrix P).det * (sourceMatrix Q).det := by
  rw [tangentMatrix_comp, Matrix.det_mul, sourceBlocks_det]
  ring

theorem tangentMatrix_smul (scale : ℝ) (A B : E2 →L[ℝ] E4) :
    tangentMatrix (scale • A) (scale • B) = scale • tangentMatrix A B := by
  ext i j
  fin_cases j <;> rfl

/-- Positive target scaling and the literal original map after the actual source change. -/
def reparametrizedMap (scale : ℝ) (f : E2 → E4) (H : E2 ≃ₘ[ℝ] E2) : E2 → E4 :=
  fun p => scale • f (H p)

theorem reparametrizedMap_smooth (scale : ℝ) (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    (H : E2 ≃ₘ[ℝ] E2) : ContDiff ℝ ∞ (reparametrizedMap scale f H) :=
  (hf.comp H.contDiff).const_smul scale

theorem reparametrizedMap_fderiv (scale : ℝ) (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    (H : E2 ≃ₘ[ℝ] E2) (p : E2) :
    fderiv ℝ (reparametrizedMap scale f H) p =
      scale • (fderiv ℝ f (H p)).comp (fderiv ℝ H p) := by
  convert! (((hf.differentiable (by simp) (H p)).hasFDerivAt.comp p
    (H.contDiff.differentiable (by simp) p).hasFDerivAt).const_smul scale).fderiv using 1

/-- Exact actual shared determinant multiplication, with target scaling scale^4
and both actual source Jacobians. No determinant sign or count equality is assumed. -/
theorem reparametrizedMap_doublePointDeterminant (scale : ℝ) (f : E2 → E4)
    (hf : ContDiff ℝ ∞ f) (H : E2 ≃ₘ[ℝ] E2) (p q : E2) :
    doublePointDeterminant (reparametrizedMap scale f H) p q =
      scale ^ 4 * doublePointDeterminant f (H p) (H q) * sourceJacobian H p *
        sourceJacobian H q := by
  change (tangentMatrix (fderiv ℝ (reparametrizedMap scale f H) p)
    (fderiv ℝ (reparametrizedMap scale f H) q)).det = _
  rw [reparametrizedMap_fderiv scale f hf H p, reparametrizedMap_fderiv scale f hf H q,
    tangentMatrix_smul, Matrix.det_smul, tangentMatrix_comp_det]
  simp only [Fintype.card_fin]
  change scale ^ 4 * (doublePointDeterminant f (H p) (H q) * sourceJacobian H p *
    sourceJacobian H q) = _
  ring

/-- A genuine global homeomorphism preserving the closed disk also preserves
its actual interior, by openness and the actual interior of a Euclidean closed ball. -/
theorem image_interiorD2_subset (H : E2 ≃ₘ[ℝ] E2)
    (hClosed : H '' closedD2 ⊆ closedD2) : H '' interiorD2 ⊆ interiorD2 := by
  have hInterior : interior closedD2 = interiorD2 := by
    exact interior_closedBall (0 : E2) (by norm_num : (1 : ℝ) ≠ 0)
  have hImage : H '' interior closedD2 = interior (H '' closedD2) :=
    H.toHomeomorph.image_interior closedD2
  rw [← hInterior, hImage]
  exact interior_mono hClosed

/-- The actual source pairs whose images coincide, with both sources in the actual interior. -/
def interiorDoublePairs (f : E2 → E4) : Set (E2 × E2) :=
  {p | p.1 ∈ interiorD2 ∧ p.2 ∈ interiorD2 ∧ p.1 ≠ p.2 ∧ f p.1 = f p.2}

/-- Actual ordered pairs additionally having positive actual shared determinant. -/
def interiorPositivePairs (f : E2 → E4) : Set (E2 × E2) :=
  {p | p ∈ interiorDoublePairs f ∧ 0 < doublePointDeterminant f p.1 p.2}

/-- The literal actual inverse source change on actual ordered pairs. -/
def pairReparametrization (H : E2 ≃ₘ[ℝ] E2) : E2 × E2 → E2 × E2 :=
  fun p => (H.symm p.1, H.symm p.2)

theorem mem_image_interiorD2_iff (H : E2 ≃ₘ[ℝ] E2) (p : E2) :
    p ∈ H '' interiorD2 ↔ H.symm p ∈ interiorD2 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa only [H.symm_apply_apply] using hq
  · intro hp
    exact ⟨H.symm p, hp, H.apply_symm_apply p⟩

/-- Exact actual ordered-pair transport. Strict old-source interior coverage
prevents old interior double sources from moving to the new source boundary. -/
theorem reparametrizedMap_interiorDoublePairs (scale : ℝ) (hscale : 0 < scale)
    (f : E2 → E4) (H : E2 ≃ₘ[ℝ] E2)
    (hClosed : H '' closedD2 ⊆ closedD2)
    (hCover : ∀ p ∈ interiorD2, ∀ q ∈ interiorD2, p ≠ q → f p = f q →
      p ∈ H '' interiorD2 ∧ q ∈ H '' interiorD2) :
    interiorDoublePairs (reparametrizedMap scale f H) =
      pairReparametrization H '' interiorDoublePairs f := by
  ext p
  constructor
  · rintro ⟨hp, hq, hne, heq⟩
    refine ⟨(H p.1, H p.2), ⟨image_interiorD2_subset H hClosed ⟨p.1, hp, rfl⟩,
      image_interiorD2_subset H hClosed ⟨p.2, hq, rfl⟩, H.injective.ne hne, ?_⟩, ?_⟩
    · exact smul_right_injective E4 hscale.ne' heq
    · exact Prod.ext (H.symm_apply_apply p.1) (H.symm_apply_apply p.2)
  · rintro ⟨p, ⟨hp, hq, hne, heq⟩, rfl⟩
    obtain ⟨hpCover, hqCover⟩ := hCover p.1 hp p.2 hq hne heq
    refine ⟨(mem_image_interiorD2_iff H p.1).mp hpCover,
      (mem_image_interiorD2_iff H p.2).mp hqCover, H.symm.injective.ne hne, ?_⟩
    change scale • f (H (H.symm p.1)) = scale • f (H (H.symm p.2))
    rw [H.apply_symm_apply, H.apply_symm_apply, heq]

/-- Positive scaling and two positive actual source Jacobians preserve the
actual determinant sign, without assuming sign or count equality. -/
theorem reparametrizedMap_doublePointDeterminant_pos_iff (scale : ℝ) (hscale : 0 < scale)
    (f : E2 → E4) (hf : ContDiff ℝ ∞ f) (H : E2 ≃ₘ[ℝ] E2)
    (hJac : ∀ p, 0 < sourceJacobian H p) (p q : E2) :
    0 < doublePointDeterminant (reparametrizedMap scale f H) p q ↔
      0 < doublePointDeterminant f (H p) (H q) := by
  rw [reparametrizedMap_doublePointDeterminant scale f hf H p q]
  have hFactor : 0 < scale ^ 4 * sourceJacobian H p * sourceJacobian H q :=
    mul_pos (mul_pos (pow_pos hscale 4) (hJac p)) (hJac q)
  have hEq : scale ^ 4 * doublePointDeterminant f (H p) (H q) * sourceJacobian H p *
      sourceJacobian H q = (scale ^ 4 * sourceJacobian H p * sourceJacobian H q) *
        doublePointDeterminant f (H p) (H q) := by ring
  rw [hEq]
  exact mul_pos_iff_of_pos_left hFactor

theorem reparametrizedMap_doublePointDeterminant_ne_zero_iff (scale : ℝ) (hscale : 0 < scale)
    (f : E2 → E4) (hf : ContDiff ℝ ∞ f) (H : E2 ≃ₘ[ℝ] E2)
    (hJac : ∀ p, 0 < sourceJacobian H p) (p q : E2) :
    doublePointDeterminant (reparametrizedMap scale f H) p q ≠ 0 ↔
      doublePointDeterminant f (H p) (H q) ≠ 0 := by
  rw [reparametrizedMap_doublePointDeterminant scale f hf H p q]
  constructor
  · intro h hOld
    apply h
    rw [hOld, mul_zero, zero_mul, zero_mul]
  · intro hOld
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hscale.ne') hOld)
      (hJac p).ne') (hJac q).ne'

/-- Exact actual positive ordered-pair transport, with the actual chain-rule
sign calculation supplying both directions. -/
theorem reparametrizedMap_interiorPositivePairs (scale : ℝ) (hscale : 0 < scale)
    (f : E2 → E4) (hf : ContDiff ℝ ∞ f) (H : E2 ≃ₘ[ℝ] E2)
    (hJac : ∀ p, 0 < sourceJacobian H p)
    (hClosed : H '' closedD2 ⊆ closedD2)
    (hCover : ∀ p ∈ interiorD2, ∀ q ∈ interiorD2, p ≠ q → f p = f q →
      p ∈ H '' interiorD2 ∧ q ∈ H '' interiorD2) :
    interiorPositivePairs (reparametrizedMap scale f H) =
      pairReparametrization H '' interiorPositivePairs f := by
  have hPairs := reparametrizedMap_interiorDoublePairs scale hscale f H hClosed hCover
  ext p
  constructor
  · rintro ⟨hp, hpos⟩
    obtain ⟨q, hq, heq⟩ := (Set.ext_iff.mp hPairs p).mp hp
    rcases heq with rfl
    refine ⟨q, ⟨hq, ?_⟩, rfl⟩
    have hOld := (reparametrizedMap_doublePointDeterminant_pos_iff scale hscale f hf H
      hJac (H.symm q.1) (H.symm q.2)).mp hpos
    simpa only [H.apply_symm_apply] using hOld
  · rintro ⟨q, ⟨hq, hpos⟩, rfl⟩
    refine ⟨(Set.ext_iff.mp hPairs _).mpr ⟨q, hq, rfl⟩, ?_⟩
    apply (reparametrizedMap_doublePointDeterminant_pos_iff scale hscale f hf H hJac
      (H.symm q.1) (H.symm q.2)).mpr
    simpa only [H.apply_symm_apply] using hpos

/-- The frozen actual image definition is literally the image of actual pairs. -/
theorem doubleImages_eq_image_interiorDoublePairs (f : E2 → E4) :
    doubleImages f = (fun p : E2 × E2 => f p.1) '' interiorDoublePairs f := by
  ext y
  constructor
  · rintro ⟨p, hp, q, hq, hpq, hpy, hqy⟩
    exact ⟨(p, q), ⟨hp, hq, hpq, hpy.trans hqy.symm⟩, hpy⟩
  · rintro ⟨⟨p, q⟩, ⟨hp, hq, hpq, heq⟩, hpy⟩
    exact ⟨p, hp, q, hq, hpq, hpy, heq.symm.trans hpy⟩

theorem positiveDoubleImages_eq_image_interiorPositivePairs (f : E2 → E4) :
    positiveDoubleImages f = (fun p : E2 × E2 => f p.1) '' interiorPositivePairs f := by
  ext y
  constructor
  · rintro ⟨p, hp, q, hq, hpq, hpy, hqy, hpos⟩
    exact ⟨(p, q), ⟨⟨hp, hq, hpq, hpy.trans hqy.symm⟩, hpos⟩, hpy⟩
  · rintro ⟨⟨p, q⟩, ⟨⟨hp, hq, hpq, heq⟩, hpos⟩, hpy⟩
    exact ⟨p, hp, q, hq, hpq, hpy, heq.symm.trans hpy, hpos⟩

/-- Both directions of actual double-image transport follow from actual source-pair equality. -/
theorem reparametrizedMap_doubleImages (scale : ℝ) (hscale : 0 < scale)
    (f : E2 → E4) (H : E2 ≃ₘ[ℝ] E2)
    (hClosed : H '' closedD2 ⊆ closedD2)
    (hCover : ∀ p ∈ interiorD2, ∀ q ∈ interiorD2, p ≠ q → f p = f q →
      p ∈ H '' interiorD2 ∧ q ∈ H '' interiorD2) :
    doubleImages (reparametrizedMap scale f H) = (fun x : E4 => scale • x) '' doubleImages f := by
  rw [doubleImages_eq_image_interiorDoublePairs,
    reparametrizedMap_interiorDoublePairs scale hscale f H hClosed hCover, image_image,
    doubleImages_eq_image_interiorDoublePairs f, image_image]
  congr 1
  funext p
  simp only [pairReparametrization, reparametrizedMap, H.apply_symm_apply]

/-- Actual positive-image equality uses the actual positive Jacobians on both sources. -/
theorem reparametrizedMap_positiveDoubleImages (scale : ℝ) (hscale : 0 < scale)
    (f : E2 → E4) (hf : ContDiff ℝ ∞ f) (H : E2 ≃ₘ[ℝ] E2)
    (hJac : ∀ p, 0 < sourceJacobian H p)
    (hClosed : H '' closedD2 ⊆ closedD2)
    (hCover : ∀ p ∈ interiorD2, ∀ q ∈ interiorD2, p ≠ q → f p = f q →
      p ∈ H '' interiorD2 ∧ q ∈ H '' interiorD2) :
    positiveDoubleImages (reparametrizedMap scale f H) =
      (fun x : E4 => scale • x) '' positiveDoubleImages f := by
  rw [positiveDoubleImages_eq_image_interiorPositivePairs,
    reparametrizedMap_interiorPositivePairs scale hscale f hf H hJac hClosed hCover, image_image,
    positiveDoubleImages_eq_image_interiorPositivePairs f, image_image]
  congr 1
  funext p
  simp only [pairReparametrization, reparametrizedMap, H.apply_symm_apply]

theorem reparametrizedMap_doubleImages_ncard (scale : ℝ) (hscale : 0 < scale)
    (f : E2 → E4) (H : E2 ≃ₘ[ℝ] E2)
    (hClosed : H '' closedD2 ⊆ closedD2)
    (hCover : ∀ p ∈ interiorD2, ∀ q ∈ interiorD2, p ≠ q → f p = f q →
      p ∈ H '' interiorD2 ∧ q ∈ H '' interiorD2) :
    (doubleImages (reparametrizedMap scale f H)).ncard = (doubleImages f).ncard := by
  rw [reparametrizedMap_doubleImages scale hscale f H hClosed hCover,
    ncard_image_of_injective _ (smul_right_injective E4 hscale.ne')]

theorem reparametrizedMap_positiveDoubleImages_ncard (scale : ℝ) (hscale : 0 < scale)
    (f : E2 → E4) (hf : ContDiff ℝ ∞ f) (H : E2 ≃ₘ[ℝ] E2)
    (hJac : ∀ p, 0 < sourceJacobian H p)
    (hClosed : H '' closedD2 ⊆ closedD2)
    (hCover : ∀ p ∈ interiorD2, ∀ q ∈ interiorD2, p ≠ q → f p = f q →
      p ∈ H '' interiorD2 ∧ q ∈ H '' interiorD2) :
    (positiveDoubleImages (reparametrizedMap scale f H)).ncard = (positiveDoubleImages f).ncard := by
  rw [reparametrizedMap_positiveDoubleImages scale hscale f hf H hJac hClosed hCover,
    ncard_image_of_injective _ (smul_right_injective E4 hscale.ne')]

/-- Actual finite-image transport, supplied by proved image equality. -/
theorem reparametrizedMap_doubleImages_finite (scale : ℝ) (hscale : 0 < scale)
    (f : E2 → E4) (H : E2 ≃ₘ[ℝ] E2)
    (hClosed : H '' closedD2 ⊆ closedD2)
    (hCover : ∀ p ∈ interiorD2, ∀ q ∈ interiorD2, p ≠ q → f p = f q →
      p ∈ H '' interiorD2 ∧ q ∈ H '' interiorD2) (hfinite : (doubleImages f).Finite) :
    (doubleImages (reparametrizedMap scale f H)).Finite := by
  rw [reparametrizedMap_doubleImages scale hscale f H hClosed hCover]
  exact hfinite.image _

theorem reparametrizedMap_positiveDoubleImages_finite (scale : ℝ) (hscale : 0 < scale)
    (f : E2 → E4) (H : E2 ≃ₘ[ℝ] E2)
    (hClosed : H '' closedD2 ⊆ closedD2)
    (hCover : ∀ p ∈ interiorD2, ∀ q ∈ interiorD2, p ≠ q → f p = f q →
      p ∈ H '' interiorD2 ∧ q ∈ H '' interiorD2) (hfinite : (doubleImages f).Finite) :
    (positiveDoubleImages (reparametrizedMap scale f H)).Finite :=
  (reparametrizedMap_doubleImages_finite scale hscale f H hClosed hCover hfinite).subset
    (positiveDoubleImages_subset _)
/-- Actual inverse differentiation proves regularity of every genuine source diffeomorphism. -/
theorem diffeomorph_fderiv_injective (H : E2 ≃ₘ[ℝ] E2) (p : E2) :
    Injective (fderiv ℝ H p) := by
  have hForward := (H.contDiff.differentiable (by simp) p).hasFDerivAt
  have hInverse := (H.symm.contDiff.differentiable (by simp) (H p)).hasFDerivAt
  have hIdentity : ((H.symm : E2 → E2) ∘ (H : E2 → E2)) = id :=
    funext (fun x => H.symm_apply_apply x)
  have hComp : (fderiv ℝ H.symm (H p)).comp (fderiv ℝ H p) = ContinuousLinearMap.id ℝ E2 := by
    have h := (hInverse.comp p hForward).fderiv
    rw [hIdentity, fderiv_id] at h
    exact h.symm
  intro u v huv
  have h := congrArg (fderiv ℝ H.symm (H p)) huv
  change ((fderiv ℝ H.symm (H p)).comp (fderiv ℝ H p)) u =
    ((fderiv ℝ H.symm (H p)).comp (fderiv ℝ H p)) v at h
  rw [hComp] at h
  exact h

/-- Actual derivative chain rule transports regularity on the actual closed disk. -/
theorem reparametrizedMap_regular (scale : ℝ) (hscale : 0 < scale)
    (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    (hregular : ∀ p ∈ closedD2, Injective (fderiv ℝ f p))
    (H : E2 ≃ₘ[ℝ] E2) (hClosed : H '' closedD2 ⊆ closedD2) :
    ∀ p ∈ closedD2, Injective (fderiv ℝ (reparametrizedMap scale f H) p) := by
  intro p hp u v huv
  rw [reparametrizedMap_fderiv scale f hf H p] at huv
  have h := smul_right_injective E4 hscale.ne' huv
  exact diffeomorph_fderiv_injective H p
    (hregular (H p) (hClosed ⟨p, hp, rfl⟩) h)

/-- Actual no-triple behavior transports by actual source injectivity and target scaling. -/
theorem reparametrizedMap_noTriple (scale : ℝ) (hscale : 0 < scale)
    (f : E2 → E4)
    (hNoTriple : ∀ p ∈ interiorD2, ∀ q ∈ interiorD2, ∀ r ∈ interiorD2,
      f p = f q → f p = f r → p = q ∨ p = r ∨ q = r)
    (H : E2 ≃ₘ[ℝ] E2) (hClosed : H '' closedD2 ⊆ closedD2) :
    ∀ p ∈ interiorD2, ∀ q ∈ interiorD2, ∀ r ∈ interiorD2,
      reparametrizedMap scale f H p = reparametrizedMap scale f H q →
      reparametrizedMap scale f H p = reparametrizedMap scale f H r →
      p = q ∨ p = r ∨ q = r := by
  intro p hp q hq r hr hpq hpr
  have hpI := image_interiorD2_subset H hClosed ⟨p, hp, rfl⟩
  have hqI := image_interiorD2_subset H hClosed ⟨q, hq, rfl⟩
  have hrI := image_interiorD2_subset H hClosed ⟨r, hr, rfl⟩
  rcases hNoTriple (H p) hpI (H q) hqI (H r) hrI
    (smul_right_injective E4 hscale.ne' hpq) (smul_right_injective E4 hscale.ne' hpr) with h | h | h
  · exact Or.inl (H.injective h)
  · exact Or.inr (Or.inl (H.injective h))
  · exact Or.inr (Or.inr (H.injective h))

/-- Actual nonzero shared transversality transports by the exact determinant formula. -/
theorem reparametrizedMap_transverse (scale : ℝ) (hscale : 0 < scale)
    (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    (hTransverse : ∀ p ∈ interiorD2, ∀ q ∈ interiorD2,
      p ≠ q → f p = f q → doublePointDeterminant f p q ≠ 0)
    (H : E2 ≃ₘ[ℝ] E2) (hJac : ∀ p, 0 < sourceJacobian H p)
    (hClosed : H '' closedD2 ⊆ closedD2) :
    ∀ p ∈ interiorD2, ∀ q ∈ interiorD2,
      p ≠ q → reparametrizedMap scale f H p = reparametrizedMap scale f H q →
        doublePointDeterminant (reparametrizedMap scale f H) p q ≠ 0 := by
  intro p hp q hq hpq heq
  apply (reparametrizedMap_doublePointDeterminant_ne_zero_iff scale hscale f hf H hJac p q).mpr
  exact hTransverse (H p) (image_interiorD2_subset H hClosed ⟨p, hp, rfl⟩)
    (H q) (image_interiorD2_subset H hClosed ⟨q, hq, rfl⟩) (H.injective.ne hpq)
    (smul_right_injective E4 hscale.ne' heq)

/-- A positive lower radial weight strictly covers every source point of norm<a
by the image of the actual open disk, using actual inverse laws and actual growth. -/
theorem radialDiffeomorph_covers_core (ρ : Circle → ℝ)
    (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ) (a : ℝ) (ha : 0 < a)
    (hLower : ∀ z, a ≤ ρ z) (p : E2) (hp : ‖p‖ < a) :
    p ∈ radialDiffeomorph ρ hρ a ha hLower '' interiorD2 := by
  let H := radialDiffeomorph ρ hρ a ha hLower
  let q : E2 := H.symm p
  have hHp : radialMap ρ a q = p := H.apply_symm_apply p
  have hGrowth := radialMap_norm_lower_bound ρ a ha hLower q
  rw [hHp] at hGrowth
  have hq : q ∈ interiorD2 := by
    simp only [interiorD2, Metric.mem_ball, dist_zero_right]
    nlinarith
  exact ⟨q, hq, hHp⟩

/-- The actual star-shaped radial domain lies in the actual original closed disk
when its actual direction-dependent radius is at most one. -/
theorem radialDiffeomorph_image_closedD2_subset (ρ : Circle → ℝ)
    (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ) (a : ℝ) (ha : 0 < a)
    (hLower : ∀ z, a ≤ ρ z) (hUpper : ∀ z, ρ z ≤ 1) :
    radialDiffeomorph ρ hρ a ha hLower '' closedD2 ⊆ closedD2 := by
  change radialMap ρ a '' closedD2 ⊆ closedD2
  rw [radialMap_image_closedD2 ρ a ha hLower]
  intro p hp
  rcases hp with rfl | hp
  · simp only [closedD2, Metric.mem_closedBall, dist_self, zero_le_one]
  · simpa only [closedD2, Metric.mem_closedBall, dist_zero_right] using hp.trans (hUpper _)

/-- Actual separated coincidence sources give strict radial interior coverage,
not merely coverage by the new closed source disk. -/
theorem radialDiffeomorph_covers_double_sources (f : E2 → E4) (r₀ : ℝ)
    (hCore : ∀ p ∈ closedD2, ∀ q ∈ closedD2,
      p ≠ q → f p = f q → ‖p‖ < r₀ ∧ ‖q‖ < r₀)
    (ρ : Circle → ℝ) (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ)
    (a : ℝ) (ha : 0 < a) (hr₀a : r₀ ≤ a) (hLower : ∀ z, a ≤ ρ z) :
    ∀ p ∈ interiorD2, ∀ q ∈ interiorD2, p ≠ q → f p = f q →
      p ∈ radialDiffeomorph ρ hρ a ha hLower '' interiorD2 ∧
        q ∈ radialDiffeomorph ρ hρ a ha hLower '' interiorD2 := by
  intro p hp q hq hpq heq
  obtain ⟨hpCore, hqCore⟩ := hCore p (interiorD2_subset_closedD2 hp)
    q (interiorD2_subset_closedD2 hq) hpq heq
  exact ⟨radialDiffeomorph_covers_core ρ hρ a ha hLower p (hpCore.trans_le hr₀a),
    radialDiffeomorph_covers_core ρ hρ a ha hLower q (hqCore.trans_le hr₀a)⟩

/-- Actual radial specialization preserving both actual finite counts. -/
theorem radial_reparametrizedMap_counts (scale : ℝ) (hscale : 0 < scale)
    (f : E2 → E4) (hf : ContDiff ℝ ∞ f) (r₀ : ℝ)
    (hCore : ∀ p ∈ closedD2, ∀ q ∈ closedD2,
      p ≠ q → f p = f q → ‖p‖ < r₀ ∧ ‖q‖ < r₀)
    (ρ : Circle → ℝ) (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ)
    (a : ℝ) (ha : 0 < a) (hr₀a : r₀ ≤ a)
    (hLower : ∀ z, a ≤ ρ z) (hUpper : ∀ z, ρ z ≤ 1) :
    (doubleImages (reparametrizedMap scale f (radialDiffeomorph ρ hρ a ha hLower))).ncard =
      (doubleImages f).ncard ∧
    (positiveDoubleImages (reparametrizedMap scale f
      (radialDiffeomorph ρ hρ a ha hLower))).ncard = (positiveDoubleImages f).ncard := by
  have hClosed := radialDiffeomorph_image_closedD2_subset ρ hρ a ha hLower hUpper
  have hCover := radialDiffeomorph_covers_double_sources f r₀ hCore ρ hρ a ha hr₀a hLower
  have hJac : ∀ p, 0 < sourceJacobian (radialDiffeomorph ρ hρ a ha hLower) p :=
    radialMap_sourceJacobian_pos ρ hρ a ha hLower
  exact ⟨reparametrizedMap_doubleImages_ncard scale hscale f _ hClosed hCover,
    reparametrizedMap_positiveDoubleImages_ncard scale hscale f hf _ hJac hClosed hCover⟩

/-- Boundary separation supplies an actual core radius for radial count
transport from the original actual smooth immersed-disk geometric conditions. -/
theorem exists_radial_count_preservation_core (K : Representative) (f : E2 → E4)
    (hf : ContDiff ℝ ∞ f)
    (hregular : ∀ p ∈ closedD2, Injective (fderiv ℝ f p))
    (hboundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (hinterior : ∀ p ∈ interiorD2, ‖f p‖ < 1)
    (htransverse : ∀ p ∈ interiorD2, ∀ q ∈ interiorD2,
      p ≠ q → f p = f q → doublePointDeterminant f p q ≠ 0) :
    ∃ r₀ ∈ Ioo (0 : ℝ) 1, ∀ (scale : ℝ), 0 < scale →
      ∀ (ρ : Circle → ℝ) (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ)
        (a : ℝ) (ha : 0 < a), r₀ ≤ a →
        ∀ (hLower : ∀ z, a ≤ ρ z), (∀ z, ρ z ≤ 1) →
        (doubleImages (reparametrizedMap scale f (radialDiffeomorph ρ hρ a ha hLower))).Finite ∧
        (positiveDoubleImages (reparametrizedMap scale f
          (radialDiffeomorph ρ hρ a ha hLower))).Finite ∧
        (doubleImages (reparametrizedMap scale f (radialDiffeomorph ρ hρ a ha hLower))).ncard =
          (doubleImages f).ncard ∧
        (positiveDoubleImages (reparametrizedMap scale f
          (radialDiffeomorph ρ hρ a ha hLower))).ncard = (positiveDoubleImages f).ncard := by
  obtain ⟨r₀, hr₀, hCore⟩ := ImmersedDiskBoundarySeparation.exists_coincidence_core_radius
    K f hf hregular hboundary hinterior htransverse
  have hfinite := ImmersedDiskFiniteness.doubleImages_finite K f hf hregular hboundary
    hinterior htransverse
  refine ⟨r₀, hr₀, ?_⟩
  intro scale hscale ρ hρ a ha hr₀a hLower hUpper
  have hClosed := radialDiffeomorph_image_closedD2_subset ρ hρ a ha hLower hUpper
  have hCover := radialDiffeomorph_covers_double_sources f r₀ hCore ρ hρ a ha hr₀a hLower
  obtain ⟨hTotal, hPositive⟩ := radial_reparametrizedMap_counts scale hscale f hf r₀ hCore
    ρ hρ a ha hr₀a hLower hUpper
  exact ⟨reparametrizedMap_doubleImages_finite scale hscale f _ hClosed hCover hfinite,
    reparametrizedMap_positiveDoubleImages_finite scale hscale f _ hClosed hCover hfinite,
    hTotal, hPositive⟩
end KnotHolonomy.Geometry.ImmersedDiskReparametrization